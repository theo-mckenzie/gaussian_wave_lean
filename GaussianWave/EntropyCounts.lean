import GaussianWave.PairingCounts
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Changing finite sample spaces and convergence of empirical entropies
-/

noncomputable section
namespace GaussianWave.Counting
open Fintype Real Filter Topology Set
open scoped Classical

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ x, 0 ≤ p x
  mass : ∑ x, p x = 1

namespace Law
variable {Ω : Type*} [Fintype Ω] (P : Law Ω)

def mean : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, P.p x * f x
  map_add' := by intros; simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => mul_left_comm _ _ _)

theorem avg_const (c : ℝ) : P.mean (fun _ => c) = c := by
  change ∑ x, P.p x * c = c
  rw [← Finset.sum_mul,P.mass,one_mul]

theorem mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : P.mean f ≤ P.mean g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg _))

theorem avg_abs (f : Ω → ℝ) : |P.mean f| ≤ P.mean (fun x => |f x|) := by
  change |∑ x, P.p x * f x| ≤ ∑ x, P.p x * |f x|
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum (fun x _ => by rw [abs_mul,abs_of_nonneg (P.nonneg x)])

def prob (p : Ω → Prop) := P.mean (fun x => if p x then 1 else 0)

theorem prob_nonneg (p : Ω → Prop) : 0 ≤ P.prob p := by
  rw [← P.avg_const 0]
  exact P.mono (fun x => by split <;> simp)

theorem avg_error {f : Ω → ℝ} {x b δ : ℝ} (h : 0 ≤ δ) (p : Ω → Prop)
    (s : ∀ i, ¬ p i → |f i - x| ≤ δ) (a : ∀ i, |f i - x| ≤ b) :
    |P.mean f - x| ≤ δ + b * P.prob p := by
  have e : P.mean (f - fun _ => x) = P.mean f - x := by rw [map_sub,P.avg_const]
  have w : P.mean ((fun _ => δ) + b • (fun i => if p i then (1:ℝ) else 0)) =
      δ + b * P.prob p := by rw [map_add,map_smul,P.avg_const]; rfl
  rw [← e,← w]
  apply (P.avg_abs _).trans
  apply P.mono
  intro i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  · rw [mul_one]
    exact (a i).trans (le_add_of_nonneg_left h)
  · rw [mul_zero,add_zero]
    exact s i (by assumption)

end Law

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {U : Type*} [TopologicalSpace U]

def InProb (P : ∀ n, Law (Ω n)) (X : ∀ n, Ω n → U) (x : U) : Prop :=
  ∀ W ∈ 𝓝 x, Tendsto (fun n => (P n).prob (fun i => X n i ∉ W)) atTop (𝓝 0)

theorem InProb.average {P : ∀ n, Law (Ω n)} {X : ∀ n, Ω n → U} {x : U}
    (c : InProb P X x) (f : U → ℝ) (h : ContinuousAt f x)
    {K : Set U} (m : IsCompact K) (b : ContinuousOn f K) (a : ∀ n i, X n i ∈ K) :
    Tendsto (fun n => (P n).mean (fun i => f (X n i))) atTop (𝓝 (f x)) := by
  obtain ⟨B,H⟩ := m.bddAbove_image (show ContinuousOn (fun y => |f y - f x|) K from (b.sub continuousOn_const).abs)
  apply Metric.tendsto_nhds.mpr
  intro ε u
  let W := {v | |f v - f x| < ε/2}
  have w : W ∈ 𝓝 x := by
    have t := h.preimage_mem_nhds (Metric.ball_mem_nhds (f x) (half_pos u))
    simpa [Metric.ball,Real.dist_eq,W] using t
  have t := ((c W w).const_mul B).eventually (gt_mem_nhds
    (show B*0 < ε/2 by rw [mul_zero]; exact half_pos u))
  filter_upwards [t] with n r
  rw [Real.dist_eq]
  apply ((P n).avg_error (f := fun i => f (X n i)) (x := f x) (b := B)
    (half_pos u).le (fun i => X n i ∉ W) (fun i g => le_of_lt (not_not.mp g))
    (fun i => H ⟨_,a n i,rfl⟩)).trans_lt
  linarith

variable {S : Type*} [Fintype S]

theorem H_continuous : Continuous (H (S := S)) := by
  have e : H (S := S) = fun p => ∑ i, negMulLog (p i) := by
    funext p
    simp [H,negMulLog_eq_neg]
  rw [e]
  fun_prop

theorem InProb.entropy {P : ∀ n, Law (Ω n)} {X : ∀ n, Ω n → S → ℝ} {x : S → ℝ}
    (c : InProb P X x) (a : ∀ n i, X n i ∈ Icc 0 1) :
    Tendsto (fun n => (P n).mean (fun i => H (X n i))) atTop (𝓝 (H x)) :=
  c.average H H_continuous.continuousAt isCompact_Icc H_continuous.continuousOn a

theorem freq_bounded {A C : Type*} [Fintype A] (c : A → C) (w : A → S) (b : C) :
    freq c w b ∈ Icc 0 1 := by
  refine ⟨fun s => freq_nonneg _ _ _ _,fun s => ?_⟩
  change freq c w b s ≤ 1
  by_cases u : count c b = 0
  · simp [freq,u]
  rw [freq,div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero u)),one_mul,Nat.cast_le]
  exact (Finset.single_le_sum (f := fun j => count (refineBy c w) (b,j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans (row_count c w b).le

end GaussianWave.Counting

end

/-!
# Empirical form of the counting estimate

C indexes directed edge classes, I vertex types, S oriented edge words
and T star words. The finite sample chooses first a uniform shuffle and
then any random labeling with the given conditional probabilities.
-/

noncomputable section
namespace GaussianWave.Counting
open Fintype Real Filter Topology Set
open scoped Classical

structure Trial (I C T S : Type) where
  V : Type
  A : Type
  E : Type
  Y : Type
  [fv : Fintype V]
  [fa : Fintype A]
  [fe : Fintype E]
  [fy : Fintype Y]
  size : 0 < card V
  vertex : V → I
  color : A → C
  layout : E × Bool ≃ A
  switch : Equiv.Perm S
  data : Encoding color layout switch Y (V → T)
  labels : Shuffle color → Law Y

attribute [instance] Trial.fv Trial.fa Trial.fe Trial.fy

theorem Law.mean_info {A C S Ω : Type*} [Fintype A] [Fintype C] [Fintype S] [Fintype Ω]
    (P : Law Ω) (c : A → C) (x : Ω → A → S) :
    P.mean (fun i => info c (x i)) =
    ∑ b, count c b * P.mean (fun i => H (freq c (x i) b)) := by
  have a : (fun i => info c (x i)) =
      ∑ b, (count c b : ℝ) • (fun i => H (freq c (x i) b)) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,info_rows]
  rw [a,map_sum]
  simp only [map_smul,smul_eq_mul]

namespace Trial
variable {I C T S : Type} (M : Trial I C T S)

abbrev Ω := Shuffle M.color × M.Y

def sample : Law M.Ω where
  p z := (M.labels z.1).p z.2 / (card (Shuffle M.color) : ℝ)
  nonneg z := div_nonneg ((M.labels z.1).nonneg _) (Nat.cast_nonneg _)
  mass := by
    rw [Fintype.sum_prod_type]
    simp only [div_eq_mul_inv,← Finset.sum_mul,Law.mass,one_mul,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr (shuffle_pos M.color)).ne'

def stars (z : M.Ω) := M.data.star z.1 z.2
def edges (z : M.Ω) := M.data.edge (M.stars z)
def surprisal (z : M.Ω) := -log ((M.labels z.1).p z.2)

def perVertex := M.sample.mean M.surprisal / card M.V

theorem conditional_entropy :
    M.perVertex = ((∑ p, H (M.labels p).p) / card (Shuffle M.color)) / card M.V := by
  simp only [perVertex,Law.mean,LinearMap.coe_mk,AddHom.coe_mk,sample,
    Fintype.sum_prod_type,surprisal,div_eq_mul_inv,H]
  simp_rw [← Finset.sum_neg_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

variable [Fintype I] [Fintype C] [Fintype T] [Fintype S]

def starTerm := ∑ b, ((count M.vertex b : ℝ) / card M.V) *
  M.sample.mean (fun z => H (freq M.vertex (M.stars z) b))
def edgeTerm := ∑ b, ((count M.color b : ℝ) / card M.V) *
  M.sample.mean (fun z => H (freq M.color (M.edges z) b))
def remainder := (loss M.A C S + tableCost M.V I T) / (card M.V : ℝ)

theorem mass_estimate :
    M.sample.mean (M.surprisal + (2:ℝ)⁻¹ • (fun z => info M.color (M.edges z)) -
      (fun z => info M.vertex (M.stars z)) - (fun _ => tableCost M.V I T)) ≤ loss M.A C S := by
  have q := M.data.count_labels (fun x => -info M.vertex x - tableCost M.V I T)
    (table_partition M.vertex) (fun p => (M.labels p).p)
    (fun p => (M.labels p).nonneg) (fun p => (M.labels p).mass)
  simp only [sample,Law.mean,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,Pi.sub_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  let m : ℝ := card (Shuffle M.color)
  have a : 0 < m := Nat.cast_pos.mpr (shuffle_pos M.color)
  apply (mul_le_mul_iff_right₀ a).mp
  rw [Finset.mul_sum]
  apply le_trans _ q
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change m * ((M.labels p).p y * m⁻¹ * _) = _
  rw [← mul_assoc,mul_left_comm,mul_inv_cancel₀ a.ne',mul_one]
  unfold surprisal edges stars
  ring

theorem finite_count : M.perVertex ≤ M.starTerm - M.edgeTerm / 2 + M.remainder := by
  have a := M.mass_estimate
  rw [map_sub,map_sub,map_add,map_smul,smul_eq_mul,M.sample.avg_const,
    M.sample.mean_info M.color M.edges,M.sample.mean_info M.vertex M.stars] at a
  have b (x y : ℝ) : x / (card M.V : ℝ) * y = (x*y) / card M.V := by ring
  unfold perVertex starTerm edgeTerm remainder
  simp_rw [b,div_eq_mul_inv,← Finset.sum_mul]
  have p : (0:ℝ) < card M.V := Nat.cast_pos.mpr M.size
  field_simp
  linarith

end Trial
end GaussianWave.Counting

end

/-!
# The entropy inequality in the limit of empirical distributions

The vertex and directed edge counts enter separately. No positivity
is required of the weights of empty classes.
-/

noncomputable section
namespace GaussianWave.Counting
open Fintype Real Filter Topology Set
open scoped Classical

theorem log_over {m n : ℕ → ℕ} {a : ℝ} (b : Tendsto (fun j => (n j : ℝ)) atTop atTop)
    (c : Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 a)) (d : ∀ j, 0 < n j) :
    Tendsto (fun j => log ((m j : ℝ) + 1) / n j) atTop (𝓝 0) := by
  have r := c.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop b)
  simp_rw [← add_div] at r
  have t := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp b).add (r.div_atTop b)
  rw [zero_add] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
  · intro j
    exact div_nonneg (log_nonneg (by simp)) (by positivity)
  · intro j
    have w : 0 < (n j : ℝ) := Nat.cast_pos.mpr (d j)
    have u : 0 < (m j : ℝ) + 1 := by positivity
    have a := log_le_sub_one_of_pos (div_pos u w)
    rw [log_div u.ne' w.ne'] at a
    simp only [Function.comp_apply,id_eq,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) w.le

namespace Trial
variable {I C T S : Type} [Fintype I] [Fintype C] [Fintype T] [Fintype S]

structure Converges (M : ℕ → Trial I C T S) (q : I → ℝ) (r : C → ℝ)
    (p : I → T → ℝ) (b : C → S → ℝ) : Prop where
  grow : Tendsto (fun n => (card (M n).V : ℝ)) atTop atTop
  vertices : ∀ i, Tendsto (fun n => (count (M n).vertex i : ℝ) / card (M n).V) atTop (𝓝 (q i))
  ports : ∀ j, Tendsto (fun n => (count (M n).color j : ℝ) / card (M n).V) atTop (𝓝 (r j))
  star : ∀ i, InProb (fun n => (M n).sample)
    (fun n z => freq (M n).vertex ((M n).stars z) i) (p i)
  edge : ∀ j, InProb (fun n => (M n).sample)
    (fun n z => freq (M n).color ((M n).edges z) j) (b j)

omit [Fintype I] [Fintype C] [Fintype T] [Fintype S] in
theorem nonneg (M : Trial I C T S) : 0 ≤ M.perVertex := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  rw [← M.sample.avg_const 0]
  apply M.sample.mono
  rintro ⟨p,y⟩
  have u : (M.labels p).p y ≤ 1 :=
    (Finset.single_le_sum (f := (M.labels p).p) (fun _ _ => (M.labels p).nonneg _)
      (Finset.mem_univ y)).trans (M.labels p).mass.le
  exact neg_nonneg.mpr (Real.log_nonpos ((M.labels p).nonneg _) u)

def discrete (q : I → ℝ) (r : C → ℝ) (p : I → T → ℝ) (b : C → S → ℝ) :=
  (∑ i, q i * H (p i)) - (∑ j, r j * H (b j)) / 2

variable {M : ℕ → Trial I C T S} {q : I → ℝ} {r : C → ℝ}
    {p : I → T → ℝ} {b : C → S → ℝ} (h : Converges M q r p b)
include h

theorem Converges.negligible : Tendsto (fun n => (M n).remainder) atTop (𝓝 0) := by
  have d := fun n => (M n).size
  have a := tendsto_finset_sum Finset.univ (fun j _ => h.ports j)
  simp_rw [div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum,sum_counts,← div_eq_mul_inv] at a
  have z := log_over h.grow a d
  have u : Tendsto (fun n => (card (M n).V : ℝ) / card (M n).V) atTop (𝓝 1) := by
    simp_rw [show ∀ n, (card (M n).V : ℝ) / card (M n).V = 1 from fun n => div_self (Nat.cast_pos.mpr (d n)).ne']
    exact tendsto_const_nhds
  have v := log_over h.grow u d
  have w := ((((tendsto_const_nhds (x := (1:ℝ))).div_atTop h.grow).add z).const_mul
    (card (C × S) : ℝ)).add (v.const_mul (card (I × T) : ℝ))
  simp only [zero_add,mul_zero] at w
  simpa only [remainder,loss,err,table_cost,add_div,mul_div_assoc] using w

theorem Converges.upper : Tendsto (fun n => (M n).starTerm - (M n).edgeTerm / 2 + (M n).remainder)
    atTop (𝓝 (discrete q r p b)) := by
  have a := tendsto_finset_sum Finset.univ (fun i _ =>
    (h.vertices i).mul ((h.star i).entropy (fun n z => freq_bounded _ _ _)))
  have u := tendsto_finset_sum Finset.univ (fun j _ =>
    (h.ports j).mul ((h.edge j).entropy (fun n z => freq_bounded _ _ _)))
  have e := (a.sub (u.div_const 2)).add h.negligible
  rw [add_zero] at e
  exact e

theorem Converges.counting :
    limsup (fun n => (M n).perVertex) atTop ≤ discrete q r p b := by
  rw [← h.upper.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall (fun n => (M n).finite_count))
    (IsCoboundedUnder.of_frequently_ge (Eventually.of_forall (fun n => (M n).nonneg)).frequently)
    h.upper.isBoundedUnder_le

theorem Converges.lower {f : ℕ → ℝ} {x : ℝ} (a : Tendsto f atTop (𝓝 x))
    (u : ∀ᶠ n in atTop, f n ≤ (M n).perVertex) : x ≤ discrete q r p b :=
  le_of_tendsto_of_tendsto a h.upper (u.mono (fun n e => e.trans (M n).finite_count))

end Trial
end GaussianWave.Counting

end
