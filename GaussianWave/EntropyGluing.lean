import GaussianWave.RegularEnergy
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Relative entropy over an overlap

For observations A and B with common part W the reference law can
generate B from W and noise independent of A. Normalize a bounded
test on B conditionally on W. This proves the KL inequality even for
singular Gaussian observations. No disintegration formula is assumed.
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
variable {Ω α β ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace ω] [MeasurableSpace R]
  {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem FiniteCost.zero_iff (H : FiniteCost μ ν) : cost μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    apply klDiv_eq_zero_iff.mp
    rw [klDiv_of_ac_of_integrable H.ac H.finite]
    simp [cost] at h
    simp [h]
  · intro h
    subst ν
    have e := (klDiv_eq_zero_iff (μ := μ) (ν := μ)).mpr rfl
    rw [klDiv_of_ac_of_integrable H.ac H.finite] at e
    apply le_antisymm _ H.nonneg
    simpa [cost] using e

theorem Test.plus {f g : Ω → ℝ} (h : Test f) (k : Test g) :
    Test (fun x => f x + g x) := by
  obtain ⟨hf,c,hc⟩ := h
  obtain ⟨hg,d,hd⟩ := k
  exact ⟨hf.add hg,c+d,fun x => (abs_add_le _ _).trans (add_le_add (hc x) (hd x))⟩

theorem Test.minus {f g : Ω → ℝ} (h : Test f) (k : Test g) :
    Test (fun x => f x - g x) := by
  obtain ⟨hf,c,hc⟩ := h
  obtain ⟨hg,d,hd⟩ := k
  exact ⟨hf.sub hg,c+d,fun x => (abs_sub _ _).trans (add_le_add (hc x) (hd x))⟩

namespace Glue

variable {ρ : Measure R} [IsProbabilityMeasure ρ] {f : ω × R → ℝ}

def normTest (ρ : Measure R) (f : ω × R → ℝ) (x : ω) :=
  Real.log (∫ r, Real.exp (f (x,r)) ∂ρ)

theorem bounds (ρ : Measure R) [IsProbabilityMeasure ρ] (hf : Test f) :
    ∃ c, ∀ x, (Real.exp (-c) ≤ ∫ r, Real.exp (f (x,r)) ∂ρ) ∧
      (∫ r, Real.exp (f (x,r)) ∂ρ) ≤ Real.exp c := by
  obtain ⟨c,hc⟩ := hf.2
  refine ⟨c, fun x => ?_⟩
  have hi : Integrable (fun r => Real.exp (f (x,r))) ρ :=
    (hf.exp.comp (measurable_const.prodMk measurable_id)).integrable _
  constructor
  · simpa using integral_mono (integrable_const (Real.exp (-c))) hi
      (fun r => Real.exp_le_exp.mpr (abs_le.mp (hc (x,r))).1)
  · simpa using integral_mono hi (integrable_const (Real.exp c))
      (fun r => Real.exp_le_exp.mpr (abs_le.mp (hc (x,r))).2)

theorem norm_exp (hf : Test f) (x : ω) :
    Real.exp (normTest ρ f x) = ∫ r, Real.exp (f (x,r)) ∂ρ := by
  obtain ⟨c,hc⟩ := bounds ρ hf
  exact Real.exp_log ((Real.exp_pos _).trans_le (hc x).1)

theorem norm_test (hf : Test f) : Test (normTest ρ f) := by
  obtain ⟨c,hc⟩ := bounds ρ hf
  refine ⟨hf.exp.1.stronglyMeasurable.integral_prod_right'.measurable.log,c,fun x => ?_⟩
  rw [abs_le, ← Real.exp_le_exp, ← Real.exp_le_exp (x := normTest ρ f x), norm_exp hf]
  exact hc x

variable {A : Ω → α} {B : Ω → β} {W : α → ω} {Z : Ω → R} {g : ω × R → β}

structure Extension (ν : Measure Ω) (A : Ω → α) (B : Ω → β) (W : α → ω)
    (Z : Ω → R) (g : ω × R → β) : Prop where
  left : Measurable A
  right : Measurable B
  core : Measurable W
  noise : Measurable Z
  rebuild : Measurable g
  indep : IndepFun A Z ν
  exact_eq : ∀ x, B x = g (W (A x), Z x)

namespace Extension
variable (H : Extension ν A B W Z g)
include H

theorem integrate {t : α × R → ℝ} (ht : Test t) :
    (∫ x, t (A x, Z x) ∂ν) = ∫ a, ∫ r, t (a,r) ∂ν.map Z ∂ν.map A := by
  have e := (indepFun_iff_map_prod_eq_prod_map_map
    H.left.aemeasurable H.noise.aemeasurable).mp H.indep
  rw [← integral_map (H.left.prodMk H.noise).aemeasurable ht.1.aestronglyMeasurable,
    e, integral_prod _ (ht.integrable _)]

theorem bounds_sum {φ : α → ℝ} {ψ : β → ℝ} (p : Test φ) (q : Test ψ)
    (J : FiniteCost μ ν) (K : FiniteCost (μ.map (W ∘ A)) (ν.map (W ∘ A))) :
    gain (μ.map A) (ν.map A) φ + gain (μ.map B) (ν.map B) ψ ≤
      cost μ ν + cost (μ.map (W ∘ A)) (ν.map (W ∘ A)) := by
  haveI : IsProbabilityMeasure (ν.map Z) := Measure.isProbabilityMeasure_map H.noise.aemeasurable
  have hw := H.core.comp H.left
  haveI : IsProbabilityMeasure (μ.map (W ∘ A)) := Measure.isProbabilityMeasure_map hw.aemeasurable
  haveI : IsProbabilityMeasure (ν.map (W ∘ A)) := Measure.isProbabilityMeasure_map hw.aemeasurable
  let f := ψ ∘ g
  have hf : Test f := q.comp H.rebuild
  let χ := normTest (ν.map Z) f
  have k : Test χ := norm_test hf
  let T := fun x => φ (A x) + ψ (B x) - χ (W (A x))
  have hT : Test T := ((p.comp H.left).plus (q.comp H.right)).minus (k.comp hw)
  have e₁ : (∫ x, Real.exp (χ x) ∂ν.map (W ∘ A)) =
      ∫ x, Real.exp (ψ x) ∂ν.map B := by
    rw [integral_map hw.aemeasurable k.exp.1.aestronglyMeasurable,
      integral_map H.right.aemeasurable q.exp.1.aestronglyMeasurable]
    have e := H.integrate (hf.exp.comp ((H.core.comp measurable_fst).prodMk measurable_snd))
    simp only [Function.comp_apply, f] at e
    simp_rw [Function.comp_apply, H.exact_eq, e]
    exact (integral_map H.left.aemeasurable
      (k.exp.1.comp H.core).aestronglyMeasurable).symm.trans
      (integral_congr_ae (Eventually.of_forall (fun a => norm_exp (ρ := ν.map Z) hf (W a))))
  have e₂ : (∫ x, Real.exp (T x) ∂ν) = ∫ x, Real.exp (φ x) ∂ν.map A := by
    have j := H.integrate (((p.comp measurable_fst).plus
      (hf.comp ((H.core.comp measurable_fst).prodMk measurable_snd))).minus
      (k.comp (H.core.comp measurable_fst))).exp
    simp only [Function.comp_apply, f] at j
    simp_rw [T, H.exact_eq, j]
    apply integral_congr_ae
    filter_upwards with a
    simp_rw [Real.exp_sub, Real.exp_add, integral_div, integral_const_mul]
    rw [← show Real.exp (χ (W a)) = ∫ r, Real.exp (ψ (g (W a,r))) ∂ν.map Z from norm_exp hf _,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  have b := add_le_add (J.bound hT) (K.bound k)
  have ht : (∫ x, T x ∂μ) =
      (∫ x, φ x ∂μ.map A) + (∫ x, ψ x ∂μ.map B) - ∫ x, χ x ∂μ.map (W ∘ A) := by
    rw [integral_map H.left.aemeasurable p.1.aestronglyMeasurable,
      integral_map H.right.aemeasurable q.1.aestronglyMeasurable,
      integral_map hw.aemeasurable k.1.aestronglyMeasurable]
    exact (integral_sub (((p.comp H.left).integrable μ).add ((q.comp H.right).integrable μ))
      ((k.comp hw).integrable μ)).trans (congrArg (fun x => x - ∫ y, χ ((W ∘ A) y) ∂μ)
        (integral_add ((p.comp H.left).integrable μ) ((q.comp H.right).integrable μ)))
  unfold gain at b ⊢
  rw [e₁, e₂, ht] at b
  linarith

theorem supermodular (J : FiniteCost μ ν) :
    cost (μ.map A) (ν.map A) + cost (μ.map B) (ν.map B) ≤
      cost μ ν + cost (μ.map (W ∘ A)) (ν.map (W ∘ A)) := by
  haveI : IsProbabilityMeasure (μ.map A) := Measure.isProbabilityMeasure_map H.left.aemeasurable
  haveI : IsProbabilityMeasure (ν.map A) := Measure.isProbabilityMeasure_map H.left.aemeasurable
  haveI : IsProbabilityMeasure (μ.map B) := Measure.isProbabilityMeasure_map H.right.aemeasurable
  haveI : IsProbabilityMeasure (ν.map B) := Measure.isProbabilityMeasure_map H.right.aemeasurable
  have K := (J.map (H.core.comp H.left)).1
  apply le_of_tendsto (((Variational.truncate_gain (J.map H.left).1).add
    (Variational.truncate_gain (J.map H.right).1)))
  exact Eventually.of_forall fun n => H.bounds_sum (Variational.isTest _ _ n)
    (Variational.isTest _ _ n) J K

end Extension
end Glue
end GaussianWave

end

/-!
# The two finite covers in the level comparison

The radius is measured by the length of the unique simple path. A new
vertex in either cover has a parent and a grandparent in the overlap.
Every old vertex except the parent lies behind that directed edge.
-/

noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
    (D : TypedTree B V) {x y z u v w : V} {k : ℕ}

def depth (x z : V) := (D.path x z).length
def ball (x : V) (k : ℕ) := {z | D.depth x z ≤ k}
def lens (x y : V) (k : ℕ) := D.ball x k ∪ D.ball y k

@[simp] theorem depth_self (x : V) : D.depth x x = 0 := by simp [depth,D.path_self]

theorem depth_comm (x z : V) : D.depth x z = D.depth z x := by
  rw [depth,depth,D.path_eq (D.simple z x).reverse,length_reverse]

theorem depth_adj (h : D.graph.Adj x z) : D.depth x z = 1 := by
  simp [depth,D.path_adj h]

theorem depth_first (h : x ≠ z) :
    ∃ i, D.depth x z = D.depth (D.nbr x i) z + 1 := by
  obtain ⟨i, hi⟩ := D.first_slot h
  exact ⟨i, by rw [depth,hi,length_cons]; rfl⟩

theorem depth_zero : D.depth x z = 0 ↔ x = z := by
  refine ⟨fun h => ?_, fun h => h ▸ D.depth_self _⟩
  by_contra hn
  obtain ⟨i,hi⟩ := D.depth_first hn
  omega

theorem depth_one : D.depth x z = 1 ↔ D.graph.Adj x z := by
  refine ⟨fun h => ?_,D.depth_adj⟩
  obtain ⟨i,hi⟩ := D.depth_first (x := x) (z := z) (by intro he; simp [he] at h)
  have e : D.nbr x i = z := D.depth_zero.mp (by omega)
  exact e ▸ D.nbr_adj x i

theorem depth_move (h : D.graph.Adj x y) (z : V) :
    D.depth x z ≤ D.depth y z + 1 := by
  unfold depth
  rcases D.path_step h (z := z) with e|e <;> rw [e,length_cons]
  omega

theorem depth_next (h : D.graph.Adj x y)
    (e : D.depth x z = D.depth y z + 1) :
    D.path x z = cons h (D.path y z) := by
  rcases D.path_step h (z := z) with h'|h'
  · exact h'
  · unfold depth at e
    rw [h', length_cons] at e
    omega

theorem through (h : v ∈ (D.path x z).support) :
    D.depth x z = D.depth x v + D.depth v z := by
  obtain ⟨p,q,hp,hq,e⟩ := (D.simple x z).mem_support_iff_exists_append.mp h
  rw [depth,depth,depth,e,length_append,D.path_eq hp,D.path_eq hq]

theorem depth_map (e : D.graph ≃g D.graph) (x z : V) :
    D.depth (e x) (e z) = D.depth x z := by
  have h : D.path (e x) (e z) = (D.path x z).map e.toHom :=
    D.path_eq (map_isPath_of_injective (f := e.toHom) e.injective (D.simple _ _))
  rw [depth,h,length_map]; rfl

theorem ball_mono (x : V) {k n : ℕ} (h : k ≤ n) : D.ball x k ⊆ D.ball x n :=
  fun _ hz => le_trans hz h

theorem ball_move (h : D.graph.Adj x y) (k : ℕ) : D.ball y k ⊆ D.ball x (k+1) :=
  fun z hz => (D.depth_move h z).trans (Nat.succ_le_succ hz)

theorem ball_succ (x : V) (k : ℕ) :
    D.ball x (k+1) = insert x (⋃ i, D.ball (D.nbr x i) k) := by
  ext z
  simp only [Set.mem_insert_iff,Set.mem_iUnion,ball,mem_setOf_eq]
  constructor
  · intro hz
    by_cases hx : x = z
    · exact Or.inl hx.symm
    obtain ⟨i,hi⟩ := D.depth_first hx
    exact Or.inr ⟨i,by omega⟩
  · rintro (rfl|⟨i,hi⟩)
    · simp
    exact (D.depth_move (D.nbr_adj x i) z).trans (Nat.succ_le_succ hi)

@[simp] theorem ball_zero (x : V) : D.ball x 0 = {x} := by
  ext z
  simp [ball,D.depth_zero,eq_comm]

theorem ball_finite (x : V) (k : ℕ) : (D.ball x k).Finite := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [ball_succ]; exact (finite_iUnion fun i => ih _).insert _

theorem lens_finite (x y : V) (k : ℕ) : (D.lens x y k).Finite :=
  (D.ball_finite _ _).union (D.ball_finite _ _)

theorem lens_overlap (h : D.graph.Adj x y) (k : ℕ) :
    D.ball x (k+1) ∩ D.ball y (k+1) = D.lens x y k := by
  ext z
  simp only [lens,ball,mem_inter_iff,mem_union,mem_setOf_eq,depth]
  rcases D.path_step h (z := z) with e|e <;> rw [e,length_cons] <;> omega

def fan (x : V) (k : ℕ) (I : Finset (Fin (B.deg (D.ty x)))) :=
  D.ball x k ∪ ⋃ i ∈ I, D.ball (D.nbr x i) k

theorem fan_finite (x : V) (k : ℕ) (I) : (D.fan x k I).Finite :=
  (D.ball_finite x k).union (I.finite_toSet.biUnion (fun _ _ => D.ball_finite _ _))

theorem fan_subset (x : V) (k : ℕ) (I) : D.fan x k I ⊆ D.ball x (k+1) := by
  refine union_subset (D.ball_mono _ (Nat.le_succ _)) ?_
  exact iUnion₂_subset fun i _ => D.ball_move (D.nbr_adj _ _) _

theorem fan_univ (x : V) (k : ℕ) : D.fan x k Finset.univ = D.ball x (k+1) := by
  refine Set.Subset.antisymm (D.fan_subset _ _ _) ?_
  rw [ball_succ]
  rintro z (rfl|hz)
  · exact Or.inl (by simp [ball])
  · exact Or.inr (by simpa using hz)

theorem fan_insert (x : V) (k : ℕ) (I) (i) :
    D.fan x k (insert i I) = D.fan x k I ∪ D.lens x (D.nbr x i) k := by
  ext z
  simp only [fan,lens,mem_union,mem_iUnion,Finset.mem_insert]
  grind

theorem fan_overlap (x : V) (k : ℕ) (I : Finset (Fin (B.deg (D.ty x)))) (i) (hi : i ∉ I) :
    D.fan x k I ∩ D.lens x (D.nbr x i) k = D.ball x k := by
  refine Set.Subset.antisymm ?_ (fun _ hz => ⟨Or.inl hz, Or.inl hz⟩)
  rintro z ⟨h,h'⟩
  by_contra hn
  obtain ⟨j,hj⟩ := mem_iUnion.mp (h.resolve_left hn)
  obtain ⟨hj,hz⟩ := mem_iUnion.mp hj
  have first (s : Fin (B.deg (D.ty x))) (hs : z ∈ D.ball (D.nbr x s) k) :
      D.path x z = cons (D.nbr_adj x s) (D.path (D.nbr x s) z) := by
    rcases D.path_step (D.nbr_adj x s) (z := z) with h₁|h₁
    · exact h₁
    · change (D.path _ _).length ≤ k at hs
      rw [h₁,length_cons] at hs
      exact (hn (show (D.path x z).length ≤ k by omega)).elim
  have e := (cons.inj ((first j hz).symm.trans (first i (h'.resolve_left hn)))).1
  exact hi (D.nbr_inj x e ▸ hj)

/-- If v is off the path from x to z, its first steps towards
x and z are the same. -/
theorem redirect (h : D.graph.Adj v u) (e : D.depth v x = D.depth u x + 1)
    (hn : v ∉ (D.path x z).support) :
    D.path v z = cons h (D.path u z) := by
  apply D.path_eq
  apply (D.simple _ _).cons
  intro hv
  have m := D.path_subset ((D.path u x).append (D.path x z)) hv
  rw [mem_support_append_iff] at m
  have t := D.through (m.resolve_right hn)
  rw [D.depth_adj h.symm] at t
  omega

/-- The overlap contains v and u. In the new shell w is a child of v.
All old labels are at v or reached through u. -/
def Covered (A B' : Set V) : Prop :=
  ∀ w ∈ B' \ A, ∃ v ∈ A ∩ B', ∃ u ∈ A ∩ B',
    D.graph.Adj v w ∧ ∃ h : D.graph.Adj v u, w ≠ u ∧
      ∀ z ∈ A, z = v ∨ D.path v z = cons h (D.path u z)

theorem covered_of_bounds {A B' : Set V} (h : D.graph.Adj x y)
    (ha : D.ball x (k+1) ⊆ A) (hb : D.ball y (k+1) ⊆ B')
    (ha' : A ⊆ D.ball x (k+2)) (hb' : B' ⊆ D.lens x y (k+1))
    (hc : A ∩ B' ⊆ D.ball x (k+1)) : D.Covered A B' := by
  intro w hw
  have dx : k+1 < D.depth x w := lt_of_not_ge (fun h => hw.2 (ha h))
  have dy : D.depth y w ≤ k+1 := (hb' hw.1).resolve_left (fun h => hw.2 (ha h))
  have le := D.depth_move h w
  have e : D.depth w y = k+1 := by rw [D.depth_comm]; omega
  obtain ⟨i,hi⟩ := D.depth_first (x := w) (z := y) (fun he => by rw [he,depth_self] at e; omega)
  let v := D.nbr w i
  have vw : D.graph.Adj v w := (D.nbr_adj _ _).symm
  have vy : D.depth v y = k := by change D.depth w y = D.depth v y + 1 at hi; omega
  have vx : D.depth v x = k+1 := by
    have m := D.depth_move h v
    rw [D.depth_comm x v, D.depth_comm y v] at m
    have n := D.depth_move vw.symm x
    rw [D.depth_comm w x] at n
    omega
  obtain ⟨j,hj⟩ := D.depth_first (x := v) (z := x) (fun he => by rw [he,depth_self] at vx; omega)
  let u := D.nbr v j
  have vu : D.graph.Adj v u := D.nbr_adj _ _
  have ux : D.depth u x = k := by change D.depth v x = D.depth u x + 1 at hj; omega
  refine ⟨v,⟨ha (by change D.depth x v ≤ _; rw [D.depth_comm,vx]),
    hb (by change D.depth y v ≤ _; rw [D.depth_comm,vy]; omega)⟩,
    u,⟨ha (by change D.depth x u ≤ _; rw [D.depth_comm,ux]; omega),
    hb (D.ball_move h.symm k (by change D.depth x u ≤ _; rw [D.depth_comm,ux]))⟩,
    vw,vu,fun eq => ?_,fun z hz => ?_⟩
  · rw [D.depth_comm x w,eq,ux] at dx
    omega
  · by_cases eq : z = v
    · exact Or.inl eq
    right
    apply D.redirect vu (x := x) hj
    intro m
    have dz := D.through m
    rw [D.depth_comm x v,vx] at dz
    have up : D.depth x z ≤ k+2 := ha' hz
    have nz : D.depth v z ≠ 0 := fun he => eq (D.depth_zero.mp he).symm
    have e' : D.depth v z = 1 := by omega
    have yz := D.depth_move (D.depth_one.mp e').symm y
    rw [D.depth_comm z y,vy] at yz
    have b : D.depth x z ≤ k+1 := hc ⟨hz,hb yz⟩
    omega

theorem lens_covered (h : D.graph.Adj x y) (k : ℕ) :
    D.Covered (D.ball x (k+1)) (D.ball y (k+1)) :=
  D.covered_of_bounds h (Subset.refl _) (Subset.refl _)
    (D.ball_mono _ (Nat.le_succ _)) (fun _ h => Or.inr h) inter_subset_left

theorem fan_covered (x : V) (k : ℕ) (I : Finset (Fin (B.deg (D.ty x)))) (i) (hi : i ∉ I) :
    D.Covered (D.fan x (k+1) I) (D.lens x (D.nbr x i) (k+1)) := by
  refine D.covered_of_bounds (k := k) (D.nbr_adj _ _) (fun _ h => Or.inl h)
    (fun _ h => Or.inr h) (D.fan_subset _ _ _) (Subset.refl _) ?_
  rw [D.fan_overlap x (k+1) I i hi]

end GaussianWave.TypedTree

end

/-!
# Regression from the scalar cavity recursion

For a path u,v,w, the value at w has linear regression on u and v
against every value on the u side, and also against v itself. The
identity is real. It needs neither a pseudoinverse nor a complex
conditional distribution.
-/

noncomputable section
namespace GaussianWave
open SimpleGraph SimpleGraph.Walk Set
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {l : ℝ}

/-- Each new row is predicted on A by a pair of rows in the overlap. -/
def Predicts (K : V → V → ℝ) (A B : Set V) : Prop :=
  ∀ w : B, ∃ u v : ↥(A ∩ B), ∃ a b : ℝ,
    ∀ z ∈ A, K z w = a * K z u + b * K z v

theorem Predicts.scale {K : V → V → ℝ} {A B : Set V} (H : Predicts K A B) (c : ℝ) :
    Predicts (fun x y => c * K x y) A B := by
  intro w
  obtain ⟨u,v,a,b,h⟩ := H w
  exact ⟨u,v,a,b,fun z hz => by dsimp; rw [h z hz]; ring⟩

theorem two_real_coefficients {k : ℂ} (hk : 0 < k.im) (h : ℂ) :
    ∃ a b : ℝ, (h + b) * k = (a : ℂ) := by
  let b := -(h*k).im/k.im
  refine ⟨((h + b) * k).re,b,?_⟩
  apply Complex.ext
  · simp
  rw [add_mul,Complex.add_im,Complex.mul_im (b:ℂ),Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_im]
  simp [b,div_mul_cancel₀ _ hk.ne']
  ring

theorem regression_im {k h : ℂ} {a b : ℝ} (hc : (h + b) * k = (a:ℂ)) {p q : ℂ}
    (hp : q + k * p = 0 ∨ q + k * p = k) :
    (-h*q).im = a * p.im + b * q.im := by
  have m : ((h + b) * (q + k*p)).im = 0 := by
    rcases hp with e|e
    · simp [e]
    · rw [e,hc,Complex.ofReal_im]
  rw [mul_add, ← mul_assoc, hc, add_mul] at m
  rw [neg_mul, Complex.neg_im]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re] at m ⊢
  linarith

namespace TypedTree
variable (D : TypedTree B V) (C : Boundary B l) {u v w z : V}

theorem parent_regression (vw : D.graph.Adj v w) (vu : D.graph.Adj v u) (ne : w ≠ u) :
    ∃ a b : ℝ, ∀ z, (z = v ∨ D.path v z = cons vu (D.path u z)) →
      D.kernel C z w = a * D.kernel C z u + b * D.kernel C z v := by
  obtain ⟨a,b,hc⟩ := two_real_coefficients (D.cavity_pos C vu.symm) (D.cavity C v w)
  refine ⟨a,b,fun z hz => ?_⟩
  have next : D.path w z = cons vw.symm (D.path v z) := by
    rcases D.path_step vw (z := z) with e|e
    · rcases hz with rfl|h
      · have l := congrArg Walk.length e
        simp [D.path_self] at l
      exact (ne (cons.inj (e.symm.trans h)).1).elim
    · exact e
  rw [D.kernel_symm C z w,D.kernel_symm C z u,D.kernel_symm C z v,
    kernel,kernel,kernel,D.green_branch C vw.symm next]
  apply regression_im hc
  rcases hz with rfl|h
  · right
    rw [D.green_self, D.green_adj C vu.symm, D.neighbor_diagonal C vu.symm]
    ring
  · left
    rw [D.green_branch C vu h]
    ring

theorem Covered.predicts {A B' : Set V} (H : D.Covered A B') :
    Predicts (D.kernel C) A B' := by
  intro w
  by_cases h : w.val ∈ A
  · exact ⟨⟨w, h, w.property⟩,⟨w, h, w.property⟩,1,0,fun z _ => by simp⟩
  obtain ⟨v,hv,u,hu,vw,vu,ne,hz⟩ := H w ⟨w.property,h⟩
  obtain ⟨a,b,r⟩ := D.parent_regression C vw vu ne
  exact ⟨⟨u,hu⟩,⟨v,hv⟩,a,b,fun z h => r z (hz z h)⟩

end TypedTree
end GaussianWave

end

/-!
# Independence of orthogonal blocks of a Gaussian, including singular laws

The index sets need not have the same cardinality. No nondegeneracy
of the joint covariance or of either block is needed.
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

theorem dual_coords (L : StrongDual ℝ (ι → ℝ)) :
    ∃ v, ∀ x, L x = v ⬝ᵥ x := by
  classical
  refine ⟨fun i => L (Pi.single i 1),fun x => ?_⟩
  have s : (∑ i, x i • (Pi.single i (1:ℝ) : ι → ℝ)) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = L (∑ i, x i • (Pi.single i (1:ℝ) : ι → ℝ)) := congrArg L s.symm
    _ = _ := by simp [map_sum,dotProduct,mul_comm]

variable {μ : Measure (ι → ℝ)} [IsGaussian μ] {K : Matrix ι ι ℝ}

theorem CenteredCov.dual_zero (H : CenteredCov μ K) (L : StrongDual ℝ (ι → ℝ)) :
    ∫ x, L x ∂μ = 0 := by
  obtain ⟨v,hv⟩ := dual_coords L
  simp_rw [hv]
  exact H.linear_mean _

theorem CenteredCov.blocks_indep (H : CenteredCov μ K)
    (A : (ι → ℝ) →L[ℝ] (κ → ℝ)) (Z : (ι → ℝ) →L[ℝ] (τ → ℝ))
    (orth : ∀ i j, (∫ x, A x i * Z x j ∂μ) = 0) :
    IndepFun A Z μ := by
  apply (indepFun_iff_charFunDual_prod A.continuous.measurable.aemeasurable
    Z.continuous.measurable.aemeasurable).mpr
  intro L
  let p := L.comp (.inl ℝ (κ → ℝ) (τ → ℝ))
  let q := L.comp (.inr ℝ (κ → ℝ) (τ → ℝ))
  have s : ⇑(L.comp (A.prod Z)) = fun x => p (A x) + q (Z x) := by
    funext x
    change L (A x, Z x) = L (A x, 0) + L (0, Z x)
    rw [← map_add]
    simp
  have hA (i : κ) : MemLp (fun x => A x i) 2 μ :=
    IsGaussian.memLp_dual μ ((ContinuousLinearMap.proj i).comp A) _ (by simp)
  have hZ (j : τ) : MemLp (fun x => Z x j) 2 μ :=
    IsGaussian.memLp_dual μ ((ContinuousLinearMap.proj j).comp Z) _ (by simp)
  have hp : MemLp (fun x => p (A x)) 2 μ := IsGaussian.memLp_dual μ (p.comp A) _ (by simp)
  have hq : MemLp (fun x => q (Z x)) 2 μ := IsGaussian.memLp_dual μ (q.comp Z) _ (by simp)
  have cross : cov[fun x => p (A x), fun x => q (Z x); μ] = 0 := by
    rw [covariance_eq_sub hp hq, show (∫ x, p (A x) ∂μ) = 0 from H.dual_zero (p.comp A),
      zero_mul, sub_zero]
    obtain ⟨a,ha⟩ := dual_coords p
    obtain ⟨b,hb⟩ := dual_coords q
    have aux (i : κ) : (∫ x, A x i * q (Z x) ∂μ) = 0 := by
      simp_rw [hb,dotProduct,Finset.mul_sum]
      rw [integral_finset_sum _ (f := fun j x => A x i * (b j * Z x j))
        (fun j _ => (hA i).integrable_mul ((hZ j).const_mul _))]
      apply Finset.sum_eq_zero
      intro j _
      simp_rw [mul_left_comm _ (b j),integral_const_mul,orth,mul_zero]
    simp only [Pi.mul_apply,ha,dotProduct,Finset.sum_mul]
    rw [integral_finset_sum _ (f := fun i x => a i * A x i * q (Z x))
      (fun i _ => ((hA i).const_mul _).integrable_mul hq)]
    simp_rw [mul_assoc, integral_const_mul,aux,mul_zero,Finset.sum_const_zero]
  change charFunDual (μ.map (A.prod Z)) L =
    charFunDual (μ.map A) p * charFunDual (μ.map Z) q
  rw [charFunDual_map, charFunDual_map, charFunDual_map,
    IsGaussian.charFunDual_eq,IsGaussian.charFunDual_eq,IsGaussian.charFunDual_eq,
    ← Complex.exp_add]
  simp_rw [integral_complex_ofReal,H.dual_zero]
  rw [s,variance_fun_add hp hq,cross]
  simp only [mul_zero,add_zero,Complex.ofReal_zero,Complex.ofReal_add,ContinuousLinearMap.coe_comp',
    Function.comp_def]
  congr 1
  ring

end GaussianWave

end

/-!
# Regional laws and relative entropy

Use the actual coordinate map into the type of functions on a subset,
including when its law is singular in the ambient space. A change of
enumeration or a type-preserving automorphism does not change the cost.
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set
variable {V : Type*} {ι : Type*} {μ ν : Measure (V → ℝ)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

namespace Region

def law (μ : Measure (V → ℝ)) (S : Set V) :=
  μ.map (restrictLabels (fun i : S => i.val))

instance law_prob (S : Set V) : IsProbabilityMeasure (law μ S) :=
  Measure.isProbabilityMeasure_map (measurable_restrictLabels _).aemeasurable

def F (μ ν : Measure (V → ℝ)) (S : Set V) := cost (law μ S) (law ν S)
def Finite (μ ν : Measure (V → ℝ)) (S : Set V) := FiniteCost (law μ S) (law ν S)

variable {S U : Set V}

def trim (h : S ⊆ U) (x : U → ℝ) (i : S) := x ⟨i,h i.property⟩

theorem trim_meas (h : S ⊆ U) : Measurable (trim h) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem law_trim (μ : Measure (V → ℝ)) (h : S ⊆ U) :
    (law μ U).map (trim h) = law μ S := by
  rw [law, Measure.map_map (trim_meas _) (measurable_restrictLabels _)]
  rfl

theorem Finite.mono (H : Finite μ ν U) (h : S ⊆ U) :
    Finite μ ν S ∧ F μ ν S ≤ F μ ν U := by
  have a := FiniteCost.map H (trim_meas h)
  rwa [law_trim,law_trim] at a

theorem Finite.nonneg (H : Finite μ ν S) : 0 ≤ F μ ν S := FiniteCost.nonneg H

theorem Finite.zero_iff (H : Finite μ ν S) :
    F μ ν S = 0 ↔ law μ S = law ν S := FiniteCost.zero_iff H

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem congr_law {S : Set V} (h : law μ S = law ν S) {v : ι → V}
    (hs : ∀ i, v i ∈ S) : μ.map (restrictLabels v) = ν.map (restrictLabels v) := by
  let u (i : ι) : S := ⟨v i,hs i⟩
  have e := congrArg (Measure.map (restrictLabels u)) h
  rw [law, law, Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _),
    Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _)] at e
  exact e

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem law_ext {S : Set V} {v : ι → V} (onto : ∀ z ∈ S, ∃ i, v i = z)
    (h : μ.map (restrictLabels v) = ν.map (restrictLabels v)) : law μ S = law ν S := by
  choose u hu using fun z : S => onto z z.property
  have e := congrArg (Measure.map (restrictLabels u)) h
  have t : restrictLabels u ∘ restrictLabels v = restrictLabels (fun z : S => z.val) := by
    funext x z
    simp [restrictLabels,hu]
  rw [Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _),
    Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _),t] at e
  exact e

theorem restrict_le (H : Finite μ ν U) (f : S → U)
    (m : (law μ U).map (restrictLabels f) = law μ S)
    (n : (law ν U).map (restrictLabels f) = law ν S) :
    Finite μ ν S ∧ F μ ν S ≤ F μ ν U := by
  have e := FiniteCost.map H (measurable_restrictLabels f)
  rwa [m,n] at e

structure GaussianRef (ν : Measure (V → ℝ)) (K : V → V → ℝ) : Prop where
  normal : ∀ (S : Set V) [Fintype S], IsGaussian (law ν S)
  moments : ∀ (S : Set V) [Fintype S], CenteredCov (law ν S)
    (Matrix.of fun i j : S => K i j)

end Region

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T}
    {D : TypedTree B V} (X Y : Process D) {l : ℝ}

namespace Process
open Region

theorem law_preserved (S U : Set V) (e : D.graph ≃g D.graph) (he : D.Preserves e)
    (h : ∀ x ∈ S, e x ∈ U) :
    (law X.μ U).map (restrictLabels (fun i : S => (⟨e i,h i i.property⟩ : U))) =
      law X.μ S := by
  unfold law
  rw [Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _)]
  have a := congrArg (Measure.map (restrictLabels (fun i : S => i.val))) (X.invariant e he)
  rw [Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _)] at a
  exact a

theorem cost_preserved (S U : Set V) (e : D.graph ≃g D.graph) (he : D.Preserves e)
    (h : ∀ x, x ∈ S ↔ e x ∈ U) (H : Region.Finite X.μ Y.μ U) :
    Region.Finite X.μ Y.μ S ∧ F X.μ Y.μ S = F X.μ Y.μ U := by
  have a := fun x => (h x).mp
  obtain ⟨f,hf⟩ := restrict_le H _ (X.law_preserved S U e he a) (Y.law_preserved S U e he a)
  have b : ∀ x ∈ U, e.symm x ∈ S := by intro x hx; simpa [h] using hx
  have ht : D.Preserves e.symm := by
    intro x
    simpa using (he (e.symm x)).symm
  exact ⟨f,le_antisymm hf (restrict_le f _ (X.law_preserved U S e.symm ht b)
    (Y.law_preserved U S e.symm ht b)).2⟩

theorem gaussian_restriction (G : X.Gaussian) (v : ι → V) [Fintype ι] :
    IsGaussian (X.μ.map (restrictLabels v)) := by
  let e := Fintype.equivFin ι
  let u := v ∘ e.symm
  let f : Vec (Fintype.card ι) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := restrictLabels e, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  haveI := G u
  have h := isGaussian_map (μ := X.μ.map (restrictLabels u)) f.toContinuousLinearMap
  change IsGaussian ((X.μ.map (restrictLabels u)).map (restrictLabels e)) at h
  have a : restrictLabels e ∘ restrictLabels u = restrictLabels v := by
    funext z i
    simp [restrictLabels,u]
  rwa [Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _),a] at h

theorem gaussian_ref {K : V → V → ℝ} (M : X.Eigen K) (G : X.Gaussian)
    (sq : ∀ v, MemLp (fun z => z v) 2 X.μ) : GaussianRef X.μ K where
  normal S _ := X.gaussian_restriction G _
  moments S _ := by
    have hm := (measurable_restrictLabels (fun i : S => i.val)).aemeasurable (μ := X.μ)
    unfold law
    refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hm).mpr (sq _)
    · rw [integral_map hm (measurable_pi_apply i).aestronglyMeasurable]
      exact M.centered _
    · rw [integral_map hm ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
      exact M.kernel _ _

end Process
end GaussianWave

end

/-!
# The two inequalities on actual tree marginals

Use a centered Gaussian reference with kernel a multiple of the boundary
kernel. Construct the independent residual on a whole new shell at once.
-/

noncomputable section
namespace GaussianWave.Region
open MeasureTheory ProbabilityTheory Matrix Set
variable {V : Type*} {A B : Set V} {K : V → V → ℝ}
    {μ ν : Measure (V → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem supermodular (G : GaussianRef ν K) (ha : A.Finite) (hb : B.Finite)
    (P : Predicts K A B) (J : Finite μ ν (A ∪ B)) :
    F μ ν A + F μ ν B ≤ F μ ν (A ∪ B) + F μ ν (A ∩ B) := by
  classical
  letI := ha.fintype
  letI := hb.fintype
  letI := (ha.union hb).fintype
  letI := (ha.inter_of_left B).fintype
  haveI := G.normal (A ∪ B)
  let m := law ν (A ∪ B)
  have C := G.moments (A ∪ B)
  choose u v a b spec using P
  let ia : A ⊆ A ∪ B := subset_union_left
  let ib : B ⊆ A ∪ B := subset_union_right
  let iw : A ∩ B ⊆ A := inter_subset_left
  let pr : (↥(A ∩ B) → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun y j => a j * y (u j) + b j * y (v j)
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring }
  let L : (↥(A ∪ B) → ℝ) →L[ℝ] (A → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := trim ia, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let Z : (↥(A ∪ B) → ℝ) →L[ℝ] (B → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => trim ib x - pr (trim iw (L x))
        map_add' := by
          intro x y
          rw [map_add,show trim iw (L x + L y) = trim iw (L x) + trim iw (L y) from rfl,
            map_add,show trim ib (x+y) = trim ib x + trim ib y from rfl]
          abel
        map_smul' := by
          intro c x
          rw [map_smul,show trim iw (c • L x) = c • trim iw (L x) from rfl,
            map_smul,show trim ib (c • x) = c • trim ib x from rfl,smul_sub]
          rfl }
  have orth (i : A) (j : B) : (∫ x, L x i * Z x j ∂m) = 0 := by
    let I : ↥(A ∪ B) := ⟨i, ia i.property⟩
    let J' : ↥(A ∪ B) := ⟨j, ib j.property⟩
    let U : ↥(A ∪ B) := ⟨u j, ia (u j).property.1⟩
    let W : ↥(A ∪ B) := ⟨v j, ia (v j).property.1⟩
    change (∫ x, x I * (x J' - (a j * x U + b j * x W)) ∂law ν (A ∪ B)) = 0
    have hi (k : ↥(A ∪ B)) : Integrable (fun x => x I * x k) (law ν (A ∪ B)) :=
      (C.square I).integrable_mul (C.square k)
    have hs : Integrable (fun x => a j * (x I * x U) + b j * (x I * x W)) (law ν (A ∪ B)) :=
      ((hi U).const_mul _).add ((hi W).const_mul _)
    simp_rw [mul_sub,mul_add,mul_left_comm _ (a j),mul_left_comm _ (b j)]
    rw [integral_sub (hi J') hs,
      integral_add ((hi U).const_mul _) ((hi W).const_mul _),
      integral_const_mul,integral_const_mul,C.pair,C.pair,C.pair]
    exact sub_eq_zero.mpr (spec j i i.property)
  let g := fun p : (↥(A ∩ B) → ℝ) × (B → ℝ) => p.2 + pr p.1
  have h : Glue.Extension m (trim ia) (trim ib) (trim iw) Z g := by
    refine ⟨trim_meas _,trim_meas _,trim_meas _,Z.continuous.measurable,?_,
      C.blocks_indep L Z orth,fun x => ?_⟩
    · exact measurable_snd.add (pr.toContinuousLinearMap.continuous.measurable.comp measurable_fst)
    · exact (sub_add_cancel (trim ib x) (pr (trim iw (trim ia x)))).symm
  have r := h.supermodular J
  have e : trim iw ∘ trim ia = trim (show A ∩ B ⊆ A ∪ B from iw.trans ia) := rfl
  unfold m at r
  rwa [e,law_trim,law_trim,law_trim,law_trim,law_trim,law_trim] at r

variable {T : Type*} [Fintype T] [DecidableEq T] {B' : Types T}
  {D : TypedTree B' V} {l c : ℝ} {C : Boundary B' l}

def WaveRef (D : TypedTree B' V) (C : Boundary B' l) (c : ℝ) (ν : Measure (V → ℝ)) :=
  GaussianRef ν (fun i j => c * D.kernel C i j)

theorem edge_step (G : WaveRef D C c ν) {x y : V} (h : D.graph.Adj x y) (k : ℕ)
    (J : Finite μ ν (D.lens x y (k+1))) :
    F μ ν (D.ball x (k+1)) + F μ ν (D.ball y (k+1)) ≤
      F μ ν (D.lens x y (k+1)) + F μ ν (D.lens x y k) := by
  have e := supermodular G (D.ball_finite x (k+1)) (D.ball_finite y (k+1))
    ((D.lens_covered h k).predicts D C |>.scale c) J
  rwa [D.lens_overlap h] at e

theorem vertex_step (G : WaveRef D C c ν) (x : V) (k : ℕ)
    (J : Finite μ ν (D.ball x (k+2))) :
    F μ ν (D.ball x (k+1)) +
      (∑ i, (F μ ν (D.lens x (D.nbr x i) (k+1)) - F μ ν (D.ball x (k+1)))) ≤
        F μ ν (D.ball x (k+2)) := by
  suffices q : ∀ I : Finset (Fin (B'.deg (D.ty x))), F μ ν (D.ball x (k+1)) +
      (∑ i ∈ I, (F μ ν (D.lens x (D.nbr x i) (k+1)) - F μ ν (D.ball x (k+1)))) ≤
        F μ ν (D.fan x (k+1) I) by simpa only [D.fan_univ] using q Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp [TypedTree.fan]
  | @insert i I hi ih =>
    have j := (J.mono (D.fan_subset x (k+1) (insert i I))).1
    rw [D.fan_insert] at j
    have p := supermodular G (D.fan_finite x (k+1) I) (D.lens_finite x (D.nbr x i) (k+1))
      ((D.fan_covered x k I i hi).predicts D C |>.scale c) j
    rw [D.fan_overlap x (k+1) I i hi] at p
    rw [Finset.sum_insert hi, D.fan_insert]
    linarith

end GaussianWave.Region

end

/-!
# The level shift and its equality mechanism

The vertex and edge defects are exact differences, so the same
calculation also transports additive quantities, such as dimension.
The averaging proof uses the ordered slot multiplicities.
-/

noncomputable section
namespace GaussianWave
variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T}

structure Levels (B : Types T) where
  vertex : ℕ → T → ℝ
  edge : ℕ → (a : T) → Fin (B.deg a) → ℝ

namespace Levels
variable (P : Levels B)

def value (k : ℕ) := contrast B (P.vertex k) (P.edge k)

def joint (k : ℕ) (a : T) :=
  P.vertex (k+1) a -
    (P.vertex k a + ∑ i, (P.edge (k+1) a i - P.vertex k a))

def pairDefect (k : ℕ) (a : T) (i : Fin (B.deg a)) :=
  P.edge (k+1) a i + P.edge k a i -
    (P.vertex k a + P.vertex k (B.dst a i))

def Sharp (k : ℕ) := (∀ a, P.joint k a = 0) ∧ ∀ a i, P.pairDefect k a i = 0

def Nonneg : Prop := ∀ k, (∀ a, 0 ≤ P.joint k a) ∧ ∀ a i, 0 ≤ P.pairDefect k a i

theorem shift (k : ℕ) :
    P.value (k+1) - P.value k =
      (∑ a, B.w a * P.joint k a) + B.total (P.pairDefect k) / 2 := by
  let d := fun a i => P.vertex k a - P.vertex k (B.dst a i)
  have zero : B.total d = 0 := by
    apply B.total_antisymm
    intro a i b j h h'
    simp [d,h,h']
  rw [← sub_zero (B.total (P.pairDefect k)),← zero]
  unfold value contrast Types.total
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [joint,pairDefect,d,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem sharp_iff (H : P.Nonneg) (k : ℕ) :
    P.value (k+1) = P.value k ↔ P.Sharp k := by
  have p := (H k).1
  have q := (H k).2
  have hp := fun a (_ : a ∈ Finset.univ) => mul_nonneg (B.positive a).le (p a)
  rw [← sub_eq_zero,P.shift,add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg hp) (div_nonneg (B.total_nonneg q) (by norm_num)),
    div_eq_zero_iff, or_iff_left (by norm_num : (2:ℝ) ≠ 0),
    B.total_zero_iff q,Finset.sum_eq_zero_iff_of_nonneg hp]
  simp [Sharp, fun a => (B.positive a).ne']

theorem increasing (H : P.Nonneg) : Monotone P.value := by
  apply monotone_nat_of_le_succ
  intro k
  rw [← sub_nonneg, P.shift]
  exact add_nonneg (Finset.sum_nonneg (fun a _ => mul_nonneg (B.positive a).le ((H k).1 a)))
    (div_nonneg (B.total_nonneg (H k).2) (by norm_num))

theorem constant (H : ∀ k, P.Sharp k) (k : ℕ) : P.value k = P.value 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have r := P.shift k
    simp [(H k).1,Types.total,(H k).2] at r
    exact (sub_eq_zero.mp r).trans ih

theorem next_zero {k : ℕ} (H : P.Sharp k) (V : ∀ a, P.vertex k a = 0)
    (E : ∀ a i, P.edge k a i = 0) :
    (∀ a, P.vertex (k+1) a = 0) ∧ ∀ a i, P.edge (k+1) a i = 0 := by
  have q (a i) : P.edge (k+1) a i = 0 := by simpa [pairDefect,V,E] using H.2 a i
  exact ⟨fun a => by simpa [joint,V,q] using H.1 a,q⟩

theorem zero_through (H : P.Nonneg) (V : ∀ a, P.vertex 0 a = 0)
    (E : ∀ a i, P.edge 0 a i = 0) {n : ℕ} (h : P.value n ≤ 0) :
    (∀ a, P.vertex n a = 0) ∧ ∀ a i, P.edge n a i = 0 := by
  induction n with
  | zero => exact ⟨V,E⟩
  | succ n ih =>
    have m := P.increasing H (Nat.le_succ n)
    obtain ⟨v,e⟩ := ih (m.trans h)
    have z : P.value n = 0 := by simp [value,contrast,v,e]
    exact P.next_zero ((P.sharp_iff H n).mp (le_antisymm (h.trans z.ge) m)) v e

end Levels
end GaussianWave

end
