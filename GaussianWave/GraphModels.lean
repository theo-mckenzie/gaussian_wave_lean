import GaussianWave.Biregular
import GaussianWave.LiftCounting

/-! Counting edge colorings gives the density for uniformly numbered lifts. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Config.Numbering
namespace Types

namespace Parts
variable (P : B.Parts)
variable (R : B.Base) (u : P.equalFibers)

def Zcount (g : Shuffle P.color) := P.colorings R (P.draw g)

theorem rotation_Z (s : P.Orders) (g : Shuffle P.color) :
    P.Zcount R (P.shuffleBy s g) = P.Zcount R g := by
  unfold Zcount colorings
  rw [← Equiv.sum_comp (P.followOrders s)
    (fun t => if P.compatible R (P.draw g) t then (1:ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro t _
  rw [P.compatible_iff,P.compatible_iff]
  rfl

def liftNorm := (card P.Orders : ℝ) * P.matchRatio R

include u
theorem mean_colorings (f : Pairing P.Port → ℝ)
    (h : ∀ s g, f (P.draw (P.shuffleBy s g)) = f (P.draw g)) :
    (draws P.color).mean (fun g => P.Zcount R g * f (P.draw g)) =
      P.liftNorm R * (Law.uniform (P.marked_pos R u)).mean (fun Q => f Q.val) := by
  let A := fun s g => if P.compatible R (P.draw g) s then f (P.draw g) else 0
  have a (s : P.Orders) : (draws P.color).mean (A s) =
      P.matchRatio R * (Law.uniform (P.marked_pos R u)).mean (fun Q => f Q.val) := by
    let F := fun g => if P.fixedMarks R g then f (P.draw g) else 0
    refine Eq.trans ?_ (P.conditional_match R u f)
    refine Eq.trans ?_ (Law.uniform_reindex (shuffle_pos P.color) (P.shuffleBy s) F)
    apply congrArg (draws P.color).mean
    funext g
    unfold A F fixedMarks
    rw [P.compatible_iff,h]
    rfl
  have w : (fun g => P.Zcount R g * f (P.draw g)) = ∑ s, A s := by
    funext g
    simp only [Finset.sum_apply,A,Zcount,colorings,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [w,map_sum]
  simp_rw [a]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,liftNorm,mul_assoc]

theorem liftNorm_pos : 0 < P.liftNorm R :=
  mul_pos (Nat.cast_pos.mpr P.orders_pos) (P.match_pos R u)

theorem mean_Z : (draws P.color).mean (P.Zcount R) = P.liftNorm R := by
  have q := P.mean_colorings R u (fun _ => 1) (fun _ _ => rfl)
  simpa only [mul_one,Law.avg_const] using q

def liftLaw (u : P.equalFibers) : Law (Shuffle P.color) where
  p g := (draws P.color).p g * P.Zcount R g / P.liftNorm R
  nonneg g := div_nonneg (mul_nonneg ((draws _).nonneg _) (P.coloring_nn R _))
    (P.liftNorm_pos R u).le
  mass := by
    rw [← Finset.sum_div]
    exact (div_eq_iff (P.liftNorm_pos R u).ne').mpr (by rw [one_mul];exact P.mean_Z R u)

theorem lift_mean (f : Shuffle P.color → ℝ) :
    (P.liftLaw R u).mean f =
      (draws P.color).mean (fun g => P.Zcount R g * f g) / P.liftNorm R := by
  simp only [Law.mean,LinearMap.coe_mk,AddHom.coe_mk,liftLaw,div_mul_eq_mul_div,
    ← Finset.sum_div,mul_assoc]

theorem lift_invariant (f : Pairing P.Port → ℝ)
    (h : ∀ s g, f (P.draw (P.shuffleBy s g)) = f (P.draw g)) :
    (P.liftLaw R u).mean (fun g => f (P.draw g)) =
      (Law.uniform (P.marked_pos R u)).mean (fun Q => f Q.val) := by
  rw [P.lift_mean,P.mean_colorings R u f h,mul_div_cancel_left₀ _ (P.liftNorm_pos R u).ne']

theorem Z_second :
    (draws P.color).mean (fun g => (P.Zcount R g)^2) =
      P.liftNorm R * (Law.uniform (P.marked_pos R u)).mean (fun Q => P.colorings R Q.val) := by
  simp only [sq]
  exact P.mean_colorings R u (P.colorings R) (P.rotation_Z R)

def permutations_pos (i : I) :
    0 < card (R.edge.Side → Equiv.Perm (Fin (P.n i))) := card_pos_iff.mpr ⟨fun _ => Equiv.refl _⟩

def liftMatrix (i : I) (f : R.edge.Side → Equiv.Perm (Fin (P.n i))) :=
  P.matrix (((P.matchings R u i).symm f).val)

theorem lift_test (i : I) (f : P.MatrixTest) :
    (P.liftLaw R u).mean (fun g => f (P.matrix (P.draw g))) =
    (Law.uniform (P.permutations_pos R i)).mean (fun s => f (P.liftMatrix R u i s)) := by
  rw [P.lift_invariant R u (fun Q => f (P.matrix Q))
    (fun s g => congrArg f (P.matrix_rotation g s)),Law.mean_uniform,Law.mean_uniform]
  exact congrArg₂ (fun a b : ℝ => a/b)
    (Equiv.sum_comp (P.matchings R u i).symm (fun Q => f (P.matrix Q.val))).symm
    (congrArg Nat.cast (card_congr (P.matchings R u i)))

end Parts
end Types
end GaussianWave
end

/-! Second moment domination of lift event probabilities. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Config.Numbering
namespace Types

namespace Parts
variable (P : B.Parts)
variable (R : B.Base) (u : P.equalFibers)

theorem uniform_CS {J : Type} [Fintype J] (h : 0 < card J) (f : J → ℝ) (A : J → Prop) :
    ((Law.uniform h).mean (fun x => f x * if A x then 1 else 0))^2 ≤
      (Law.uniform h).mean (fun x => (f x)^2) * (Law.uniform h).prob A := by
  have t := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun x => if A x then 1 else 0)
  have q (x : J) : ((if A x then 1 else 0 : ℝ))^2 = if A x then 1 else 0 := by
    split <;> norm_num
  simp_rw [q] at t
  unfold Law.prob
  rw [Law.mean_uniform,Law.mean_uniform,Law.mean_uniform,div_pow,div_mul_div_comm,←sq]
  exact div_le_div_of_nonneg_right t (sq_nonneg _)

def liftCost := Real.exp P.pairError * (card P.Histograms:ℝ) * Real.exp P.markError

include u
theorem lift_variance :
    (draws P.color).mean (fun g => (P.Zcount R g)^2) ≤ P.liftCost * (P.liftNorm R)^2 := by
  rw [P.Z_second R u]
  refine (mul_le_mul_of_nonneg_left (P.planted_count R u) (P.liftNorm_pos R u).le).trans ?_
  rw [sq,mul_left_comm P.liftCost]
  apply mul_le_mul_of_nonneg_left _ (P.liftNorm_pos R u).le
  unfold liftCost liftNorm
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (P.cost_lower R u) (Nat.cast_nonneg (α := ℝ) (card P.Orders)))
    (Nat.cast_nonneg (card P.Histograms))) (Real.exp_pos _).le).trans_eq (by ring)

theorem lift_domination (A : Shuffle P.color → Prop) :
    ((P.liftLaw R u).prob A)^2 ≤ P.liftCost * (draws P.color).prob A := by
  rw [Law.prob,P.lift_mean,div_pow,div_le_iff₀ (sq_pos_of_pos (P.liftNorm_pos R u))]
  refine (uniform_CS (shuffle_pos P.color) (P.Zcount R) A).trans ?_
  exact (mul_le_mul_of_nonneg_right (P.lift_variance R u)
    ((draws P.color).prob_nonneg A)).trans_eq (by unfold draws;ring)

theorem matching_domination (i : I) (A : Matrix P.Site P.Site ℝ → Prop) :
    ((Law.uniform (P.permutations_pos R i)).prob (fun s => A (P.liftMatrix R u i s)))^2 ≤
      P.liftCost * (draws P.color).prob (fun g => A (P.matrix (P.draw g))) := by
  have q := P.lift_test R u i (fun M => if A M then 1 else 0)
  rw [Law.prob,← q]
  exact P.lift_domination R u _

def liftExponent (B : Types I) := 2 * card (B.Dart × B.Dart) + card (I × I)

omit u in
theorem lift_polynomial :
    P.liftCost ≤ Real.exp (liftExponent B) *
      ((card P.Port:ℝ) + 1) ^ liftExponent B := by
  have x : (card P.Histograms:ℝ) = ((card P.Port:ℝ)+1)^(card (B.Dart × B.Dart)) := by
    unfold Histograms
    rw [card_fun,card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have r (k : ℕ) : ((card P.Port:ℝ) + 1)^k =
      Real.exp (k * Real.log ((card P.Port:ℝ)+1)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  rw [liftCost,x,r,r,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold pairError markError liftExponent loss err
  push_cast
  have v := err_nonneg (card P.Port)
  unfold err at v
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (card (I × I))) v,
    Nat.cast_nonneg (α:=ℝ) (card (B.Dart × B.Dart))]

omit u in
theorem lift_exponential :
    P.liftCost ≤ Real.exp (liftExponent B * err (P.N * B.maxDegree)) := by
  refine P.lift_polynomial.trans ?_
  rw [show ((card P.Port:ℝ) + 1)^liftExponent B =
      Real.exp (liftExponent B * Real.log ((card P.Port:ℝ)+1)) by
        rw [Real.exp_nat_mul,Real.exp_log (by positivity)],
    ← Real.exp_add,Real.exp_le_exp,←mul_one (↑(liftExponent B):ℝ)]
  have w := mul_le_mul_of_nonneg_left (err_mono P.port_bound)
    (Nat.cast_nonneg (α := ℝ) (liftExponent B))
  unfold err at *
  linarith

omit u in
theorem err_limit (Z : ℕ → B.Parts) (g : StrictMono fun n => (Z n).N) :
    Tendsto (fun n => liftExponent B * err ((Z n).N * B.maxDegree) / (Z n).N)
      atTop (𝓝 0) := by
  have j : Tendsto (fun n => (((Z n).N * B.maxDegree : ℕ):ℝ) / (Z n).N) atTop (𝓝 (B.maxDegree:ℝ)) := by
    refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
    dsimp only
    rw [Nat.cast_mul,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (Z n).size).ne']
  have a := log_over (growing Z g) j (fun n => (Z n).size)
  have t := (((tendsto_const_nhds (x := (1:ℝ))).div_atTop (growing Z g)).add a).const_mul
    (liftExponent B:ℝ)
  simpa only [err,← add_div,mul_div_assoc,add_zero,mul_zero] using t

def liftSequence (Z : ℕ → B.Parts) (h : ∀ n, (Z n).equalFibers) :
    Experiment Z := fun n => (Z n).liftLaw R (h n)

omit u in
theorem lift_allowed (Z : ℕ → B.Parts) (g : StrictMono fun n => (Z n).N)
    (h : ∀ n, (Z n).equalFibers) : Subexponential Z (liftSequence R Z h) := by
  intro r p
  filter_upwards [(err_limit Z g).eventually (gt_mem_nhds p)] with n t A
  exact ((Z n).lift_domination R (h n) A).trans (mul_le_mul_of_nonneg_right
    ((Z n).lift_exponential.trans (Real.exp_le_exp.mpr
      ((div_lt_iff₀ (Nat.cast_pos.mpr (Z n).size)).mp t).le)) ((draws _).prob_nonneg _))

end Parts
end Types
end GaussianWave
end

/-! Weak limits of individual lift labelings are typical in the
ordinary configuration model, along precisely the same sizes. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

attribute [local instance 2500] profileSpace
attribute [local instance] profileBorel

theorem lift_single_typical (R : B.Base) (Z : ℕ → B.Parts)
    (g : StrictMono fun n => (Z n).N) (h : ∀ n, (Z n).equalFibers)
    {ν : ℕ → LawOfLaws D E} {π : LawOfLaws D E}
    (m : Recorded D E Z (liftSequence R Z h) ν)
    (w : Tendsto ν atTop (𝓝 π)) :
    IsTightMeasureSet (Set.range (fun n => (ν n : Measure (Profiles D E)))) ∧
    ∀ X, Supported D E π X → TypicalSizes D E X Z (fun n => draws (Z n).color) :=
  single_typical D E Z _ m w g (lift_allowed R Z g h)

end Types.Parts
end GaussianWave
end

/-! Quantitative collision bound in a random lift, invariant under all
local port permutations. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Config.Numbering
namespace Types

namespace Parts
variable (P : B.Parts)
variable (R : B.Base) (u : P.equalFibers)

variable {P} {Q T : Pairing P.Port} (σ : Equiv.Perm P.Port)
    (a : ∀ p, (σ p).1 = p.1) (b : ∀ p, T.mate (σ p) = σ (Q.mate p))

include a b
theorem carry_return (n : ℕ) (w : Fin n → B.Address) (S : Finset P.Site)
    (v : P.Site) (o : Option P.Port) (q : P.numbering.Collision Q n w S v o) :
    ∃ w', P.numbering.Collision T n w' S v (o.map σ) := by
  induction n generalizing S v o with
  | zero => simp [Numbering.Collision] at q
  | succ n ih =>
    obtain ⟨i,h,d,t⟩ := q
    have r : (σ i).1 = v := (a i).trans (P.read_port h).1
    have e : P.numbering.get v (P.address (σ i)) = some (σ i) := by
      rw [← r];exact P.port_read _
    have z : some (σ i) ≠ o.map σ := by
      cases o
      · simp
      · simpa using d
    have l : P.numbering.owner (T.mate (σ i)) = P.numbering.owner (Q.mate i) := by
      rw [b];exact a _
    rcases t with t|t
    · refine ⟨fun _ => P.address (σ i),?_⟩
      exact ⟨σ i,e,z,.inl (l.symm ▸ t)⟩
    obtain ⟨f,j⟩ := ih _ _ _ _ t
    refine ⟨Fin.cons (P.address (σ i)) f,σ i,?_,z,.inr ?_⟩
    · simpa using e
    rw [l,b]
    simpa using j

theorem carry_bad (v : P.Site) (m : ℕ) (u : P.numbering.Bad Q v m) :
    P.numbering.Bad T v m := by
  obtain ⟨⟨n,w⟩,h⟩ := u
  obtain ⟨w',r⟩ := carry_return σ a b n.val w {v} v none h
  exact ⟨⟨n,w'⟩,r⟩

omit a b
variable (P)
theorem rotate_bad (g : Shuffle P.color) (s : P.Orders) (v : P.Site) (m : ℕ) :
    P.numbering.Bad (P.draw (P.shuffleBy s g)) v m ↔ P.numbering.Bad (P.draw g) v m := by
  refine ⟨carry_bad (P.rotate s).symm (fun _ => rfl) ?_ v m,
    carry_bad (P.rotate s) (fun _ => rfl) (P.draw_rotated g s) v m⟩
  intro i
  obtain ⟨j,rfl⟩ := (P.rotate s).surjective i
  rw [P.draw_rotated,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

def badRatio (m : ℕ) (Q : Pairing P.Port) :=
  ((Finset.univ.filter fun v => P.numbering.Bad Q v m).card : ℝ) / card P.Site

theorem badRatio_invariant (m : ℕ) (s : P.Orders) (g : Shuffle P.color) :
    P.badRatio m (P.draw (P.shuffleBy s g)) = P.badRatio m (P.draw g) := by
  have q := fun v => propext (P.rotate_bad g s v m)
  simp only [badRatio,q]

include u
theorem lift_collisions (m : ℕ) {δ : ℝ} (a : ∀ i, δ ≤ B.w i)
    (z : 0 < δ * P.N - (2*m+1)) :
    (P.liftLaw R u).mean (P.collisionRate m) ≤
      Numbering.constant B.Address m / (δ * P.N - (2*m+1)) := by
  have q (y : P.Port) : δ * P.N - (2*m+1) + 2*m + 1 ≤
      (Counting.count P.mark (P.mark y) : ℝ) := by
    rw [P.mark_count,P.ratio]
    linarith [mul_le_mul_of_nonneg_right (a (P.mark y).1) (Nat.cast_nonneg (α := ℝ) P.N)]
  let H := P.marks_balanced R u
  change (P.liftLaw R u).mean (fun g => P.badRatio m (P.draw g)) ≤ _
  rw [P.lift_invariant R u (P.badRatio m) (P.badRatio_invariant m),
    ← H.pairing.uniform_mean H.respects (P.marked_pos R u) (P.badRatio m)]
  exact P.numbering.expected_bad H.pairing P.mark (fun _ _ _ e => (P.read_port e).1) z q
    (P.sites.symm ▸ P.size)

omit u
def LocallyTree (Z : ℕ → B.Parts) (U : Experiment Z) :=
  ∀ d, Tendsto (fun n => (U n).mean ((Z n).collisionRate d)) atTop (𝓝 0)

theorem lifts_local (Z : ℕ → B.Parts) (g : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (h : ∀ n, (Z n).equalFibers) :
    LocallyTree Z (liftSequence R Z h) := by
  intro d
  obtain ⟨δ,p,t⟩ := B.weight_floor
  have q : Tendsto (fun n => δ * (Z n).N - (2*d+1)) atTop atTop := by
    refine tendsto_atTop.2 (fun y => ?_)
    filter_upwards [(g.const_mul_atTop p).eventually (eventually_ge_atTop (y + (2*d+1)))]
      with i a
    exact le_sub_iff_add_le.mpr a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := Numbering.constant B.Address d)).div_atTop q)
  · exact Eventually.of_forall fun n => Law.mean_nonneg _ ((Z n).collision_nn _)
  filter_upwards [q.eventually (eventually_gt_atTop (0:ℝ))] with n j
  exact (Z n).lift_collisions R (h n) d t j

end Parts
end Types
end GaussianWave
end

/-! Transfer a persistent individual law to the original model on
a growing subsequence. No limit distribution for the selections is needed. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling
variable (Z : ℕ → B.Parts) (U : Experiment Z)

structure Model : Prop where
  growth : StrictMono fun n => (Z n).N
  dominates : Subexponential Z U
  localTree : LocallyTree Z U

theorem lift_model (R : B.Base) (g : StrictMono fun n => (Z n).N)
    (h : ∀ n, (Z n).equalFibers) : Model Z (liftSequence R Z h) :=
  ⟨g,lift_allowed R Z g h,lifts_local R Z (growing Z g) h⟩

theorem simple_model (g : StrictMono fun n => (Z n).N) : Model Z (simpleLaw Z) := by
  refine ⟨g,simple_allowed Z g,fun k => ?_⟩
  obtain ⟨c,h,N,p⟩ := simplicity B
  have t := (mean_local Z (growing Z g) k).div_const c
  rw [zero_div] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun n => Law.mean_nonneg _ ((Z n).collision_nn k)) ?_
  filter_upwards [g.tendsto_atTop.eventually (eventually_ge_atTop N)] with n l
  have y := p _ l
  have u := h.trans_le y
  apply (le_div_iff₀' h).mpr
  unfold simpleLaw
  rw [Law.given,dif_pos u,←Law.mean_const_mul]
  simp only [Law.mean,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_le_sum
  intro i _
  rw [div_mul_eq_mul_div,div_le_iff₀ u]
  have j := (Z n).collision_nn k i
  have v := (draws (Z n).color).nonneg i
  split
  · rw [mul_one]
    exact (show _ = _ from mul_left_comm _ _ _).le.trans
      (by nlinarith [mul_le_mul_of_nonneg_left y (mul_nonneg v j)])
  rw [mul_zero,zero_mul]
  exact mul_nonneg (mul_nonneg v j) u.le

variable (m : Model Z U)
include m
theorem model_fresh (X : Process D)
    (p : Persistent U (fun n => (Z n).labels D E) (profile D E X)) :
    X.FreshTypical E := by
  let f (n : ℕ) (i : Shuffle (Z n).color) := (Z n).attainable D E (profile D E X) i
  let r := fun n i => f n i - meanTarget D E (profile D E X) Z n
  obtain ⟨Ω,σ,μ,a,F,t⟩ := draws_exist U
  have h : InProb U r 0 := inProb_of_ae t (ae_errors Z U m.growth m.dominates t f
    (fun n => (Z n).attainable_switch D E _))
  obtain ⟨φ,j,x,v,w,s,b⟩ := p.small h
  unfold labels at b
  choose l _ y using b
  have g := growing Z m.growth
  have d := ((full_limit D E (profile D E X)).mp (w.congr' (Eventually.of_forall y))).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (g.comp v))
  rw [zero_add] at d
  have z : Tendsto (fun n => f (φ n) (j n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d
      (fun _ => full_nonneg _ _ _ _) (fun n => attain_bound _ _ _ _ _ (l n))
  have l' : Tendsto (fun n => meanTarget D E (profile D E X) Z (φ n)) atTop (𝓝 0) := by
    simpa only [r,sub_sub_cancel,sub_zero] using z.sub s
  obtain ⟨W,k,ν,c,H,e⟩ := draws_exist (fun n => draws (Z n).color)
  have q := ae_errors Z _ m.growth (unconditioned Z) e f
    (fun n => (Z n).attainable_switch D E _)
  refine ⟨Z ∘ φ,W,k,ν,c,fun n => H (φ n),g.comp v,e.along φ,?_⟩
  filter_upwards [q] with ω i
  have ac : Tendsto (fun n => f (φ n) (H (φ n) ω)) atTop (𝓝 0) := by
    have o := (i.comp v).add l'
    simpa only [meanTarget,Function.comp_apply,f,sub_add_cancel,zero_add] using o
  refine ⟨fun n => (Z (φ n)).realizeAll D E (profile D E X) (H (φ n) ω),?_⟩
  exact tendsto_pi_nhds.mp ((full_limit D E (profile D E X) (U := fun n =>
    (Z (φ n)).readAll D E (H (φ n) ω)
      ((Z (φ n)).realizeAll D E (profile D E X) (H (φ n) ω)))).mpr ac)

theorem model_upgrade (X : Process D)
    (p : Persistent U (fun n => (Z n).labels D E) (profile D E X)) : X.BallLimit E :=
  X.orders_balls E (X.fresh_orders E (model_fresh D E Z U m X p))

end Types.Parts
end GaussianWave
end

/-! Spectral convergence for alternative graph laws with local convergence. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

namespace Model
variable (Q : Law (Shuffle P.color))
open Polynomial Warming

def deviation (f : ℝ → ℝ) :=
  Q.mean (fun g => |P.spectralAverage g f - D.spectralValue E f|)

theorem deviation_nonneg (f : ℝ → ℝ) : 0 ≤ deviation D E P Q f :=
  Law.mean_nonneg _ (fun _ => abs_nonneg _)

theorem deviation_sum (f h : ℝ → ℝ) (a : Continuous f) (b : Continuous h) :
    deviation D E P Q (fun x => f x + h x) ≤ deviation D E P Q f + deviation D E P Q h := by
  unfold deviation
  rw [← map_add]
  apply Law.mono
  intro g
  rw [P.spectral_add,D.spectral_add E _ _ a b,Pi.add_apply,add_sub_add_comm]
  exact abs_add_le _ _

theorem deviation_scale (c : ℝ) (f : ℝ → ℝ) (h : Continuous f) :
    deviation D E P Q (fun x => c * f x) = |c| * deviation D E P Q f := by
  unfold deviation
  rw [← smul_eq_mul,← map_smul]
  congr 1
  funext g
  rw [P.spectral_scale,D.spectral_scale E _ _ h,← mul_sub,abs_mul,Pi.smul_apply,smul_eq_mul]

theorem deviation_near {f h : ℝ → ℝ} (a : Continuous f) (b : Continuous h)
    {ε : ℝ} (u : 0 ≤ ε) (p : ∀ x ∈ D.interval, |f x - h x| ≤ ε) :
    deviation D E P Q h ≤ deviation D E P Q f + 2 * ε := by
  unfold deviation
  rw [← Q.avg_const (2*ε),← map_add]
  apply Law.mono
  intro g
  rw [Pi.add_apply]
  have e := P.spectral_near D p g
  have r := D.spectral_near E a b u p
  obtain ⟨x,y⟩ := abs_le.mp e
  obtain ⟨z,w⟩ := abs_le.mp r
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (P.spectralAverage g f - D.spectralValue E f),
    neg_le_abs (P.spectralAverage g f - D.spectralValue E f)]

variable (F : Finset ℝ)
theorem envelope_mean (m : ℕ) :
    Q.mean (fun g => P.spectralAverage g (envelope F m)) =
      ∑ l ∈ F, 2 * Q.mean
        (fun g => P.spectralAverage g (window l (height m))) := by
  have e (g : Shuffle P.color) : P.spectralAverage g (envelope F m) =
      ∑ l ∈ F, 2 * P.spectralAverage g (window l (height m)) := by
    unfold spectralAverage
    simp_rw [← smul_eq_mul (a := (2:ℝ)),← map_smul,← map_sum]
    congr 1
    funext i
    simp [envelope]
  simp_rw [e,← smul_eq_mul (a := (2:ℝ)),← map_smul,← map_sum]
  congr 1
  funext i
  simp

variable (Z : ℕ → B.Parts) (U : Experiment Z) (m : LocallyTree Z U)
include m

theorem moments_L1 (d : ℕ) :
    Tendsto (fun n => (U n).mean
      (fun g => |(Z n).empiricalMoment d g - D.traceMoment E d|)) atTop (𝓝 0) := by
  have a := (m d).const_mul (2 * (B.maxDegree : ℝ)^d)
  rw [mul_zero] at a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
  · exact fun _ => Law.mean_nonneg _ (fun _ => abs_nonneg _)
  · intro n
    dsimp only
    rw [← smul_eq_mul (2 * (B.maxDegree : ℝ)^d),← map_smul]
    exact Law.mono _ ((Z n).moment_error D E d)

theorem polynomial_L1 (p : ℝ[X]) :
    Tendsto (fun n => deviation D E (Z n) (U n) (fun x => p.eval x)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    simp only [eval_add]
    have e := a.add b
    rw [zero_add] at e
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
      (fun _ => deviation_nonneg _ _ _ _ _)
      (fun _ => deviation_sum _ _ _ _ _ _ p.continuous q.continuous)
  | monomial d c =>
    simp only [eval_monomial]
    have a := (moments_L1 D E Z U m d).const_mul |c|
    rw [mul_zero] at a
    apply a.congr'
    filter_upwards with n
    rw [deviation_scale _ _ _ _ _ _ (by fun_prop)]
    simp only [deviation,spectral_power,TypedTree.spectral_power]

theorem continuous_L1 (f : ℝ → ℝ) (h : Continuous f) :
    Tendsto (fun n => deviation D E (Z n) (U n) f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨p,u⟩ := exists_polynomial_near_of_continuousOn _ _ f
    (h.continuousOn (s := D.interval)) (ε/4) (by positivity)
  filter_upwards [(polynomial_L1 D E Z U m p).eventually
    (gt_mem_nhds (half_pos e))] with n a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (deviation_nonneg D E (Z n) (U n) f)]
  have g := deviation_near D E (Z n) (U n) p.continuous h
    (show 0 ≤ ε/4 by positivity) (fun x r => (u x r).le)
  linarith

theorem local_in_probability (f : ℝ → ℝ) (h : Continuous f) :
    InProb U (fun n g => (Z n).spectralAverage g f) (D.spectralValue E f) :=
  inProb_of_L1 (continuous_L1 D E Z U m f h)

omit m
variable (M : Model Z U)
include M

theorem spectral_L1 (f : ℝ → ℝ) (h : Continuous f) :
    Tendsto (fun n => deviation D E (Z n) (U n) f) atTop (𝓝 0) :=
  continuous_L1 D E Z U M.localTree f h

theorem spectral_in_probability (f : ℝ → ℝ) (h : Continuous f) :
    InProb U
      (fun n g => (Z n).spectralAverage g f) (D.spectralValue E f) :=
  inProb_of_L1 (spectral_L1 D E Z U M f h)

theorem spectral_expectation (f : ℝ → ℝ) (h : Continuous f) :
    Tendsto (fun n => (U n).mean (fun g => (Z n).spectralAverage g f))
      atTop (𝓝 (D.spectralValue E f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [(spectral_L1 D E Z U M f h).eventually (gt_mem_nhds e)] with n a
  rw [Real.dist_eq,← (U n).avg_const (D.spectralValue E f),← map_sub]
  exact lt_of_le_of_lt (Law.avg_abs _ _) a

include E in
theorem negligible (h : ∀ l ∈ F, D.IsRegular l) {δ : ℝ} (p : 0 < δ) :
    ∃ m, ∀ᶠ n in atTop, (U n).mean
      (fun g => (Z n).spectralAverage g (envelope F m)) < δ := by
  have u := tendsto_finset_sum F fun l hl => (boundary_vanish D E (h l hl)).const_mul 2
  simp only [mul_zero,Finset.sum_const_zero] at u
  obtain ⟨j,r⟩ := (u.eventually (gt_mem_nhds p)).exists
  refine ⟨j,?_⟩
  simp_rw [envelope_mean]
  exact (tendsto_finset_sum F fun l _ =>
    (spectral_expectation D E Z U M _ (continuous_window l (pos j))).const_mul 2).eventually
      (gt_mem_nhds r)

end Model
end Types.Parts
end GaussianWave
end

/-! Simultaneous density for alternative laws. The deterministic
defect split is the original one. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant
namespace Model
variable (Z : ℕ → B.Parts) (U : Experiment Z) (T : Model Z U)

theorem persistent_mode {l : ℝ} {X : Process D}
    (a : Persistent U (fun n => (Z n).mode D E) (l,profile D E X)) :
    X.SolutionL2 l ∧ X.rootSecond E ≤ 1 ∧
      Persistent U (fun n => (Z n).labels D E) (profile D E X) := by
  obtain ⟨n,g,z,t,b⟩ := a.choose
  unfold mode at b
  choose f m q r using b
  have e : Tendsto (fun j => (Z (n j)).empirical D E (g j) (f j)) atTop (𝓝 (profile D E X)) :=
    t.snd_nhds.congr' (.of_forall r)
  have w := mode_limit D E (Z := fun j => Z (n j)) (g := g) (f := f) e t.fst_nhds q m
  refine ⟨w.1,w.2,?_⟩
  intro W v u
  apply a (Prod.snd ⁻¹' W) (continuous_snd.continuousAt.preimage_mem_nhds v)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun _ => Law.prob_nonneg _ _) (fun j => Law.prob_mono _ ?_)
  rintro i ⟨y,k,f',b',_,r'⟩
  exact ⟨y.2,k,f',b',r'⟩

include T in
theorem no_bad_mode
    {Λ : Set ℝ} (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (u : ∀ l ∈ Λ, l ∉ E.finiteObstacles) {A : ℝ → Profiles D E → Prop}
    (a : Accepts D E Λ A) :
    Tendsto (fun n => (U n).prob ((Z n).failure D E Λ A)) atTop (𝓝 0) := by
  obtain ⟨K,h,t,p⟩ := compact_profiles D E (realizes D E)
  let R (n : ℕ) (g : Shuffle (Z n).color) (z : ℝ × Profiles D E) :=
    (Z n).mode D E g z ∧ z.1 ∈ Λ ∧ ¬ A z.1 z.2
  have w : ∀ z ∈ Λ ×ˢ K, ¬ Persistent U R z := by
    rintro ⟨l,L⟩ ⟨hl,hL⟩ b
    obtain ⟨X,rfl⟩ := p L hL
    have d : Persistent U (fun n => (Z n).mode D E) (l,profile D E X) := by
      intro W hW y
      exact b W hW (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
        (fun _ => Law.prob_nonneg _ _) (fun _ => Law.prob_mono _ fun _ ⟨z,e,v⟩ => ⟨z,e,v.1⟩))
    obtain ⟨v,e,y⟩ := persistent_mode D E Z U d
    have m := wave_identify D E (r l hl) (u l hl) (model_upgrade D E Z U T X y) v
    have q := a l hl _ (show Real.sqrt (X.rootSecond E) ∈ Set.Icc (0:ℝ) 1 from
      ⟨Real.sqrt_nonneg _,by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt e⟩)
    rw [← m] at q
    obtain ⟨n,g,z,hz,_,f,bad⟩ := b.closure _ q
    exact bad (hz f)
  have y := compact_avoid (k.prod h) w
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
    (fun _ => Law.prob_nonneg _ _) (fun n => Law.prob_mono _ ?_)
  rintro g ⟨z,m,hz,q⟩
  have a' := m
  obtain ⟨f,e,_,j⟩ := a'
  exact ⟨z,⟨hz,j.symm ▸ t (Z n) g f e⟩,m,hz,q⟩

variable (Λ : Set ℝ) (A : ℝ → Profiles D E → Prop)
    (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l) (a : Accepts D E Λ A)
include T k r

include a in
theorem density_expectation (b : ∀ n g, (Z n).Modes g) :
    Tendsto (fun n => (U n).mean
      (fun g => (Z n).defect D E Λ A g (b n g))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε h
  let F := (E.obstacles_finite.inter_of_right Λ).toFinset
  have e (l) : l ∈ F ↔ l ∈ Λ ∧ l ∈ E.finiteObstacles := Set.Finite.mem_toFinset _
  obtain ⟨m,u⟩ := negligible D E F Z U T (fun l hl => r l ((e l).mp hl).1) (half_pos h)
  have v := no_bad_mode D E Z U T (away_compact Λ k F m) (fun l hl => r l hl.1)
    (fun l hl w => (not_lt.mpr (hl.2 l ((e l).mpr ⟨hl.1,w⟩))) (by simp [pos m]))
    (A := A) (fun l hl x hx => (a l hl.1 x hx).mono (fun _ p g => p g.1))
  filter_upwards [u,v.eventually (gt_mem_nhds (half_pos h))] with n u' v'
  have d := (U n).mono (fun g => (Z n).defect_le D E Λ A g (b n g) F m)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ (U n).mean
    (fun g => (Z n).defect D E Λ A g (b n g)) from (U n).mean_nonneg
      (fun _ => Law.prob_nonneg _ _))]
  apply d.trans_lt
  have y := add_lt_add u' v'
  rw [add_halves] at y
  unfold Law.prob at y
  rw [← map_add] at y
  exact y

include a in
theorem simultaneous_density {δ : ℝ} (p : 0 < δ) :
    Tendsto (fun n => (U n).prob (fun g =>
      ∃ b : (Z n).Modes g, δ < (Z n).defect D E Λ A g b)) atTop (𝓝 0) := by
  have q (n : ℕ) (g : Shuffle (Z n).color) : ∃ b : (Z n).Modes g,
      (∃ w, δ < (Z n).defect D E Λ A g w) → δ ≤ (Z n).defect D E Λ A g b := by
    by_cases t : ∃ w, δ < (Z n).defect D E Λ A g w
    · obtain ⟨w,u⟩ := t
      exact ⟨w,fun _ => u.le⟩
    exact ⟨RealBasis.canonical ((Z n).hermitian _),fun e => (t e).elim⟩
  choose b u using q
  have v := (density_expectation D E Z U T Λ A k r a b).div_const δ
  rw [zero_div] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
    (fun _ => Law.prob_nonneg _ _) (fun n => ?_)
  rw [le_div_iff₀ p,mul_comm]
  exact (U n).markov (fun _ => Law.prob_nonneg _ _) _ (u n)

theorem almost_all_eigenvectors (j : ℕ) {ε δ : ℝ} (a : 0 < ε) (p : 0 < δ) :
    Tendsto (fun n => (U n).prob (fun g => ∃ b : (Z n).Modes g,
      δ < ((Finset.univ.filter (fun i => b.energy i ∈ Λ ∧
        ε < Xi D E j (b.energy i) ((Z n).modeLaw D E g b i))).card : ℝ) / (Z n).N))
      atTop (𝓝 0) := by
  have v := simultaneous_density D E Z U T Λ _ k r (accept_Xi D E Λ (wave_continuous D E Λ r (D.covariance_continuous E Λ r)) j a) p
  simp_rw [defect_count,GaussianAt,not_le] at v
  exact v

theorem one_scale_eigenvectors (i : ℕ) {ε δ : ℝ} (a : 0 < ε) (p : 0 < δ) :
    Tendsto (fun n => (U n).prob (fun g => ∃ b : (Z n).Modes g,
      δ < (Z n).defect D E Λ (scaledAt D E (Z n).N i ε) g b)) atTop (𝓝 0) := by
  obtain ⟨j,u,v⟩ := ((eventually_ge_atTop i).and (fine.eventually (gt_mem_nhds a))).exists
  have e := simultaneous_density D E Z U T Λ _ k r (accepts_feasible D E Λ (wave_continuous D E Λ r (D.covariance_continuous E Λ r)) j) p
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (.of_forall fun _ => Law.prob_nonneg _ _)
  filter_upwards [(growing Z T.growth).eventually (eventually_ge_atTop (j:ℝ))] with n h
  apply Law.prob_mono
  rintro g ⟨b,hb⟩
  refine ⟨b,hb.trans_le ?_⟩
  apply Law.prob_mono
  rintro x ⟨q,d⟩
  exact ⟨q,fun y => d (((choose_scale D E (Z n).N _ _).choose_spec.2 j
    (Nat.cast_le.mp h) y i u).le.trans v.le)⟩

end Model
end Types.Parts
end GaussianWave
end

/-! Reindexing the fresh order table proves exact invariance of
empirical marginals under arbitrary changes of port numbers. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

variable {P} (g : Shuffle P.color)

variable {D : TypedTree B V} {x y r : V} {h : Shuffle P.color} {s : P.Orders}
    (p : P.draw (P.shuffleBy s g) = P.draw h)

theorem Chart.turn_follow (X : P.Chart D x) (s t : P.Orders) :
    (X.turn (P.inverseOrder (P.followOrders s t))).turn s =
      X.turn (P.inverseOrder t) := by
  cases X with
  | mk v h p hp =>
    unfold Chart.turn
    congr 1
    apply Equiv.ext
    intro j
    change (⟨(p j).1,s v (p j).1 ((s v (p j).1).symm ((t v (p j).1).symm (p j).2))⟩ :
      P.Out v) = ⟨(p j).1,(t v (p j).1).symm (p j).2⟩
    rw [Equiv.apply_symm_apply]

include p
theorem next_renumber (X : P.Chart D x) (a : D.graph.Adj x y) (t : P.Orders) :
    (nextMarked g X a (P.followOrders s t)).turn s = nextMarked h (X.turn s) a t := by
  have m : P.rotate (P.followOrders s t) (incoming g X a) =
      P.rotate t (incoming h (X.turn s) a) := by
    rw [incoming,incoming,Chart.turn_port,←p,P.draw_rotated]
    rfl
  have w : (next_chart g X a (P.followOrders s t)).choose =
      (next_chart h (X.turn s) a t).choose := pick _ _ m
  rw [nextMarked,Chart.turn_follow,w]
  rfl
  where
  pick (i j : P.Port) (e : i = j)
    {u : ∃ Y : P.Chart D y, Y.port a.symm = i ∧ Y.Aligned (some ⟨x,a.symm⟩)}
    {v : ∃ Y : P.Chart D y, Y.port a.symm = j ∧ Y.Aligned (some ⟨x,a.symm⟩)} :
      u.choose = v.choose := by subst j; rfl

theorem follow_renumber (A : P.Chart D r) (z t : V → P.Orders) (k : ℕ)
    (e : ∀ y ∈ D.ball r k, z y = P.followOrders s (t y)) :
    ∀ m y, D.depth y r = m → m ≤ k →
      (followMarks g A z y).turn s = followMarks h A t y := by
  intro m
  induction m with
  | zero =>
    intro y v _
    obtain rfl := D.depth_zero.mp v
    rw [startMarks,startMarks,e y (by show D.depth y y ≤ k; simp),Chart.turn_follow]
  | succ n ih =>
    intro y b j
    obtain ⟨i,w⟩ := D.depth_first (x := y) (z := r) (by intro q; simp [q] at b)
    have a := (D.nbr_adj y i).symm
    rw [descendMarks g A z a w,descendMarks h A t a w,
      e y (by show D.depth r y ≤ k; rw [D.depth_comm,b];exact j),next_renumber g p,
      ih _ (by omega) (by omega)]

variable (D : TypedTree B V) (E : Expanding B) (k : ℕ) (i : I)
theorem trace_renumber (v : Fin (P.n i)) (t : P.FreshTable D E k i) :
    P.markedTrace D E k i g v (fun y => P.followOrders s (t y)) =
      P.markedTrace D E k i h v t := by
  funext y
  apply congrArg Chart.atSite (follow_renumber g p (P.chart D ⟨i,v⟩ (D.root_type E i))
    (P.expandTable D E k i fun y => P.followOrders s (t y))
    (P.expandTable D E k i t) k ?_ _ y.val rfl ?_)
  · intro x b
    simp [expandTable,show x ∈ region D E k i from b]
  rw [D.depth_comm]; exact y.property

omit p
theorem read_eq {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (f : P.Site → Y)
    (u : P.matrix (P.draw g) = P.matrix (P.draw h)) :
    P.readAll D E g f = P.readAll D E h f := by
  obtain ⟨s,v⟩ := P.transitive_orders g h u
  funext k i
  apply Sampling.image_perm (P.fresh_total D E k i) _ _ (Equiv.prodCongr (Equiv.refl _)
    (Equiv.piCongrRight fun _ => P.followOrders s))
  rintro ⟨r,t⟩
  exact congrArg (fun z => f ∘ z ∘ (equivFin (region D E k i)).symm) (trace_renumber g v D E k i r t)

theorem empirical_eq (f : P.Site → ℝ) (u : P.matrix (P.draw g) = P.matrix (P.draw h)) :
    P.empirical D E g f = P.empirical D E h f := read_eq g D E f u

variable (P)
def representative (M : Matrix P.Site P.Site ℝ) : Shuffle P.color :=
  if h : ∃ g, P.matrix (P.draw g) = M then h.choose else ⟨Equiv.refl _,fun _ => rfl⟩

theorem representative_draw (g : Shuffle P.color) :
    P.matrix (P.draw (P.representative (P.matrix (P.draw g)))) = P.matrix (P.draw g) := by
  have a : ∃ h, P.matrix (P.draw h) = P.matrix (P.draw g) := ⟨g,rfl⟩
  rw [representative,dif_pos a]
  exact a.choose_spec

def empiricalMatrix (M : Matrix P.Site P.Site ℝ) (f : P.Site → ℝ) :=
  P.empirical D E (P.representative M) f

theorem empiricalMatrix_eq (g : Shuffle P.color) (f : P.Site → ℝ) :
    P.empiricalMatrix D E (P.matrix (P.draw g)) f = P.empirical D E g f :=
  empirical_eq _ D E _ (P.representative_draw g)

end Types.Parts
end GaussianWave
end

/-! Statements on matrices: uniform simple graphs and independent
uniform bijections for every base edge. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling
variable (Z : ℕ → B.Parts) (U : Experiment Z)

abbrev MatrixEvent (P : B.Parts) := Matrix P.Site P.Site ℝ → Prop
def graphProb (Q : Law (Shuffle P.color)) (F : P.MatrixEvent) :=
  Q.prob fun g => F (P.matrix (P.draw g))

def uniformSimple (F : P.MatrixEvent) := P.simpleMean (fun M => if F M then 1 else 0)
def uniformLift (R : B.Base) (u : P.equalFibers) (i : I) (F : P.MatrixEvent) :=
  (Law.uniform (P.permutations_pos R i)).prob fun t => F (P.liftMatrix R u i t)

theorem lift_matrix_prob (R : B.Base) (u : P.equalFibers) (i : I) (F : P.MatrixEvent) :
    P.graphProb (P.liftLaw R u) F = P.uniformLift R u i F :=
  P.lift_test R u i (fun M => if F M then 1 else 0)

theorem simple_matrix_prob (F : P.MatrixEvent) (p : 0 < (draws P.color).prob SimpleDraw) :
    P.graphProb ((draws P.color).given SimpleDraw) F = P.uniformSimple F := by
  rw [graphProb,Law.given_prob _ p]
  have q := P.simple_uniform (fun M => if F M then 1 else 0)
  rw [div_eq_iff p.ne',mul_comm]
  refine Eq.trans ?_ q
  apply congrArg (draws P.color).mean
  funext g
  dsimp only
  split_ifs <;> tauto

variable (g : StrictMono fun n => (Z n).N)
include g
theorem simple_graph_transfer (A : ∀ n, (Z n).MatrixEvent)
    (a : Tendsto (fun n => (Z n).graphProb (simpleLaw Z n) (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => (Z n).uniformSimple (A n)) atTop (𝓝 0) := by
  obtain ⟨c,h,N,b⟩ := simplicity B
  exact a.congr' ((g.tendsto_atTop.eventually (eventually_ge_atTop N)).mono
    fun n t => (Z n).simple_matrix_prob (A n) (h.trans_le (b _ t)))

omit g
variable (Λ : Set ℝ) (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (j : ℕ) {ε δ : ℝ} (a : 0 < ε) (p : 0 < δ)

def basisFailure (ε δ : ℝ) (M : Matrix P.Site P.Site ℝ) :=
  ∃ b : RealBasis M, δ < ((Finset.univ.filter (fun i => b.energy i ∈ Λ ∧
    ε < Xi D E j (b.energy i) (P.empiricalMatrix D E M (Real.sqrt P.N • b.vec i)))).card : ℝ) / P.N

include k r a p
theorem basis_transfer (m : Model Z U) :
    Tendsto (fun n => (Z n).graphProb (U n) ((Z n).basisFailure D E Λ j ε δ)) atTop (𝓝 0) := by
  simp only [graphProb,basisFailure,empiricalMatrix_eq]
  exact Model.almost_all_eigenvectors D E Z U m Λ k r j a p

include g
theorem simple_eigenbases :
    Tendsto (fun n => (Z n).uniformSimple ((Z n).basisFailure D E Λ j ε δ)) atTop (𝓝 0) :=
  simple_graph_transfer Z g _ (basis_transfer D E Z _ Λ k r j a p (simple_model Z g))

theorem lift_eigenbases (R : B.Base) (h : ∀ n, (Z n).equalFibers) (i : I) :
    Tendsto (fun n => (Z n).uniformLift R (h n) i ((Z n).basisFailure D E Λ j ε δ))
      atTop (𝓝 0) := by
  have t := basis_transfer D E Z _ Λ k r j a p (lift_model Z R g h)
  simpa only [liftSequence,fun n => (Z n).lift_matrix_prob R (h n) i] using t

end Types.Parts
end GaussianWave
end

/-! Simultaneous window ranks, fractions, the index distribution
and relative density for simple graphs and lifts. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant
namespace Model
variable (Z : ℕ → B.Parts) (U : Experiment Z) (T : Model Z U)

include T E in
theorem positive_rank {l h : ℝ} (r : D.IsRegular l) (a : 0 < h) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => (U n).prob (fun g =>
      ∃ b : (Z n).Modes g, (Z n).rankShare g b l h < c)) atTop (𝓝 0) := by
  obtain ⟨η,p,w⟩ := spectral_lower D E r a
  obtain ⟨d,t,u⟩ := exists_between w
  refine ⟨d-η^2/h^2,sub_pos.mpr t,?_⟩
  have e := spectral_in_probability D E Z U T _ (continuous_window l p) _ (lt_mem_nhds u)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
    (fun _ => Law.prob_nonneg _ _)
  intro n
  apply Law.prob_mono
  rintro g ⟨b,q⟩
  exact not_lt.mpr (((Z n).rank_lower g b l a p).trans (lt_sub_iff_add_lt.mp q).le)

variable (Λ : Set ℝ) (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)

include T E k r in
theorem uniform_rank {h : ℝ} (p : 0 < h) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => (U n).prob
      ((Z n).rankFailure Λ h c)) atTop (𝓝 0) := by
  obtain ⟨S,a,f,u⟩ := k.finite_cover_balls (half_pos p)
  letI := f.fintype
  choose v y t using fun s : S => positive_rank D E Z U T (r s (a s.property)) (half_pos p)
  have e : ∃ c : ℝ, 0 < c ∧ ∀ s, c ≤ v s := by
    have m : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ s, c < v s :=
      eventually_all.mpr fun s => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (y s))
    obtain ⟨c,b,w⟩ := (m.and self_mem_nhdsWithin).exists
    exact ⟨c,w,fun s => (b s).le⟩
  obtain ⟨c,q,m⟩ := e
  refine ⟨c,q,?_⟩
  have z := tendsto_finset_sum Finset.univ (fun s _ => t s)
  rw [Finset.sum_const_zero] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
    (fun _ => Law.prob_nonneg _ _)
  intro n
  apply Law.union_bound
  rintro g ⟨b,l,hl,y⟩
  obtain ⟨s,hs,hs'⟩ := Set.mem_iUnion₂.mp (u hl)
  refine ⟨⟨s,hs⟩,b,lt_of_le_of_lt ?_ (y.trans_le (m ⟨s,hs⟩))⟩
  apply Law.prob_mono
  intro i a
  change dist (b.energy i) s ≤ h/2 at a
  have d : dist s l < h/2 := by rw [dist_comm]; exact hs'
  exact (dist_triangle _ s l).trans (by linarith)

variable (d : Comparison D E)
include T k r in
theorem uniform_windows {ε : ℝ} (a : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∃ c : ℝ, 0 < c ∧
      ∀ β : ℝ, 0 < β → Tendsto (fun n => (U n).prob
        ((Z n).windowFailure D E d Λ h ε β c)) atTop (𝓝 0) := by
  obtain ⟨H,m,u,h₀,q,t⟩ := around_compact D E d Λ k r a
  refine ⟨h₀,q,?_⟩
  intro h p v
  obtain ⟨c,b,w⟩ := uniform_rank D E Z U T Λ k r p
  refine ⟨c,b,?_⟩
  intro β z
  have y := simultaneous_density D E Z U T H _ m u (accepts_cost D E d H u (half_pos a)) (mul_pos z b)
  have j := w.add y
  rw [add_zero] at j
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds j
    (fun _ => Law.prob_nonneg _ _)
  intro n
  apply prob_split
  rintro g ⟨B,l,hl,f⟩
  by_cases e : (Z n).rankShare g B l h < c
  · exact .inl ⟨B,l,hl,e⟩
  have s := le_of_not_gt e
  have he := (lt_div_iff₀ (b.trans_le s)).mp (f.resolve_left e)
  refine .inr ⟨B,lt_of_lt_of_le ((mul_le_mul_of_nonneg_left s z.le).trans_lt he) ?_⟩
  apply Law.prob_mono
  rintro i ⟨d',f'⟩
  have a' := t l hl (B.energy i) (le_trans d' v)
  exact ⟨a'.1,fun e' => f' (a'.2 _ e')⟩

include T in
theorem uniform_index {l ε : ℝ} (r : D.IsRegular l) (j : ℕ) (a : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ b : ∀ n g, (Z n).Modes g, Tendsto (fun n => (U n).mean
        (fun g => (Z n).indexRisk D E g (b n g) l h j ε)) atTop (𝓝 0) := by
  let d := fixedBall D E j
  obtain ⟨h₀,p,v⟩ := uniform_windows D E Z U T {l} isCompact_singleton (by simpa using r) d a
  refine ⟨h₀,p,?_⟩
  intro h e s b
  obtain ⟨c,t,m⟩ := v h e s
  apply Metric.tendsto_nhds.mpr
  intro δ q
  filter_upwards [(m _ (half_pos q)).eventually (gt_mem_nhds (half_pos q))] with n hn
  rw [Real.dist_eq]
  apply lt_of_le_of_lt ((U n).avg_error (b := 1) (half_pos q).le
    ((Z n).windowFailure D E d {l} h ε (δ/2) c) ?_ ?_)
  · linarith
  · intro g hg
    have z := ((Z n).risk_bounds D E g (b n g) l h j ε).1
    rw [sub_zero,abs_of_nonneg z,indexRisk]
    split
    next u => exact (hg ⟨b n g,l,rfl,.inl (u.trans_lt t)⟩).elim
    exact le_of_not_gt fun y => hg ⟨b n g,l,rfl,.inr y⟩
  intro g
  have w := (Z n).risk_bounds D E g (b n g) l h j ε
  rw [sub_zero,abs_of_nonneg w.1]
  exact w.2

def positiveShare :=
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    (U n).prob ((Z n).smallRank Λ c) < α

include T E r in
theorem positiveShare_interior (m : (interior Λ).Nonempty) : positiveShare Z U Λ := by
  obtain ⟨l,hl⟩ := m
  obtain ⟨h,p,t⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hl)
  obtain ⟨c,a,u⟩ := positive_rank D E Z U T (r l (interior_subset hl)) p
  intro α b
  refine ⟨c,a,?_⟩
  filter_upwards [u.eventually (gt_mem_nhds b)] with n v
  apply lt_of_le_of_lt _ v
  apply Law.prob_mono
  rintro g ⟨B,e⟩
  exact ⟨B,lt_of_le_of_lt (Law.prob_mono _ fun _ y => t y) e⟩

include T k r in
theorem density_relative (m : positiveShare Z U Λ) {ε δ : ℝ} (a : 0 < ε) (p : 0 < δ) :
    Tendsto (fun n => (U n).prob
      ((Z n).relativeFailure D E Λ ε δ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro α b
  obtain ⟨c,h,u⟩ := m _ (half_pos b)
  have s := simultaneous_density D E Z U T Λ _ k r (accepts_cost D E (allBalls D E) Λ r a) (mul_pos p h)
  rw [compared] at s
  filter_upwards [u,s.eventually (gt_mem_nhds (half_pos b))] with n v w
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Law.prob_nonneg _ _)]
  apply lt_of_le_of_lt _ ((add_lt_add v w).trans_eq (add_halves α))
  apply prob_split
  rintro g ⟨B,f⟩
  by_cases t : (Z n).share Λ g B < c
  · exact .inl ⟨B,t⟩
  have z := le_of_not_gt t
  have y := h.trans_le z
  refine .inr ⟨B,?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left z p.le)
    ((lt_div_iff₀ y).mp (f.resolve_left y.ne'))

include T k r
theorem uniform_window {ε : ℝ} (a : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∃ c : ℝ, 0 < c ∧
      ∀ β : ℝ, 0 < β → Tendsto (fun n => (U n).prob
        ((Z n).windowFailure D E (allBalls D E) Λ h ε β c)) atTop (𝓝 0) :=
  uniform_windows D E Z U T Λ k r (allBalls D E) a

theorem shrinking_windows :
    ∃ h τ : ℕ → ℝ, Antitone h ∧ Antitone τ ∧ Tendsto h atTop (𝓝 0) ∧
      Tendsto τ atTop (𝓝 0) ∧ (∀ n, 0 < h n ∧ 0 < τ n) ∧
      Tendsto (fun n => (U n).prob
        ((Z n).lowOrBad D E Λ (h n) (τ n))) atTop (𝓝 0) := by
  choose d p u using fun j => uniform_window D E Z U T Λ k r (pos j)
  obtain ⟨w,b,t,z⟩ := width_selection d p
  choose c a e using fun j => u j (w j) (z j).1 (z j).2
  let A := fun j n => (U n).prob ((Z n).lowOrBad D E Λ (w j) (height j)) ≤ height j
  have y (j) : ∀ᶠ n in atTop, A j n := by
    filter_upwards [(e j _ (pos j)).eventually (gt_mem_nhds (pos j)),
      (growing Z T.growth).eventually (eventually_ge_atTop (1 / height j / c j))] with n l s
    refine le_trans (Law.prob_mono _ ?_) l.le
    rintro g ⟨B,x,hx,f⟩
    refine ⟨B,x,hx,f.imp_left ?_⟩
    intro v
    rw [rank_count,div_lt_iff₀ (Nat.cast_pos.mpr (Z n).size)]
    exact v.trans_le ((div_le_iff₀ (a j)).mp s |>.trans_eq (mul_comm _ _))
  obtain ⟨m,g,f,h⟩ := select_late A y
  have z' : Antitone height := by
    intro i j e
    exact inv_anti₀ (Quant.step_pos _) (by unfold Quant.step; gcongr)
  have v : Tendsto (height ∘ m) atTop (𝓝 0) := Quant.fine.comp f
  exact ⟨w ∘ m,height ∘ m,b.comp_monotone g,z'.comp_monotone g,t.comp f,v,
    fun n => ⟨(z _).1,pos _⟩,squeeze_zero' (.of_forall fun _ => Law.prob_nonneg _ _) h v⟩

theorem uniform_mixture {ε : ℝ} (a : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      Tendsto (fun n => (U n).prob
        ((Z n).poorMixture D E Λ h ε)) atTop (𝓝 0) := by
  obtain ⟨u,q,t⟩ := uniform_window D E Z U T Λ k r (half_pos a)
  refine ⟨u,q,?_⟩
  intro v y z
  obtain ⟨c,_,w⟩ := t v y z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (w (ε/4) (by positivity)) (fun _ => Law.prob_nonneg _ _)
  intro n
  apply Law.prob_mono
  rintro g ⟨b,l,hl,p,e⟩
  exact ⟨b,l,hl,.inr (by linarith [(Z n).window_error D E g b l v p (half_pos a)])⟩

end Model
end Types.Parts
end GaussianWave
end

/-! Mass counts uniform in the graph model. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant
namespace Model
variable (Z : ℕ → B.Parts) (U : Experiment Z) (T : Model Z U)

variable (Λ : Set ℝ) (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
include T k r in
theorem density_one {ε δ : ℝ} (a : 0 < ε) (p : 0 < δ) :
    Tendsto (fun n => (U n).prob (fun g => ∃ b : (Z n).Modes g,
      δ < ((Finset.univ.filter (fun i => b.energy i ∈ Λ ∧
        ε < localDistance D E ((Z n).modeLaw D E g b i)
          (waveProfile D E (b.energy i) (optimalScale D E (b.energy i)
            ((Z n).modeLaw D E g b i))))).card : ℝ) / (Z n).N))
      atTop (𝓝 0) := by
  have t := simultaneous_density D E Z U T Λ _ k r (accepts_cost D E (allBalls D E) Λ r a) p
  simp_rw [defect_count,compared,chosen,not_le] at t
  exact t

theorem mass_selection {δ : ℝ} (d : 0 < δ) :
    ∃ Λ : Set ℝ, IsCompact Λ ∧ (∀ l ∈ Λ, D.IsRegular l) ∧
      ∀ (Z : ℕ → B.Parts) (U : Experiment Z), Model Z U →
      ∀ A : ℝ → Profiles D E → Prop, Accepts D E Λ A →
      Tendsto (fun n => (U n).prob (fun g => ∃ u : (Z n).Modes g,
        ((Z n).successCount D E g u Λ A : ℝ) <
          (1 - D.traceMass E D.nonregular - δ) * (Z n).N)) atTop (𝓝 0) := by
  let a := 1 - D.traceMass E D.nonregular
  obtain ⟨m,s⟩ := ((D.regular_approximation E).eventually
    (lt_mem_nhds (show a - δ/2 < a from sub_lt_self _ (half_pos d)))).exists
  refine ⟨D.interiorBand m,D.band_compact m,D.band_regular E m,?_⟩
  intro Z U T A h
  have f := spectral_in_probability D E Z U T _ (D.test_continuous m) _
    (lt_mem_nhds (show a - δ/2 < D.spectralValue E (D.interiorTest m) from s))
  have t := simultaneous_density D E Z U T _ A (D.band_compact m) (D.band_regular E m) h (half_pos d)
  have w := f.add t
  rw [add_zero] at w
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w
    (fun _ => Law.prob_nonneg _ _)
  intro n
  apply Law.prob_two
  rintro g ⟨u,v⟩
  by_cases q : a - δ/2 < (Z n).spectralAverage g (D.interiorTest m)
  · right
    refine ⟨u,?_⟩
    have y := q.trans_le ((Z n).interior_share D g u m)
    rw [(Z n).share_split D E g u _ A] at y
    have j := (div_lt_iff₀ (Nat.cast_pos.mpr (Z n).size : (0:ℝ) < (Z n).N)).mpr v
    unfold a at y
    linarith
  exact Or.inl q

theorem mass_corollary {δ : ℝ} (d : 0 < δ) :
    ∃ Λ : Set ℝ, IsCompact Λ ∧ (∀ l ∈ Λ, D.IsRegular l) ∧
      ∀ (Z : ℕ → B.Parts) (U : Experiment Z), Model Z U →
      ∀ (j : ℕ) (ε : ℝ), 0 < ε →
      Tendsto (fun n => (U n).prob (fun g => ∃ u : (Z n).Modes g,
        ((Finset.univ.filter (fun i => u.energy i ∈ Λ ∧
          Xi D E j (u.energy i) ((Z n).modeLaw D E g u i) ≤ ε)).card : ℝ) <
          (1 - D.traceMass E D.nonregular - δ) * (Z n).N)) atTop (𝓝 0) := by
  obtain ⟨Λ,c,r,q⟩ := mass_selection D E d
  refine ⟨Λ,c,r,fun Z U T j ε e => ?_⟩
  have u := q Z U T _ (accept_Xi D E Λ (wave_continuous D E Λ r
    (D.covariance_continuous E Λ r)) j e)
  simpa only [successCount,GaussianAt] using u

theorem mass_all_radii {δ : ℝ} (d : 0 < δ) :
    ∃ Λ : Set ℝ, IsCompact Λ ∧ (∀ l ∈ Λ, D.IsRegular l) ∧
      ∀ (Z : ℕ → B.Parts) (U : Experiment Z), Model Z U →
      ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (U n).prob (fun g => ∃ u : (Z n).Modes g,
        ((Z n).successCount D E g u Λ (chosen D E ε) : ℝ) <
          (1 - D.traceMass E D.nonregular - δ) * (Z n).N)) atTop (𝓝 0) := by
  obtain ⟨Λ,c,r,q⟩ := mass_selection D E d
  refine ⟨Λ,c,r,fun Z U T ε e => ?_⟩
  rw [← compared]
  exact q Z U T _ (accepts_cost D E (allBalls D E) Λ r e)

theorem mass_no_eigenvalues
    (h : ∀ z : ℂ, ¬Module.End.HasEigenvalue D.A.toLinearMap z) {δ : ℝ} (d : 0 < δ) :
    ∃ Λ : Set ℝ, IsCompact Λ ∧ (∀ l ∈ Λ, D.IsRegular l) ∧
      ∀ (Z : ℕ → B.Parts) (U : Experiment Z), Model Z U →
      ∀ (j : ℕ) (ε : ℝ), 0 < ε →
      Tendsto (fun n => (U n).prob (fun g => ∃ u : (Z n).Modes g,
        ((Finset.univ.filter (fun i => u.energy i ∈ Λ ∧
          Xi D E j (u.energy i) ((Z n).modeLaw D E g u i) ≤ ε)).card : ℝ) <
          (1 - δ) * (Z n).N)) atTop (𝓝 0) := by
  simpa only [D.no_exceptional_mass E (fun l _ => h l),sub_zero] using mass_corollary D E d

end Model
end Types.Parts
end GaussianWave
end

/-! Compactness and residual transfer with arbitrary graph laws. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant
namespace Model
variable (Z : ℕ → B.Parts) (U : Experiment Z) (T : Model Z U)

variable (τ : ℕ → ℝ)
theorem persistent_almost {l : ℝ} {X : Process D} (d : Tendsto τ atTop (𝓝 0))
    (a : Persistent U (fun n => (Z n).almostMode D E (τ n)) (l,profile D E X)) :
    X.SolutionL2 l ∧ X.rootSecond E ≤ 1 ∧
      Persistent U (fun n => (Z n).labels D E) (profile D E X) := by
  let R (n : ℕ) (g : Shuffle (Z n).color) (z : ℝ × ℝ × Profiles D E) :=
    z.1 = τ n ∧ (Z n).almostMode D E (τ n) g z.2
  have h : Persistent U R (0,l,profile D E X) := by
    intro S s q
    obtain ⟨U,u,W,w,e⟩ := mem_nhds_prod_iff.mp s
    apply a W w
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
      (.of_forall fun _ => Law.prob_nonneg _ _) ?_
    filter_upwards [d.eventually u] with n hn
    apply Law.prob_mono
    rintro g ⟨z,b,c⟩
    exact ⟨(τ n,z),e ⟨hn,b⟩,rfl,c⟩
  obtain ⟨n,g,z,t,b⟩ := h.choose
  choose f m q r using fun j => (b j).2
  have e : Tendsto (fun j => (Z (n j)).empirical D E (g j) (f j)) atTop (𝓝 (profile D E X)) :=
    t.snd_nhds.snd_nhds.congr' (.of_forall r)
  have w := approximate_mode_limit D E (Z := fun j => Z (n j)) (g := g) (f := f)
    e t.snd_nhds.fst_nhds (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      t.fst_nhds (fun _ => meanError_nonneg _ _ _ _) (fun j => (q j).trans_eq (b j).1.symm)) m
  refine ⟨w.1,w.2,?_⟩
  intro W v u
  apply a (Prod.snd ⁻¹' W) (continuous_snd.continuousAt.preimage_mem_nhds v)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun _ => Law.prob_nonneg _ _) (fun j => Law.prob_mono _ ?_)
  rintro i ⟨y,k,f',b',_,r'⟩
  exact ⟨y.2,k,f',b',r'⟩

include T in
theorem no_bad_almost
    (rate : Tendsto τ atTop (𝓝 0)) {Λ : Set ℝ} (k : IsCompact Λ)
    (u : ∀ l ∈ Λ, Identified D E l) {A : ℝ → Profiles D E → Prop}
    (a : Accepts D E Λ A) :
    Tendsto (fun n => (U n).prob
      ((Z n).almostFailure D E Λ A (τ n))) atTop (𝓝 0) := by
  obtain ⟨K,h,t,p⟩ := compact_profiles D E (realizes D E)
  let R (n : ℕ) (g : Shuffle (Z n).color) (z : ℝ × Profiles D E) :=
    (Z n).almostMode D E (τ n) g z ∧ z.1 ∈ Λ ∧ ¬ A z.1 z.2
  have w : ∀ z ∈ Λ ×ˢ K, ¬ Persistent U R z := by
    rintro ⟨l,L⟩ ⟨hl,hL⟩ b
    obtain ⟨X,rfl⟩ := p L hL
    have d : Persistent U (fun n => (Z n).almostMode D E (τ n)) (l,profile D E X) := by
      intro W hW y
      exact b W hW (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
        (fun _ => Law.prob_nonneg _ _) (fun _ => Law.prob_mono _ fun _ ⟨z,e,v⟩ => ⟨z,e,v.1⟩))
    obtain ⟨v,e,y⟩ := persistent_almost D E Z U τ rate d
    have m := u l hl X (model_upgrade D E Z U T X y) v
    have q := a l hl _ (show Real.sqrt (X.rootSecond E) ∈ Set.Icc (0:ℝ) 1 from
      ⟨Real.sqrt_nonneg _,by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt e⟩)
    rw [← m] at q
    obtain ⟨n,g,z,hz,_,f,bad⟩ := b.closure _ q
    exact bad (hz f)
  have y := compact_avoid (k.prod h) w
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
    (fun _ => Law.prob_nonneg _ _) (fun n => Law.prob_mono _ ?_)
  rintro g ⟨z,m,hz,q⟩
  have a' := m
  obtain ⟨f,e,_,j⟩ := a'
  exact ⟨z,⟨hz,j.symm ▸ t (Z n) g f e⟩,m,hz,q⟩

open Superposition
variable (Q : Law (Shuffle P.color))
theorem approximate_success (Λ : Set ℝ) (A : ℝ → Profiles D E → Prop) (δ : ℝ) :
    1 - Q.prob (P.almostFailure D E Λ A (δ^2)) ≤
      Q.prob (P.allApproximate D E Λ A δ) := by
  let U := Q
  have r : U.prob (fun _ => True) = 1 := by simp [Law.prob,Law.avg_const]
  refine sub_le_iff_le_add.mpr ?_
  rw [← r]
  apply Law.prob_two
  intro g _
  refine or_iff_not_imp_left.mpr ?_
  unfold allApproximate
  push_neg
  rintro ⟨l,h,ψ,n,b,e⟩
  refine ⟨(l,P.empirical D E g (P.amplify ψ)),⟨P.amplify ψ,?_,?_,rfl⟩,h,e⟩
  · change P.squareMean (P.amplify ψ) ≤ 1
    rw [P.squareMean_amplify,← length_square,n,one_pow]
  · rw [P.amplified_residual]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) b _

end Model
end Types.Parts
end GaussianWave

end

/-! The same residual threshold works for every admissible size, without
a choice of a graph sequence or a preferred eigenbasis. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant

structure Ensemble (B : Types I) where
  allowed : B.Parts → Prop
  law : ∀ Q : B.Parts, allowed Q → Law (Shuffle Q.color)
  model : ∀ (Z : ℕ → B.Parts) (a : ∀ n, allowed (Z n)),
    StrictMono (fun n => (Z n).N) → Model Z (fun n => law (Z n) (a n))

namespace Ensemble

def simple (B : Types I) : Ensemble B where
  allowed _ := True
  law Q _ := (draws Q.color).given SimpleDraw
  model Z _ g := simple_model Z g

def lift (R : B.Base) : Ensemble B where
  allowed Q := Q.equalFibers
  law Q a := Q.liftLaw R a
  model Z a g := lift_model Z R g a

def configuration (B : Types I) : Ensemble B where
  allowed _ := True
  law Q _ := draws Q.color
  model Z _ g := ⟨g,unconditioned Z,mean_local Z (growing Z g)⟩

variable (F : Ensemble B)

theorem approximate_threshold {Λ : Set ℝ} (k : IsCompact Λ)
    (u : ∀ l ∈ Λ, Identified D E l) {A : ℝ → Profiles D E → Prop}
    (a : Accepts D E Λ A) {p : ℝ} (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, ∀ b : F.allowed Q, N₀ ≤ Q.N →
      1 - p ≤ (F.law Q b).prob (Q.allApproximate D E Λ A δ) := by
  by_contra! h
  choose Z b g bad using fun n => h n _ (Warming.pos n)
  obtain ⟨φ,m,t⟩ := strictMono_subseq_of_id_le (u := fun i => (Z i).N) g
  let L := fun n => F.law (Z (φ n)) (b (φ n))
  have T : Model (Z ∘ φ) L := F.model _ _ t
  have w := Model.no_bad_almost D E (Z ∘ φ) L T (fun n => Warming.height (φ n) ^ 2)
    (by simpa using ((Warming.down.mono_right nhdsWithin_le_nhds).comp m.tendsto_atTop).pow 2) k u a
  obtain ⟨n,y⟩ := (w.eventually (gt_mem_nhds pp)).exists
  exact (bad (φ n)).not_ge ((sub_le_sub_left (show (L n).prob _ < p from y).le 1).trans
    (Model.approximate_success D E (Z (φ n)) (L n) Λ A _))

theorem almost_away {Λ : Set ℝ} (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (o : ∀ l ∈ Λ, l ∉ E.finiteObstacles) (j : ℕ) {ε p : ℝ} (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, ∀ y : F.allowed Q, N₀ ≤ Q.N →
      1 - p ≤ (F.law Q y).prob (Q.allApproximate D E Λ (GaussianAt D E j ε) δ) :=
  approximate_threshold D E F k (fun l h _ t v => wave_identify D E (r l h) (o l h) t v)
    (accept_Xi D E Λ (wave_continuous D E Λ r (D.covariance_continuous E Λ r)) j e) pp

theorem almost_branch {Λ : Set ℝ} (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (b : B.BranchTest) (z : ∀ l ∈ Λ, l ≠ 0) (m : ∀ l ∈ Λ, ¬ B.meanOperator.HasEigenvalue l)
    (j : ℕ) {ε p : ℝ} (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, ∀ y : F.allowed Q, N₀ ≤ Q.N →
      1 - p ≤ (F.law Q y).prob (Q.allApproximate D E Λ (GaussianAt D E j ε) δ) :=
  approximate_threshold D E F k (fun l h => identified_branch D E (r l h) b (z l h) (m l h))
    (accept_Xi D E Λ (wave_continuous D E Λ r (D.covariance_continuous E Λ r)) j e) pp

open Superposition
variable {C : Types Bool}

theorem all_almost (D : TypedTree C V) (b : Biregular.Data C) (F : Ensemble C) {Λ : Set ℝ} (c : IsCompact Λ)
    (k : Λ ⊆ Biregular.bulk C) (j : ℕ) {ε p : ℝ} (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : C.Parts, ∀ y : F.allowed Q, N₀ ≤ Q.N →
      1 - p ≤ (F.law Q y).prob (fun g => ∀ l ∈ Λ, ∀ ψ : Q.Site → ℝ,
        length₂ ψ = 1 → length₂ (Q.matrix (Q.draw g) *ᵥ ψ - l • ψ) ≤ δ →
        Xi D b.expanding j l (Q.empirical D b.expanding g (Real.sqrt Q.N • ψ)) ≤ ε) :=
  almost_branch D b.expanding F c (fun _ u => b.regular D (k u)) b.branches
    (fun _ u => b.nonzero (k u)) (fun _ u => b.no_mean (k u)) j e pp

end Ensemble
end Types.Parts
end GaussianWave

end
