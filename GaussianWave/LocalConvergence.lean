import GaussianWave.ScaleOne
import GaussianWave.GraphModels

/-! The spectral window argument requires local convergence and diverging size only. -/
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
open Superposition IntervalApprox
structure LocalLimit (Z : ℕ → B.Parts) (U : Experiment Z) : Prop where
  growth : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop
  tree : LocallyTree Z U

theorem Model.localLimit {Z : ℕ → B.Parts} {U : Experiment Z} (T : Model Z U) : LocalLimit Z U :=
  ⟨growing Z T.growth,T.localTree⟩

namespace LocalLimit

variable (Z : ℕ → B.Parts) (U : Experiment Z) (H : LocalLimit Z U)
    {a b : ℝ} (ha : D.traceMass E {a} = 0) (hb : D.traceMass E {b} = 0)

include H ha hb in
theorem fraction_limit :
    InProb U (fun n g => (Z n).fraction g a b) (D.traceMass E (Icc a b)) :=
  fraction_limit_of_spectral D E Z ha hb U (Model.local_in_probability D E Z U H.tree)

namespace Rows
variable {D} {x : V} {C : ℝ} (T : ∀ n, Rows (Z n) D x C) (h : 0 ≤ C) (y z : V)

def singleDraw (n : ℕ) := (U n).joint (fun _ => (T n).law)
def pairDraw (n : ℕ) := (U n).joint (fun _ => (T n).law.two)
theorem left {E : Type} [TopologicalSpace E]
    {f : ∀ n, Shuffle (Z n).color × (T n).R → E} {e : E} (p : InProb (singleDraw Z U T) f e) :
    InProb (pairDraw Z U T) (fun n z => f n (z.1,z.2.1)) e := by
  intro A m
  have b := p A m
  simp only [pairDraw,singleDraw,Law.prob,Law.joint_mean] at b ⊢
  apply b.congr'
  filter_upwards with n
  exact congrArg (U n).mean (funext fun g =>
    (Types.Parts.Rows.avg_left (T n).law (fun r => bit (f n (g,r) ∉ A))).symm)

theorem right {E : Type} [TopologicalSpace E]
    {f : ∀ n, Shuffle (Z n).color × (T n).R → E} {e : E} (p : InProb (singleDraw Z U T) f e) :
    InProb (pairDraw Z U T) (fun n z => f n (z.1,z.2.2)) e := by
  intro A m
  have b := p A m
  simp only [pairDraw,singleDraw,Law.prob,Law.joint_mean] at b ⊢
  apply b.congr'
  filter_upwards with n
  exact congrArg (U n).mean (funext fun g =>
    (Types.Parts.Rows.avg_right (T n).law (fun r => bit (f n (g,r) ∉ A))).symm)

include H h ha hb

theorem projection_entry :
    InProb (singleDraw Z U T) (fun n p =>
      (Z n).proj p.1 a b ((T n).site p.1 p.2 y) ((T n).site p.1 p.2 z))
        (D.projection a b y z) := by
  intro W w
  obtain ⟨ε,d,u⟩ := Metric.mem_nhds_iff.mp w
  obtain ⟨m,e⟩ := local_projection D E y z ha hb d
  have q := (H.tree m).const_mul
    (C * B.maxDegree ^ D.depth y x + C * B.maxDegree ^ D.depth z x)
  rw [mul_zero] at q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q
    (fun _ => Law.prob_nonneg _ _)
  intro n
  dsimp only [singleDraw]
  rw [prob_joint,← Law.mean_const_mul]
  apply Law.mono
  intro g
  rw [add_mul]
  refine le_trans ?_ (add_le_add ((T n).bad_rate h g y m) ((T n).bad_rate h g z m))
  apply Law.prob_two
  intro r s
  by_contra! p
  exact s (u (by
    rw [Metric.mem_ball,Real.dist_eq]
    exact e _ _ ((T n).lift g r) p.1 p.2))

theorem projection_mean_error :
    InProb U (fun n g =>
      (T n).law.mean (fun r =>
        |(Z n).proj g a b ((T n).site g r y) ((T n).site g r z) - D.projection a b y z|)) 0 := by
  have q := (projection_entry E Z U H ha hb T h y z).average
    (fun v => |v-D.projection a b y z|) (by fun_prop) (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    (by fun_prop) (fun _ _ => abs_le.mp (Eigenbasis.band_bound _ _ _ _ _))
  simp only [singleDraw,Law.joint_mean,sub_self,abs_zero] at q
  exact inProb_of_mean_zero (fun _ _ => Law.mean_nonneg _ fun _ => abs_nonneg _) q

theorem projection_mean :
    InProb U (fun n g =>
      (T n).law.mean (fun r =>
        (Z n).proj g a b ((T n).site g r y) ((T n).site g r z))) (D.projection a b y z) := by
  refine (projection_mean_error E Z U H ha hb T h y z).pull ?_
  intro A p
  obtain ⟨ε,q,u⟩ := Metric.mem_nhds_iff.mp p
  refine ⟨_,gt_mem_nhds q,?_⟩
  intro n g s
  apply u
  rw [Metric.mem_ball,Real.dist_eq]
  refine lt_of_le_of_lt ?_ s
  have w := (T n).law.avg_abs (fun r =>
      (Z n).proj g a b ((T n).site g r y) ((T n).site g r z) - D.projection a b y z)
  rw [Law.mean_sub,Law.avg_const] at w
  exact w

theorem projection_ratio (p : 0 < D.traceMass E (Icc a b)) :
    InProb U (fun n g =>
      (T n).law.mean (fun r =>
        (Z n).proj g a b ((T n).site g r y) ((T n).site g r z)) / (Z n).fraction g a b)
      (D.projection a b y z / D.traceMass E (Icc a b)) :=
  ((projection_mean E Z U H ha hb T h y z).both (fraction_limit D E Z U H ha hb)).comp
    (f := fun u => u.1/u.2) (continuousAt_fst.div continuousAt_snd p.ne')

end Rows
end LocalLimit
end Types.Parts
end GaussianWave

end

/-! Two-site covariance and the empirical distribution for arbitrary locally convergent graph laws. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering

open Sampling Warming Quant
open Superposition IntervalApprox
namespace LocalLimit

namespace Rows
variable {D : TypedTree B V} {x : V} {C : ℝ} {E : Expanding B} (W : WindowSpec D E)
    (Z : ℕ → B.Parts) (U : Experiment Z) (H : LocalLimit Z U)
    (T : ∀ n, Rows (Z n) D x C) (h : 0 ≤ C)

include H h in
theorem projection_cross_entry (y z : V) :
    InProb (pairDraw Z U T) (fun n w =>
      (Z n).proj w.1 W.lo W.hi ((T n).site w.1 w.2.1 y) ((T n).site w.1 w.2.2 z)) 0 := by
  have e := (tendsto_const_nhds (x := C * B.maxDegree ^ D.depth z x)).div_atTop H.growth
  apply inProb_of_sq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
  · exact fun _ => Law.mean_nonneg _ (fun _ => sq_nonneg _)
  intro n
  simp only [sub_zero,pairDraw,Law.joint_mean]
  exact (Law.mono _ (fun g => (T n).projection_cross_square W h g y z)).trans
    ((U n).avg_const _).le

include H h in
theorem projection_cross_reverse (y z : V) :
    InProb (pairDraw Z U T) (fun n w =>
      (Z n).proj w.1 W.lo W.hi ((T n).site w.1 w.2.2 y) ((T n).site w.1 w.2.1 z)) 0 := by
  have r (n : ℕ) (g : Shuffle (Z n).color) (i j : (Z n).Site) :
      (Z n).proj g W.lo W.hi i j = (Z n).proj g W.lo W.hi j i := by
    have e := Eigenbasis.band_symm ((Z n).hermitian ((Z n).draw g)) W.lo W.hi
    exact congrArg (fun A => A j i) e
  simp_rw [r _ _ ((T _).site _ _ y) ((T _).site _ _ z)]
  exact projection_cross_entry W Z U H T h z y

include H h in
theorem raw_pair {d : ℕ} (e : Fin d → V) :
    let K := Matrix.of fun i j => D.projection W.lo W.hi (e i) (e j)
    InProb (pairDraw Z U T) (fun n w =>
      twoCov ((Z n).proj w.1 W.lo W.hi) (fun r => (T n).site w.1 r ∘ e) w.2)
      (fromBlocks K 0 0 K) := by
  dsimp only
  apply InProb.matrix
  intro i j
  cases i <;> cases j <;> rename_i i j <;>
    simp only [twoCov,pick2,submatrix_apply,Function.comp_apply,
      Sum.elim_inl,Sum.elim_inr, fromBlocks_apply₁₁,fromBlocks_apply₂₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₂,of_apply,Matrix.zero_apply]
  · have t := left Z U T (projection_entry E Z U H W.left W.right T h (e i) (e j))
    exact t
  · exact projection_cross_entry W Z U H T h (e i) (e j)
  · exact projection_cross_reverse W Z U H T h (e i) (e j)
  · have t := right Z U T (projection_entry E Z U H W.left W.right T h (e i) (e j))
    exact t

include H in
theorem pair_fraction :
    InProb (pairDraw Z U T) (fun n w => (Z n).fraction w.1 W.lo W.hi) W.weight := by
  intro S u
  have f := fraction_limit D E Z U H W.left W.right S u
  simp only [pairDraw,Law.prob,Law.joint_mean] at f ⊢
  apply f.congr
  intro n
  exact congrArg (U n).mean
    (funext fun g => ((T n).law.two.avg_const _).symm)

include H h in
theorem scaled_pair {d : ℕ} (e : Fin d → V) :
    let K := Matrix.of fun i j => W.K (e i) (e j)
    InProb (pairDraw Z U T) (fun n w =>
      twoCov (((Z n).fraction w.1 W.lo W.hi)⁻¹ • (Z n).proj w.1 W.lo W.hi)
        (fun r => (T n).site w.1 r ∘ e) w.2) (fromBlocks K 0 0 K) := by
  have q := ((pair_fraction W Z U H T).both (raw_pair W Z U H T h e)).comp
    (f := fun u => u.1⁻¹ • u.2)
    ((continuousAt_fst.inv₀ W.mass.ne').smul continuousAt_snd)
  convert q using 1
  ext i j
  cases i <;> cases j <;> simp [WindowSpec.K,div_eq_inv_mul]

end Rows
variable {D : TypedTree B V} {E : Expanding B} {x : V} {C : ℝ} {d : ℕ}
    (W : WindowSpec D E) (Z : ℕ → B.Parts)
    (T : ∀ n, Rows (Z n) D x C)
    (U : Experiment Z) (H : LocalLimit Z U)
    (h : 0 ≤ C) (e : Fin d → V)
include H h in
theorem Rows.joint_test {μ : Measure (Vec d)} [IsGaussian μ]
    (u : CenteredCov μ (Matrix.of fun i j => W.K (e i) (e j)))
    (f : BoundedContinuousFunction (Vec d) ℝ) :
    Tendsto (fun z : Trial Z => (T z.n).law.mean (fun r =>
      f (restrictLabels ((T z.n).site z.graph r ∘ e) (z.gauss Z W.lo W.hi))))
      (high Z U) (𝓝 (∫ x, f x ∂μ)) := by
  let ν (n : ℕ) (g : Shuffle (Z n).color) :=
    (iid (Z n).Site).map ((Z n).sampleGaussian g W.lo W.hi)
  haveI (n : ℕ) (g : Shuffle (Z n).color) : IsGaussian (ν n g) := sample_gaussian _ _ _ _
  let v (n : ℕ) (g : Shuffle (Z n).color) (r : (T n).R) := (T n).site g r ∘ e
  have a := gaussian_expectation (double_cov u)
    (ν := fun n w => (ν n w.1).map (restrictLabels (pick2 (v n w.1) w.2)))
    (fun n w => gaussian_coords _) (fun n w =>
      ((Z n).sampleGaussian_cov w.1 W.lo W.hi).coords (pick2 (v n w.1) w.2))
    (scaled_pair W Z U H T h e) (productTest μ f)
  rw [double_zero] at a
  apply high_second
  · intro n g
    exact (deviation_integrable μ f (T n).law (v n g) (ν n g)).comp_measurable
      ((Z n).sample_measurable g W.lo W.hi)
  apply a.congr
  intro n
  dsimp only [pairDraw]
  rw [Law.joint_mean]
  refine congrArg (U n).mean (funext fun g => ?_)
  refine (deviation_formula μ f (T n).law (v n g) (ν n g)).symm.trans ?_
  exact integral_map ((Z n).sample_measurable g W.lo W.hi).aemeasurable
    (deviation_integrable μ f (T n).law (v n g) (ν n g)).aestronglyMeasurable
include H in
theorem fixed_gaussian :
    Tendsto (fun z : Trial Z => z.observations Z D E (z.gauss Z W.lo W.hi))
      (high Z U) (𝓝 W.reference) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro i
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  haveI := (W.reference_cov k i).2
  have q := Rows.joint_test W Z (fun n => (Z n).freshRows D E k i)
    U H (inv_pos.mpr (B.positive i)).le (orderOfSet (region D E k i))
    (W.reference_cov k i).1 f
  refine q.congr fun z => ?_
  simp only [Trial.observations,empirical,freshObserved,uniform_integral]
  rfl

include H in
theorem fixed_fraction :
    Tendsto (fun z : Trial Z => (Z z.n).fraction z.graph W.lo W.hi)
      (high Z U) (𝓝 W.weight) :=
  high_graph Z U (F := fun n g => (Z n).fraction g W.lo W.hi) (x := W.weight) (fraction_limit D E Z U H W.left W.right)

include H in
theorem fixed_positive : ∀ᶠ z : Trial Z in high Z U, 0 < ((Z z.n).proj z.graph W.lo W.hi).rank := by
  filter_upwards [(fixed_fraction W Z U H).eventually (lt_mem_nhds W.mass)] with z p
  rw [fraction_eq_rank] at p
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (Z z.n).size),zero_mul] at p
  exact Nat.cast_pos.mp p

include H in
theorem fixed_ball (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => chance (Z n) (U n) (fun g ξ =>
      ((Z n).proj g W.lo W.hi).rank = 0 ∨ ε <
        ballDist D E k ((Z n).empirical D E g ((Z n).sampleGaussian g W.lo W.hi ξ))
          W.reference)) atTop (𝓝 0) := by
  have q := ((ballDist_continuous D E k).tendsto (W.reference,W.reference)).comp
    ((fixed_gaussian W Z U H).prodMk_nhds (tendsto_const_nhds (x := W.reference)))
  have p := q.eventually (gt_mem_nhds ((ballDist_self D E k W.reference).trans_lt hε))
  have m := (high_iff Z U _).mp ((fixed_positive W Z U H).and p)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds m
    (fun _ => chance_nonneg _ _ _)
  intro n
  apply chance_mono
  rintro g ξ (e|e) ⟨a,b⟩
  · exact a.ne' e
  exact e.not_ge (le_of_lt b)

end LocalLimit
end Types.Parts
end GaussianWave

end

/-! Normalization and control at perturbed window centers under a local limit. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering

open Sampling Warming
open Superposition IntervalApprox
namespace LocalLimit

section
variable (D : TypedTree B V) (E : Expanding B) (Z : ℕ → B.Parts)
    (U : Experiment Z) (H : LocalLimit Z U)
    (P : B.Parts) (g : Shuffle P.color) (a b : ℝ) (ξ : P.Site → ℝ)
include H in
theorem power_excess :
    Tendsto (fun z : Trial Z => excess ((Z z.n).proj z.graph a b) z.coeff)
      (high Z U) (𝓝 0) := by
  refine high_second Z U (fun n g => excess_sq ((Z n).hermitian ((Z n).draw g)) a b) ?_
  have t := (tendsto_const_nhds (x := sqVar)).div_atTop H.growth
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
  · exact fun _ => Law.mean_nonneg _ fun _ => integral_nonneg fun _ => sq_nonneg _
  intro n
  apply le_trans _ ((U n).avg_const _).le
  apply Law.mono
  intro g
  have q := excess_bound ((Z n).hermitian ((Z n).draw g)) a b
  rw [(Z n).sites] at q
  exact q

variable {a b}
include H in
theorem power_limit (ha : D.traceMass E {a} = 0) (hb : D.traceMass E {b} = 0) :
    Tendsto (fun z : Trial Z => (Z z.n).powerShare z.graph a b z.coeff)
      (high Z U) (𝓝 (D.traceMass E (Icc a b))) := by
  have f := high_graph Z U (F := fun n g => (Z n).fraction g a b)
    (fraction_limit D E Z U H ha hb)
  have q := (power_excess Z U H a b).add f
  rw [zero_add] at q
  refine q.congr fun z => ?_
  dsimp only
  rw [fraction_eq_rank,excess,(Z z.n).sites,sub_div,sub_add_cancel,powerShare]

end

variable {D : TypedTree B V} {E : Expanding B} (W : WindowSpec D E)
    (ll : D.IsRegular W.lo) (rr : D.IsRegular W.hi)
    (Z : ℕ → B.Parts) (U : Experiment Z) (H : LocalLimit Z U)
    {l h : ℝ} (L : W.lo = l-h) (R : W.hi = l+h)
include H in
theorem interval_fraction {a b : ℝ} (ha : D.traceMass E {a} = 0) (hb : D.traceMass E {b} = 0) :
    Tendsto (fun z : Trial Z => z.frac Z a b) (high Z U) (𝓝 (D.traceMass E (Icc a b))) :=
  high_graph Z U (F := fun n g => (Z n).fraction g a b) (fraction_limit D E Z U H ha hb)
include H ll rr L R

theorem nearby_control {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ t : Trial Z × ℝ in high Z U ×ˢ 𝓝 l,
      |t.1.frac Z (t.2-h) (t.2+h) - W.weight| < ε ∧
      |t.1.power Z (t.2-h) (t.2+h) - W.weight| < ε ∧
      (Z t.1.n).squareMean
        (t.1.unscaled Z (t.2-h) (t.2+h) - t.1.unscaled Z W.lo W.hi) < ε := by
  obtain ⟨δ,p,i,o,u,v,x,y⟩ := bracket W ll rr (half_pos e)
  have a := (interval_fraction Z U H u v).eventually (lt_mem_nhds i)
  have b := (interval_fraction Z U H x y).eventually (gt_mem_nhds o)
  have c := (power_limit D E Z U H u v).eventually (lt_mem_nhds i)
  have d := (power_limit D E Z U H x y).eventually (gt_mem_nhds o)
  filter_upwards [((a.and b).and (c.and d)).prod_mk
    (show ∀ᶠ w in 𝓝 l, dist w l < δ from Metric.ball_mem_nhds _ p)] with ⟨z,w⟩ hq
  rcases hq with ⟨⟨⟨fa,fb⟩,pa,pb⟩,hw⟩
  dsimp only at fa fb pa pb hw ⊢
  rw [Real.dist_eq,abs_lt] at hw
  have m : Icc (W.lo+δ) (W.hi-δ) ⊆ Icc (w-h) (w+h) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have n : Icc (w-h) (w+h) ⊆ Icc (W.lo-δ) (W.hi+δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have j : Icc (W.lo+δ) (W.hi-δ) ⊆ Icc W.lo W.hi :=
    Icc_subset_Icc (by linarith) (by linarith)
  have k : Icc W.lo W.hi ⊆ Icc (W.lo-δ) (W.hi+δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  unfold Trial.frac at *
  unfold Trial.power Trial.unscaled
  refine ⟨abs_lt.mpr ?_,abs_lt.mpr ?_,?_⟩
  · constructor <;> linarith [(Z z.n).fraction_mono z.graph m,(Z z.n).fraction_mono z.graph n]
  · constructor <;> linarith [(Z z.n).power_mono z.graph z.coeff m,(Z z.n).power_mono z.graph z.coeff n]
  exact ((Z z.n).power_diff z.graph z.coeff m n j k).trans_lt (by linarith)

theorem moving_weight (s : Scaling) :
    Tendsto (fun t : Trial Z × ℝ => t.1.base Z s (t.2-h) (t.2+h))
      (high Z U ×ˢ 𝓝 l) (𝓝 W.weight) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [nearby_control W ll rr Z U H L R e] with t q
  rw [Real.dist_eq]
  cases s
  · exact q.1
  exact q.2.1

theorem moving_difference :
    Tendsto (fun t : Trial Z × ℝ => (Z t.1.n).squareMean
      (t.1.unscaled Z (t.2-h) (t.2+h) - t.1.unscaled Z W.lo W.hi))
      (high Z U ×ˢ 𝓝 l) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [nearby_control W ll rr Z U H L R e] with t q
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (squareMean_nonneg _ _)]
  exact q.2.2

theorem scaled_difference (s : Scaling) :
    Tendsto (fun t : Trial Z × ℝ => (Z t.1.n).squareMean
      (t.1.scaled Z s (t.2-h) (t.2+h) - t.1.gauss Z W.lo W.hi))
      (high Z U ×ˢ 𝓝 l) (𝓝 0) := by
  have z := moving_weight W ll rr Z U H L R
  have p := (Real.sqrt_pos.mpr W.mass).ne'
  have m := (z s).sqrt.inv₀ p
  have n : Tendsto (fun t : Trial Z × ℝ => (Real.sqrt (t.1.frac Z W.lo W.hi))⁻¹)
      (high Z U ×ˢ 𝓝 l) (𝓝 (Real.sqrt W.weight)⁻¹) :=
    ((fixed_fraction W Z U H).sqrt.inv₀ p).comp tendsto_fst
  have t := ((((m.sub n).pow 2).const_mul 2).mul (z .haar)).add
    (((n.pow 2).const_mul 2).mul (moving_difference W ll rr Z U H L R))
  simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,zero_mul,add_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => squareMean_nonneg _ _)
  intro u
  dsimp only
  rw [Trial.scaled_eq,Trial.gauss_eq]
  have q := (Z u.1.n).scalar_gap (u.1.unscaled Z (u.2-h) (u.2+h))
    (u.1.unscaled Z W.lo W.hi) (Real.sqrt (u.1.base Z s (u.2-h) (u.2+h)))⁻¹
      (Real.sqrt (u.1.frac Z W.lo W.hi))⁻¹
  rw [Trial.base_sq] at q
  exact q

theorem moving_lp (s : Scaling) (k : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t : Trial Z × ℝ in high Z U ×ˢ 𝓝 l,
      ballDist D E k (t.1.observations Z D E (t.1.scaled Z s (t.2-h) (t.2+h)))
        (t.1.observations Z D E (t.1.gauss Z W.lo W.hi)) ≤ ε := by
  have q := (scaled_difference W ll rr Z U H L R s).const_mul (perturbCost D E k)
  rw [mul_zero] at q
  filter_upwards [q.eventually (ge_mem_nhds (pow_pos p 3))] with t a
  exact perturb_lp _ _ _ _ _ _ _ p a

end LocalLimit
end Types.Parts
end GaussianWave

end

/-! Simultaneous compact windows with the same Gaussian vector for all centers. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering

open Sampling Warming
open Superposition IntervalApprox
namespace LocalLimit
variable (D : TypedTree B V) (E : Expanding B) (k : ℕ)
    (Λ : Set ℝ) (c : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (Z : ℕ → B.Parts) (U : Experiment Z) (H : LocalLimit Z U)
    (P : B.Parts) (g : Shuffle P.color) (ξ : P.Site → ℝ)
include r H in
theorem local_stable {l h ε : ℝ} (hl : l ∈ Λ) (e : 0 < ε)
    (W : WindowSpec D E) (a : W.lo = l-h) (b : W.hi = l+h)
    (u : D.IsRegular W.lo) (v : D.IsRegular W.hi)
    (w : ballDist D E k W.reference (waveProfile D E l 1) < ε/4) :
    ∀ᶠ t : Trial Z × ℝ in high Z U ×ˢ 𝓝[Λ] l,
      (Z t.1.n).stable D E k t.1.graph t.1.coeff t.2 h ε := by
  have d : 0 < ε/4 := by positivity
  have f := fixed_gaussian W Z U H
  have q := ((ballDist_continuous D E k).tendsto (W.reference,W.reference)).comp
    (f.prodMk_nhds (tendsto_const_nhds (x := W.reference)))
  have x := ((wave_continuous D E Λ r (D.covariance_continuous E Λ r) 1
    ⟨zero_le_one,le_rfl⟩ l hl).tendsto)
  have y := ((ballDist_continuous D E k).tendsto _).comp
    ((tendsto_const_nhds (x := waveProfile D E l 1)).prodMk_nhds x)
  have m := (q.eventually (gt_mem_nhds ((ballDist_self D E k W.reference).trans_lt d))).prod_mk
    (y.eventually (gt_mem_nhds ((ballDist_self D E k (waveProfile D E l 1)).trans_lt d)))
  have n := moving_weight W u v Z U H a b
  have j := ((n .gaussian).eventually (lt_mem_nhds W.mass)).and
    ((n .haar).eventually (lt_mem_nhds W.mass))
  have z := eventually_all.mpr fun s => moving_lp W u v Z U H a b s k d
  filter_upwards [m,(j.and z).filter_mono (Filter.prod_mono le_rfl nhdsWithin_le_nhds)]
    with t q t'
  obtain ⟨⟨f₁,f₂⟩,g₁⟩ := t'
  change 0 < (Z t.1.n).fraction t.1.graph (t.2-h) (t.2+h) at f₁
  rw [fraction_eq_rank,lt_div_iff₀ (Nat.cast_pos.mpr (Z t.1.n).size),zero_mul] at f₁
  refine ⟨Nat.cast_pos.mp f₁,f₂,fun s => ?_⟩
  have p := (ballDist_triangle D E k _ _ _).trans
    (add_le_add (g₁ s) (show ballDist D E k
      (t.1.observations Z D E (t.1.gauss Z W.lo W.hi)) W.reference ≤ ε/4 from le_of_lt q.1))
  have t₁ := (ballDist_triangle D E k _ _ _).trans (add_le_add p w.le)
  have t₂ := (ballDist_triangle D E k _ _ _).trans (add_le_add t₁
    (show ballDist D E k (waveProfile D E l 1) (waveProfile D E t.2 1) ≤ ε/4 from le_of_lt q.2))
  exact t₂.trans (by linarith)

include c r H in
theorem compact_stable {ε : ℝ} (e : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ᶠ z : Trial Z in high Z U, ∀ l ∈ Λ,
        (Z z.n).stable D E k z.graph z.coeff l h ε := by
  obtain ⟨h₀,p,t⟩ := reference_uniform D E Λ c r k (show 0 < ε/4 by positivity)
  refine ⟨h₀,p,fun h a b => compact_selection c _ ?_⟩
  intro l hl
  obtain ⟨W,u,v,w,x,y⟩ := t h a b l hl
  exact local_stable D E k Λ r Z U H hl e W u v w x y

include c r H in
theorem simultaneous_superpositions {ε : ℝ} (e : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      Tendsto (fun n => chance (Z n) (U n)
        ((Z n).superFailure D E k Λ h ε (tolerance D E k ε))) atTop (𝓝 0) := by
  obtain ⟨h₀,p,t⟩ := compact_stable D E k Λ c r Z U H (half_pos e)
  refine ⟨h₀,p,fun h a b => ?_⟩
  have u := (high_iff Z U _).mp (t h a b)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun _ => chance_nonneg _ _ _)
  intro n
  exact chance_mono _ _ fun g ξ w q => (Z n).stable_accepts D E k Λ e le_rfl g ξ q w

include c r H in
theorem diagonal_superpositions :
    ∃ h ε : ℕ → ℝ, Antitone h ∧ Antitone ε ∧ Tendsto h atTop (𝓝 0) ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 < h n ∧ 0 < ε n) ∧
      Tendsto (fun n => chance (Z n) (U n) ((Z n).superFailure D E k Λ
        (h n) (ε n) (tolerance D E k (ε n)))) atTop (𝓝 0) := by
  choose d p t using fun j => simultaneous_superpositions D E k Λ c r Z U H (pos j)
  obtain ⟨w,b,q,m⟩ := width_selection d p
  let A (j n : ℕ) := chance (Z n) (U n) ((Z n).superFailure D E k Λ
    (w j) (height j) (tolerance D E k (height j))) ≤ height j
  have a (j) : ∀ᶠ n in atTop, A j n :=
    (t j (w j) (m j).1 (m j).2).eventually (ge_mem_nhds (pos j))
  obtain ⟨u,v,f,y⟩ := select_late A a
  have z := (down.mono_right nhdsWithin_le_nhds).comp f
  have l : Antitone height := by
    intro i j h
    unfold height Quant.step
    gcongr
  refine ⟨w ∘ u,height ∘ u,b.comp_monotone v,l.comp_monotone v,q.comp f,z,
    fun n => ⟨(m _).1,pos _⟩,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (.of_forall fun _ => chance_nonneg _ _ _) y

include c r H in
theorem shrinking_superpositions :
    ∃ h : ℕ → ℝ, Antitone h ∧ Tendsto h atTop (𝓝 0) ∧ (∀ n, 0 < h n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) →
      Tendsto (fun n => chance (Z n) (U n)
        ((Z n).superFailure D E k Λ (h n) ε (τ n))) atTop (𝓝 0) := by
  obtain ⟨h,t,a,_,b,q,g,u⟩ := diagonal_superpositions D E k Λ c r Z U H
  refine ⟨h,a,b,fun n => (g n).1,fun ε e τ s => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (.of_forall fun _ => chance_nonneg _ _ _)
  filter_upwards [q.eventually (ge_mem_nhds (half_pos e)),
    s.eventually (ge_mem_nhds (tolerance_pos D E k e))] with n y z
  exact chance_mono (Z n) (U n) ((Z n).enlarge_error D E k Λ e y z
    (tolerance_pos D E k (g n).2).le)

include c r H in
theorem iterated_superpositions {ε : ℝ} (e : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) → Tendsto (fun n => chance (Z n) (U n)
        ((Z n).superFailure D E k Λ h ε (τ n))) atTop (𝓝 0) := by
  obtain ⟨h₀,p,t⟩ := simultaneous_superpositions D E k Λ c r Z U H e
  refine ⟨h₀,p,fun h a b τ s => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (t h a b)
    (.of_forall fun _ => chance_nonneg _ _ _)
  filter_upwards [s.eventually (ge_mem_nhds (tolerance_pos D E k e))] with n y
  apply chance_mono
  rintro g ξ ⟨l,u,q|⟨m,v,w,x⟩⟩
  · exact ⟨l,u,Or.inl q⟩
  exact ⟨l,u,Or.inr ⟨m,v,w.trans y,x⟩⟩

end LocalLimit
end Types.Parts
end GaussianWave

end

/-! Direct formulations for the independent-permutation and uniform simple ensembles. -/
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
open Superposition IntervalApprox

variable (k : ℕ) (Λ : Set ℝ) (h ε τ : ℝ)

/-- Conditional probability of failure given the adjacency matrix. -/
def matrixRisk (M : Matrix P.Site P.Site ℝ) :=
  (iid P.Site).real {ξ | P.superFailure D E k Λ h ε τ (P.representative M) ξ}

theorem proj_rep (g : Shuffle P.color) (a b : ℝ) :
    P.proj (P.representative (P.matrix (P.draw g))) a b = P.proj g a b := by
  let f (M : Matrix P.Site P.Site ℝ) :=
    if H : M.IsHermitian then Eigenbasis.band H a b else 0
  have e (x : Shuffle P.color) : f (P.matrix (P.draw x)) = P.proj x a b := by
    simp [f,P.hermitian,proj]
  rw [← e,← e,representative_draw]

theorem matrixRisk_eq (g : Shuffle P.color) :
    P.matrixRisk D E k Λ h ε τ (P.matrix (P.draw g)) =
      (iid P.Site).real {ξ | P.superFailure D E k Λ h ε τ g ξ} := by
  have v (ξ : P.Site → ℝ) (a b : ℝ) (s : Scaling) :
      P.vector (P.representative (P.matrix (P.draw g))) ξ a b s = P.vector g ξ a b s := by
    cases s <;> simp only [vector,proj_rep]
  unfold matrixRisk superFailure
  simp only [v,proj_rep,← empiricalMatrix_eq P D E g]
  rfl

def liftRisk (R : B.Base) (u : P.equalFibers) (i : I) :=
  (Law.uniform (P.permutations_pos R i)).mean fun t =>
    P.matrixRisk D E k Λ h ε τ (P.liftMatrix R u i t)

theorem liftRisk_eq (R : B.Base) (u : P.equalFibers) (i : I) :
    P.liftRisk D E k Λ h ε τ R u i =
      LocalLimit.chance P (P.liftLaw R u) (P.superFailure D E k Λ h ε τ) := by
  rw [liftRisk,← P.lift_test R u i (P.matrixRisk D E k Λ h ε τ)]
  simp only [matrixRisk_eq,LocalLimit.chance]

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (c : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)

include grow in
theorem simple_probability (h ε τ : ℕ → ℝ)
    (u : Tendsto (fun n => (Z n).chance ((Z n).superFailure D E k Λ (h n) (ε n) (τ n)))
      atTop (𝓝 0)) :
    Tendsto (fun n => (Z n).simpleMean ((Z n).matrixRisk D E k Λ (h n) (ε n) (τ n)))
      atTop (𝓝 0) := by
  refine simple_transfer Z grow (fun n => (Z n).matrixRisk D E k Λ (h n) (ε n) (τ n))
    (fun _ _ => measureReal_nonneg) (u.congr ?_)
  intro n
  exact congrArg (draws (Z n).color).mean (funext fun g =>
    ((Z n).matrixRisk_eq D E k Λ (h n) (ε n) (τ n) g).symm)

include grow c r

theorem simple_superpositions (p : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) → Tendsto (fun n =>
        (Z n).simpleMean ((Z n).matrixRisk D E k Λ h ε (τ n))) atTop (𝓝 0) := by
  obtain ⟨h₀,u,b⟩ := iterated_superpositions D E k Λ c r Z grow p
  exact ⟨h₀,u,fun h a d τ t => simple_probability D E k Λ Z grow
    (fun _ => h) (fun _ => ε) τ (b h a d τ t)⟩

theorem simple_shrinking :
    ∃ h : ℕ → ℝ, Antitone h ∧ Tendsto h atTop (𝓝 0) ∧ (∀ n, 0 < h n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) →
      Tendsto (fun n => (Z n).simpleMean ((Z n).matrixRisk D E k Λ (h n) ε (τ n)))
        atTop (𝓝 0) := by
  obtain ⟨h,m,a,b,t⟩ := shrinking_superpositions D E k Λ c r Z grow
  exact ⟨h,m,a,b,fun ε e τ u => simple_probability D E k Λ Z grow h (fun _ => ε) τ (t ε e τ u)⟩

variable (R : B.Base) (u : ∀ n, (Z n).equalFibers) (i : I)

theorem lift_superpositions (p : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) → Tendsto (fun n =>
        (Z n).liftRisk D E k Λ h ε (τ n) R (u n) i) atTop (𝓝 0) := by
  simp only [liftRisk_eq]
  exact LocalLimit.iterated_superpositions D E k Λ c r Z (liftSequence R Z u)
    ⟨grow,lifts_local R Z grow u⟩ p

theorem lift_shrinking :
    ∃ h : ℕ → ℝ, Antitone h ∧ Tendsto h atTop (𝓝 0) ∧ (∀ n, 0 < h n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) →
      Tendsto (fun n => (Z n).liftRisk D E k Λ (h n) ε (τ n) R (u n) i) atTop (𝓝 0) := by
  simp only [liftRisk_eq]
  exact LocalLimit.shrinking_superpositions D E k Λ c r Z (liftSequence R Z u)
    ⟨grow,lifts_local R Z grow u⟩

end Types.Parts
end GaussianWave

end

/-! Scale-one criterion with a choice of graph law. -/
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

variable {l : ℝ}
include T in
theorem nearest_small (r : D.IsRegular l) {ρ : ℝ} (p : 0 < ρ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ u : ∀ g, (Z n).Modes g,
      (U n).mean (fun g => (Z n).nearestCost D E g (u g) l h) ≤ ρ := by
  obtain ⟨h₀,y,t⟩ := uniform_window D E Z U T {l} isCompact_singleton (by simpa using r)
    (show 0 < ρ/4 by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds y)] with h a b
  obtain ⟨c,_,w⟩ := t h a b
  filter_upwards [(w (ρ/8) (by positivity)).eventually (ge_mem_nhds (by positivity : 0 < ρ/4))]
    with n e
  intro v
  let U := U n
  let F := (Z n).windowFailure D E (allBalls D E) {l} h (ρ/4) (ρ/8) c
  have q : U.mean (fun g => (Z n).nearestCost D E g (v g) l h) ≤ ρ/2 + 2 * U.prob F := by
    rw [← U.avg_const (ρ/2),Law.prob,← Law.mean_const_mul,← Law.mean_add]
    apply U.mono
    intro g
    split
    · rw [mul_one]
      exact ((Z n).nearest_range D E g (v g) l h).2.trans (le_add_of_nonneg_left (by positivity))
    next hn =>
      have z : (Z n).badFraction D E (allBalls D E) g (v g) l h (ρ/4) ≤ ρ/8 :=
        le_of_not_gt fun u => hn ⟨_,l,rfl,.inr u⟩
      linarith [(Z n).nearest_le D E g (v g) l h (show 0 < ρ/4 by positivity)]
  have f : U.prob F ≤ ρ/4 := e
  exact q.trans (by linarith)

variable (u : ℝ → ∀ n g, (Z n).Modes g) (l : ℝ)

def TailCondition : Prop :=
  ∀ t : ℝ, 0 < t → ∀ᶠ M : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
    (U n).mean (fun g => (Z n).windowTail g (u h n g) l h M) ≤ t

variable (r : D.IsRegular l) (a : TailCondition Z U u l)
include T r a

theorem mean_unit_small {t : ℝ} (p : 0 < t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (U n).mean (fun g => (Z n).unitCost D E g (u h n g) l h) ≤ t := by
  obtain ⟨C,c,s⟩ := scale_modulus D E r (show 0 < t/3 by positivity)
  obtain ⟨M,m,b⟩ := ((eventually_ge_atTop (0:ℝ)).and (a ((t/3)/C) (by positivity))).exists
  let K := 1 + C*(2*cutBound M)
  have k : 0 < K := by have := cut_pos m; unfold K; positivity
  filter_upwards [b,nearest_small D E Z U T r (show 0 < (t/3)/K by positivity)] with h x y
  filter_upwards [x,y] with n e j
  let U := U n
  have w := U.mono fun g => (Z n).cost_bound D E g (u h n g) h r
    (show 0 < t/3 by positivity) c m s
  rw [Law.mean_add,Law.mean_add,Law.avg_const,Law.mean_const_mul,Law.mean_const_mul] at w
  have v := (le_div_iff₀' c).mp e
  have z := (le_div_iff₀' k).mp (j (u h n))
  unfold K at z
  exact w.trans (by linarith)

/-- The two terms are the probability over graph and random index, and the
graph probability for the actual averaged probability measures. Both are
zero on empty windows. The statement permits a different basis per graph. -/
theorem scale_one {ε : ℝ} (e : 0 < ε) :
    ∀ t : ℝ, 0 < t → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (U n).mean (fun g => (Z n).selectionRisk D E g (u h n g) l h ε) +
      (U n).prob (fun g => (Z n).mixtureFailure D E g (u h n g) l h ε) ≤ t := by
  intro t p
  filter_upwards [mean_unit_small D E Z U T u l r a (show 0 < ε*t/2 by positivity)] with h q
  filter_upwards [q] with n b
  have w := (U n).mono fun g => (Z n).two_risks D E g (u h n g) l h ε
  rw [Law.mean_const_mul,Law.mean_add,Law.mean_const_mul] at w
  rw [Law.prob]
  apply le_of_mul_le_mul_left _ e
  exact w.trans (by linarith)

end Model
end Types.Parts
end GaussianWave

end

/-! One simultaneous obstruction for each locally convergent graph experiment. -/
noncomputable section
namespace GaussianWave.Biregular
open CavitySystem Filter Topology Set
open scoped Classical
variable {B : Types Bool} {V : Type} {D : TypedTree B V} {x y : V} {l : ℝ}

open Types.Parts Counting Config Config.Numbering Superposition Matrix MeasureTheory
attribute [local instance 2000] Types.Parts.shFinite

variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts) (g : Shuffle P.color)

theorem zero_local (b : Data B) (d : B.deg false = B.deg true) :
    D.IsRegular 0 ∧ ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ →
      ∀ (Z : ℕ → B.Parts) (U : Experiment Z), LocalLimit Z U →
      Tendsto (fun n => (U n).prob (fun g => zeroWitness D E (Z n) g η δ))
        atTop (𝓝 1) := by
  have r := b.at_zero d D
  let α := rootValue D E 0 (side true) (waveProfile D E 0 1) / 2
  have p : 0 < α := half_pos (side_positive D E b d)
  have e : 0 < α/3 := by positivity
  refine ⟨r,α/3,e,?_⟩
  intro δ q Z U H
  obtain ⟨h₀,y,t⟩ := LocalLimit.iterated_superpositions D E 0 {0} isCompact_singleton
    (by simpa using r) Z U H e
  let h := min h₀ (α * (δ/2))
  have j : 0 < h := lt_min y (mul_pos p (half_pos q))
  have u := t h j (min_le_left _ _) (fun _ => 0) tendsto_const_nhds
  have z : Tendsto (fun n => (U n).prob (fun g =>
      ¬zeroWitness D E (Z n) g (α/3) δ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun _ => Law.prob_nonneg _ _) ?_
    intro n
    change (U n).prob (fun g => ¬zeroWitness D E (Z n) g (α/3) δ) ≤ _
    rw [← LocalLimit.chance_graph]
    refine LocalLimit.chance_mono (Z n) (U n) fun g ξ no => by_contradiction fun v => no ?_
    exact witness_from_haar D E (Z n) g b d p q j (min_le_right _ _)
      (by unfold α; linarith) ξ v
  have w := z.const_sub 1
  rw [sub_zero] at w
  refine w.congr fun n => ?_
  refine sub_eq_iff_eq_add.mpr ?_
  rw [Law.prob,Law.prob,← map_add]
  exact ((U n).avg_const 1).symm.trans (by
    apply congrArg (U n).mean
    funext g
    rw [Pi.add_apply]
    split_ifs <;> norm_num)

end GaussianWave.Biregular

end
