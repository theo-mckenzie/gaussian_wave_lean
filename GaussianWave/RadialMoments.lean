import GaussianWave.RadialSymmetry
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! Finite pointwise densities control even the singular part,
by applying Besicovitch differentiation in the reverse direction. -/
noncomputable section
namespace GaussianWave
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal

theorem regular_density_ac (μ : Measure ℝ) [IsFiniteMeasure μ] (S : Set ℝ)
    (f : ℝ → ℝ) (h : ∀ x ∈ S, Tendsto (fun r => μ.real (closedBall x r) / (2*r))
      (𝓝[>] 0) (𝓝 (f x))) :
    μ.restrict S ≪ volume := by
  have d : ∀ᵐ x ∂μ, x ∈ S → volume.rnDeriv μ x ≠ 0 := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume μ] with x a b
    have t := ENNReal.tendsto_ofReal (h x b)
    have q : Tendsto (fun r => volume (closedBall x r) / μ (closedBall x r))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (f x))⁻¹) := by
      refine (ENNReal.tendsto_inv_iff.mpr t).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r p
      have z : 0 < 2*r := mul_pos (by norm_num) p
      simp only [Real.volume_closedBall,
        ENNReal.ofReal_div_of_pos z,measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl (ENNReal.ofReal_pos.mpr z).ne')
    rw [tendsto_nhds_unique a q]
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  apply Measure.AbsolutelyContinuous.mk
  intro T t b
  have u : μ.withDensity (volume.rnDeriv μ) T = 0 :=
    le_zero_iff.mp ((Measure.withDensity_rnDeriv_le volume μ T).trans b.le)
  rw [withDensity_apply_eq_zero (Measure.measurable_rnDeriv _ _)] at u
  rw [Measure.restrict_apply t]
  apply le_zero_iff.mp
  refine le_trans (measure_mono_ae ?_) u.le
  filter_upwards [d] with x p
  exact fun a => ⟨p a.2,a.1⟩

namespace TypedTree
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B)

include E
theorem diagonal_derivative (x : V) (l : ℝ) (a : D.IsRegular l) :
    Tendsto (fun r => (D.spectralMeasure (unitVector x)).real (closedBall l r) / (2*r))
      (𝓝[>] 0) (𝓝 (D.covariance l x x / Real.pi)) := by
  have h : Tendsto (fun r => l - r) (𝓝[>] 0) (𝓝 l) := by
    simpa using (tendsto_const_nhds (x := l)).sub (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  have g : Tendsto (fun r => l + r) (𝓝[>] 0) (𝓝 l) := by
    simpa using (tendsto_const_nhds (x := l)).add (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  have p : ∀ᶠ r in 𝓝[>] (0:ℝ), l-r < l+r := by
    filter_upwards [self_mem_nhdsWithin] with r a
    have t : 0 < r := a
    linarith
  have u := (D.ray_density E a x x h g p 0).div_const Real.pi
  simp only [ray,Complex.ofReal_zero,zero_smul,add_zero,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0)] at u
  apply u.congr'
  filter_upwards with r
  rw [Real.closedBall_eq_Icc,show l+r-(l-r) = 2*r by ring]
  field_simp

theorem diagonal_ac (x : V) :
    (D.spectralMeasure (unitVector x)).restrict {l | D.IsRegular l} ≪ volume :=
  regular_density_ac _ _ _ (D.diagonal_derivative E x)

end TypedTree

end GaussianWave

end

/-! Continuous majorants for arbitrary closed sets. -/
noncomputable section
namespace GaussianWave
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal

namespace IntervalApprox

def cap (K : Set ℝ) (n : ℕ) (x : ℝ) :=
  if K.Nonempty then 1 - ramp 0 n (infDist x K) else 0

variable {K : Set ℝ} (n : ℕ) (x : ℝ)
theorem cap_continuous (K : Set ℝ) (n : ℕ) : Continuous (cap K n) := by
  unfold cap
  by_cases u : K.Nonempty
  · simp only [u,if_true,ramp]
    exact continuous_const.sub (continuous_const.min (continuous_const.max
      (continuous_const.add (continuous_const.mul (continuous_infDist_pt _)))))
  simpa [u] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))

theorem cap_range (K : Set ℝ) : cap K n x ∈ Icc (0:ℝ) 1 := by
  unfold cap
  have t := ramp_bounds 0 n (infDist x K)
  split
  · exact ⟨sub_nonneg.mpr t.2,sub_le_self _ t.1⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem cap_one (a : x ∈ K) : cap K n x = 1 := by
  simp [cap,show K.Nonempty from ⟨x,a⟩,infDist_zero_of_mem a,ramp]

variable (h : IsClosed K)
include h

theorem cap_limit : Tendsto (fun n => cap K n x) atTop (𝓝 (K.indicator (1 : ℝ → ℝ) x)) := by
  apply tendsto_const_nhds.congr'
  by_cases a : x ∈ K
  · exact .of_forall fun n => by simp [a,cap_one _ _ a]
  by_cases p : K.Nonempty
  · have b := (h.notMem_iff_infDist_pos p).mp a
    filter_upwards [eventual_ramp 0 b.ne'] with n q
    simp [a,cap,p,q,b.le]
  exact .of_forall fun n => by simp [a,cap,p]

theorem cap_integral (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ t, cap K n t ∂μ) atTop (𝓝 (μ.real K)) := by
  rw [← integral_indicator_one h.measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (cap_continuous K n).aestronglyMeasurable) (integrable_const _) ?_
    (.of_forall fun x => cap_limit x h)
  exact fun n => .of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (cap_range n x K).1]
    exact (cap_range n x K).2

end IntervalApprox

end GaussianWave

end

/-! Strong limit of continuous spectral cutoffs to any closed set. -/
noncomputable section
namespace GaussianWave
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal

namespace TypedTree
open IntervalApprox
open scoped InnerProductSpace
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {K : Set ℝ} (h : IsClosed K) (v : Waves V)

include h

theorem cap_square :
    Tendsto (fun n => ‖cfc (cap K n) D.A v‖^2) atTop
      (𝓝 ((D.spectralMeasure v).real K)) := by
  rw [← integral_indicator_one h.measurableSet]
  simp_rw [← D.spectral_square v (cap_continuous K _)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((cap_continuous K n).pow 2).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (cap_range n x K).1 (cap_range n x K).2
  by_cases t : x ∈ K <;> simpa [t] using (cap_limit x h).pow 2

theorem cap_strong :
    ∃ u : Waves V, Tendsto (fun n => cfc (cap K n) D.A v) atTop (𝓝 u) := by
  let F := atTop (α := ℕ)
  let g (n : ℕ) := cfc (cap K n) D.A v
  have q : Tendsto (fun t : ℕ × ℕ => ∫ x, (cap K t.1 x - cap K t.2 x)^2
      ∂D.spectralMeasure v) (F ×ˢ F) (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := D.spectralMeasure v)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) (.of_forall ?_)
    · exact .of_forall fun t =>
        (((cap_continuous K t.1).sub (cap_continuous K t.2)).pow 2).aestronglyMeasurable
    · refine .of_forall fun t => .of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have a := cap_range t.1 x K
      have b := cap_range t.2 x K
      nlinarith [a.1,a.2,b.1,b.2]
    intro x
    have b := cap_limit x h
    simpa using ((b.comp (tendsto_fst (g := F))).sub (b.comp (tendsto_snd (f := F)))).pow 2
  apply CompleteSpace.complete (f := Filter.map g F)
  rw [cauchy_map_iff]
  refine ⟨by unfold F; infer_instance,tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  have s := q.sqrt
  rw [Real.sqrt_zero] at s
  refine s.congr' ?_
  filter_upwards with t
  rw [D.spectral_square v ((cap_continuous K t.1).sub (cap_continuous K t.2)),
    Real.sqrt_sq (norm_nonneg _),cfc_sub _ _ _ (cap_continuous K t.1).continuousOn
      (cap_continuous K t.2).continuousOn,dist_eq_norm]
  rfl

end TypedTree

end GaussianWave

end

/-! Vanishing for every diagonal measure implies vanishing for
all vectors, including on Borel sets without any interior. -/
noncomputable section
namespace GaussianWave
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal

namespace TypedTree
open IntervalApprox
open scoped InnerProductSpace
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {K : Set ℝ} (h : IsClosed K) (v : Waves V)

theorem closed_null (h : IsClosed K)
    (z : ∀ x, D.spectralMeasure (unitVector x) K = 0) : D.spectralMeasure v K = 0 := by
  obtain ⟨u,q⟩ := D.cap_strong h v
  have e : u = 0 := by
    refine lp.ext (funext fun x => ?_)
    have t : Tendsto (fun n => cfc (cap K n) D.A (unitVector x)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have b := (D.cap_square h (unitVector x)).sqrt
      simpa only [measureReal_def,z x,ENNReal.toReal_zero,Real.sqrt_zero,
        Real.sqrt_sq (norm_nonneg _)] using b
    have s := (tendsto_const_nhds (x := unitVector x)).inner (𝕜 := ℂ) q
    have w := t.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
    have m : ⟪unitVector x,u⟫_ℂ = ⟪(0 : Waves V),v⟫_ℂ := by
      refine tendsto_nhds_unique s (w.congr' (.of_forall fun n => ?_))
      have p : IsSelfAdjoint (cfc (cap K n) D.A) := cfc_predicate _ _
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp p _ _
    rw [unitVector,lp.inner_single_left,inner_zero_left] at m
    change u x * star (1:ℂ) = 0 at m
    simpa using m
  have m := tendsto_nhds_unique (D.cap_square h v) (q.norm.pow 2)
  rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0)] at m
  exact (measureReal_eq_zero_iff).mp m

theorem spectral_null (m : MeasurableSet K)
    (z : ∀ x, D.spectralMeasure (unitVector x) K = 0) : D.spectralMeasure v K = 0 := by
  by_contra s
  obtain ⟨L,t,c,p⟩ := m.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) (pos_iff_ne_zero.mpr s)
  exact p.ne' (D.closed_null v c.isClosed fun x => measure_mono_null t (z x))

variable (E : Expanding B)
include E

theorem regular_ac : (D.spectralMeasure v).restrict {l | D.IsRegular l} ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro S m a
  rw [Measure.restrict_apply m]
  apply D.spectral_null _ (m.inter (D.open_regular E).measurableSet)
  intro x
  rw [← Measure.restrict_apply m]
  exact D.diagonal_ac E x a

theorem null_off_exceptions {S : Set ℝ} (m : MeasurableSet S) (a : volume S = 0) :
    D.spectralMeasure v S = D.spectralMeasure v (S ∩ D.nonregular) := by
  have p := D.regular_ac v E a
  rw [Measure.restrict_apply m] at p
  have b : ∀ᵐ l ∂D.spectralMeasure v, l ∉ S ∩ {l | D.IsRegular l} := by
    rw [ae_iff]
    simpa using p
  apply measure_congr
  filter_upwards [b,D.spectral_ae v] with l t s
  exact propext ⟨fun u => ⟨u,spectrum.algebraMap_mem ℂ (R := ℝ) (a := D.A) (r := l) s,
    fun e => t ⟨u,e⟩⟩,fun u => u.1⟩

end TypedTree

end GaussianWave

end

/-! All vector spectral measures have only an absolutely continuous
part and finitely many possible atoms. The nonzero exceptional points
of the regular and biregular models contribute no singular part. -/
noncomputable section
namespace GaussianWave
open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal

namespace TypedTree
open IntervalApprox
open scoped InnerProductSpace
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {K : Set ℝ} (h : IsClosed K) (v : Waves V)

variable (E : Expanding B)
include E

theorem ac_outside (T : Set ℝ) (m : MeasurableSet T)
    (p : ∀ l ∈ D.nonregular, l ∉ T → D.finiteBoundary l) :
    (D.spectralMeasure v).restrict Tᶜ ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro S t z
  rw [Measure.restrict_apply t,D.null_off_exceptions v E (t.inter m.compl)
    (measure_mono_null inter_subset_left z)]
  let F := S ∩ Tᶜ ∩ D.nonregular
  have u : F.Countable := ((D.nonregular_finite E).subset inter_subset_right).countable
  have g : (⋃ l ∈ F, ({l} : Set ℝ)) = F := by simp
  change D.spectralMeasure v F = 0
  rw [← g,measure_biUnion_null_iff u]
  intro l a
  exact D.spectral_null v (measurableSet_singleton l) (fun x =>
    (measureReal_eq_zero_iff).mp (D.finite_atom x (p l a.2 a.1.2)))

theorem finite_singular :
    D.nonregular.Finite ∧ (D.spectralMeasure v).restrict D.nonregularᶜ ≪ volume ∧
      D.spectralMeasure v = (D.spectralMeasure v).restrict D.nonregular +
        (D.spectralMeasure v).restrict D.nonregularᶜ :=
  ⟨D.nonregular_finite E,D.ac_outside v E _ (D.nonregular_finite E).measurableSet
    (fun _ a n => (n a).elim),
    (Measure.restrict_add_restrict_compl (D.nonregular_finite E).measurableSet).symm⟩

theorem purely_ac (p : ∀ l ∈ D.nonregular, D.finiteBoundary l) :
    D.spectralMeasure v ≪ volume := by
  simpa using D.ac_outside v E ∅ MeasurableSet.empty (fun l a _ => p l a)

end TypedTree

theorem Band.absolute_continuity {V : Type} {B : Types Unit} (D : TypedTree B V)
    (E : Expanding B) (v : Waves V) : D.spectralMeasure v ≪ volume := by
  apply D.purely_ac v E
  intro l a
  apply (alternating D E).finite
  rintro rfl
  exact a.2 ((regular_band E).mpr (by have := forward_pos E; linarith))

namespace Biregular.Data
variable {V : Type} {B : Types Bool} (b : Data B) (D : TypedTree B V) (v : Waves V)
include b

theorem away_from_zero : (D.spectralMeasure v).restrict ({0} : Set ℝ)ᶜ ≪ volume :=
  D.ac_outside v b.expanding _ (measurableSet_singleton _) (fun _ _ n => (b.alternating D).finite n)

theorem absolute_continuity (d : B.deg false = B.deg true) : D.spectralMeasure v ≪ volume := by
  apply D.purely_ac v b.expanding
  intro l a
  apply (b.alternating D).finite
  rintro rfl
  exact a.2 (b.at_zero d D)

end Biregular.Data

end GaussianWave

end

/-! The spherical sums are finite without a global finiteness
assumption on the underlying graph. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u r : V} {l : ℝ} {k j : ℕ}

open Polynomial

def shell (r : V) (n : ℕ) : Finset V :=
  ((D.ball_finite r n).toFinset).filter (fun y => D.depth y r = n)

@[simp] theorem mem_shell : y ∈ D.shell r k ↔ D.depth y r = k := by
  simp only [shell,Finset.mem_filter,Set.Finite.mem_toFinset,ball,mem_setOf_eq]
  exact ⟨And.right,fun e => ⟨(D.depth_comm r y).trans_le e.le,e⟩⟩

theorem shell_zero (r : V) : D.shell r 0 = {r} := by
  ext y
  simp [D.depth_zero]

def fromLayer (r : V) (n : ℕ) (x : V) (f : V → ℝ) :=
  ∑ y ∈ D.shell r n, if D.graph.Adj x y then f y else 0

theorem layer_slots (r : V) (k : ℕ) (x : V) (f : V → ℝ) :
    D.fromLayer r k x f =
      ∑ i, if D.depth (D.nbr x i) r = k then f (D.nbr x i) else 0 := by
  rw [fromLayer,← Finset.sum_filter,← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ => D.nbr x i) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun i a => Finset.mem_filter.mpr
      ⟨D.mem_shell.mpr (Finset.mem_filter.mp a).2,D.nbr_adj x i⟩
  · exact fun _ _ _ _ h => D.nbr_inj _ h
  intro y b
  obtain ⟨a,t⟩ := Finset.mem_filter.mp b
  obtain ⟨i,rfl⟩ := D.nbr_onto t
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.mem_shell.mp a⟩,rfl⟩

theorem parent_count (h : x ∈ D.shell r (k+1)) :
    D.fromLayer r k x (fun _ => 1) = 1 := by
  have t := D.mem_shell.mp h
  obtain ⟨i,p⟩ := D.depth_first (x := x) (z := r) (by intro q; simp [q] at t)
  rw [D.layer_slots,Finset.sum_eq_single i,if_pos (by omega)]
  · intro j _ a
    apply if_neg
    intro b
    have v := D.depth_next (D.nbr_adj x i) p
    have w := D.depth_next (D.nbr_adj x j) (z := r) (by omega)
    exact a (D.nbr_inj x (cons.inj (w.symm.trans v)).1)
  simp

theorem layer_split (h : x ∈ D.shell r (k+1)) (f : V → ℝ) :
    D.fromLayer r k x f + D.fromLayer r (k+2) x f = ∑ i, f (D.nbr x i) := by
  rw [D.layer_slots,D.layer_slots,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have t := D.mem_shell.mp h
  have p := D.depth_step (D.nbr_adj x i) r
  split_ifs <;> first | omega | simp

theorem initial_layer (r : V) (f : V → ℝ) :
    D.fromLayer r 1 r f = ∑ i, f (D.nbr r i) := by
  rw [D.layer_slots]
  simp [fun i => D.depth_adj (D.nbr_adj r i).symm]

end GaussianWave.TypedTree

end

/-! Double counting of oriented incidences between adjacent spheres. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u r : V} {l : ℝ} {k j : ℕ}

open Polynomial

theorem reverse_layers (r : V) (k j : ℕ) (f : V → ℝ) :
    ∑ x ∈ D.shell r k, D.fromLayer r j x f =
      ∑ y ∈ D.shell r j, D.fromLayer r k y (fun _ => 1) * f y := by
  unfold fromLayer
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp [adj_comm (v := x),ite_mul]

theorem forward_sum (r : V) (n : ℕ) (f : V → ℝ) :
    ∑ x ∈ D.shell r n, D.fromLayer r (n+1) x f =
      ∑ y ∈ D.shell r (n+1), f y := by
  rw [D.reverse_layers]
  exact Finset.sum_congr rfl fun y a => by rw [D.parent_count a,one_mul]

def layerFactor (B : Types I) (i : I) (n : ℕ) : ℝ :=
  if n = 0 then B.deg i else (B.deg i:ℝ) - 1

theorem children_count (a : x ∈ D.shell r k) :
    D.fromLayer r (k+1) x (fun _ => 1) = layerFactor B (D.ty x) k := by
  cases k with
  | zero =>
    have t := D.depth_zero.mp (D.mem_shell.mp a)
    subst x
    simp [layerFactor,D.initial_layer]
  | succ k =>
    have t := D.layer_split a (fun _ => 1)
    rw [D.parent_count a,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one] at t
    rw [layerFactor,if_neg (Nat.succ_ne_zero _)]
    linarith

theorem backward_sum (s : I) (a : ∀ x ∈ D.shell r k, D.ty x = s) (f : V → ℝ) :
    ∑ x ∈ D.shell r (k+1), D.fromLayer r k x f =
      layerFactor B s k * ∑ y ∈ D.shell r k, f y := by
  rw [D.reverse_layers,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y h => by rw [D.children_count h,a y h]

def shellSum (r : V) (k : ℕ) (f : V → ℝ) := ∑ x ∈ D.shell r k, f x

theorem shell_first (r : V) {f : V → ℝ} (p : Pairing.Solution D f l) :
    D.shellSum r 1 f = l * f r := by
  rw [shellSum,← D.forward_sum r 0,D.shell_zero,Finset.sum_singleton,D.initial_layer,p]

theorem shell_next (s : I) (a : ∀ x ∈ D.shell r k, D.ty x = s)
    {f : V → ℝ} (p : Pairing.Solution D f l) :
    D.shellSum r (k+2) f = l * D.shellSum r (k+1) f -
      layerFactor B s k * D.shellSum r k f := by
  rw [eq_sub_iff_add_eq',shellSum,shellSum,shellSum,← D.forward_sum r (k+1),
    ← D.backward_sum s a,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x h => (D.layer_split h f).trans (p x)

end GaussianWave.TypedTree

end

/-! The alternating degrees, the exact growth of each sphere,
and the distance polynomials based at either part. -/
noncomputable section
namespace GaussianWave.Biregular
open TypedTree MeasureTheory Polynomial
open scoped Classical
variable {V : Type} {B : Types Bool} {D : TypedTree B V} (b : Data B)
    {l : ℝ} {x y z r : V} {k : ℕ}

def part (i : Bool) : ℕ → Bool
  | 0 => i
  | n+1 => !(part i n)

def radialPoly (B : Types Bool) (i : Bool) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => X * radialPoly B i (n+1) -
      C (layerFactor B (part i n) n) * radialPoly B i n

theorem degree_two (i : Bool) :
    radialPoly B i 2 = X^2 - C (B.deg i : ℝ) := by
  simp [radialPoly,layerFactor,part,sq]

namespace Data
include b

theorem shell_part (a : x ∈ D.shell r k) : D.ty x = part (D.ty r) k := by
  induction k generalizing x with
  | zero =>
    have := D.depth_zero.mp (D.mem_shell.mp a)
    simp [this,part]
  | succ k ih =>
    have y := D.mem_shell.mp a
    obtain ⟨i,t⟩ := D.depth_first (x := x) (z := r) (by intro u; simp [u] at y)
    have p := ih (x := D.nbr x i) (D.mem_shell.mpr (by omega))
    rw [b.opposite (D.nbr_adj x i).symm,p,part]

theorem shell_card (r : V) (k : ℕ) :
    ((D.shell r (k+1)).card : ℝ) =
      layerFactor B (part (D.ty r) k) k * (D.shell r k).card := by
  have p := D.forward_sum r k (fun _ => (1:ℝ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at p
  rw [← p]
  calc
    _ = ∑ _x ∈ D.shell r k, layerFactor B (part (D.ty r) k) k :=
      Finset.sum_congr rfl fun x h => (D.children_count h).trans (by rw [b.shell_part h])
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem sphere_sum (r : V) (n : ℕ) {f : V → ℝ} (p : Pairing.Solution D f l) :
    D.shellSum r n f = (radialPoly B (D.ty r) n).eval l * f r := by
  induction n using Nat.twoStepInduction with
  | zero => simp [shellSum,D.shell_zero,radialPoly]
  | one => simpa [radialPoly] using D.shell_first r p
  | more n s t =>
    rw [D.shell_next _ (fun _ e => b.shell_part e) p,t,s,radialPoly]
    simp only [eval_sub,eval_mul,eval_X,eval_C]
    ring
end Data

end GaussianWave.Biregular

end

/-! The radial formula for the covariance column of an arbitrary
invariant finite-second-moment solution. No typicality assumption. -/
noncomputable section
namespace GaussianWave.Biregular
open TypedTree MeasureTheory Polynomial
open scoped Classical
variable {V : Type} {B : Types Bool} {D : TypedTree B V} (b : Data B)
    {l : ℝ} {x y z r : V} {k : ℕ}

namespace Data
include b
open Types.Parts

theorem radial_moment {Z : Process D} (m : Z.SolutionL2 l)
    (a : D.depth x r = k) :
    Z.secondKernel r x = (radialPoly B (D.ty r) k).eval l / (D.shell r k).card *
      Z.secondKernel r r := by
  have p := b.sphere_sum r k (Z.kernel_solution m r)
  have u : D.shellSum r k (Z.secondKernel r) =
      (D.shell r k).card * Z.secondKernel r x := by
    unfold shellSum
    calc
      _ = ∑ _y ∈ D.shell r k, Z.secondKernel r x :=
        Finset.sum_congr rfl fun y h => Z.radial (D.bipartite_homogeneous b) r y x
          ((D.mem_shell.mp h).trans a.symm)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have t : (0:ℝ) < (D.shell r k).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,D.mem_shell.mpr a⟩)
  rw [u] at p
  field_simp
  linarith

theorem radial_wave (h : D.IsRegular l) (a : D.depth x r = k) :
    D.covariance l r x = (radialPoly B (D.ty r) k).eval l / (D.shell r k).card *
      D.covariance l r r := by
  obtain ⟨Z,_,w⟩ := (h.unique_wave b.expanding).exists
  simpa only [Process.secondKernel,w.kernel] using
    b.radial_moment (w.solution b.expanding h) a

theorem surviving (E : Expanding B) {Z : Process D} (m : Z.SolutionL2 l)
    (h : D.IsRegular l) (n : l ≠ 0) (r x : V) :
    Z.secondKernel r x = Z.rootSecond E * D.covariance l r x / normalizer D E l := by
  obtain ⟨Y,_,w⟩ := (h.unique_wave E).exists
  have p := b.half_mass E m n r
  have q := b.half_mass E (w.solution E h) n r
  rw [Y.root_energy E w,Process.secondKernel,w.kernel] at q
  change B.w (D.ty r) * D.covariance l r r = normalizer D E l / 2 at q
  have t := normalizer_pos D E h
  have u : Z.secondKernel r r * normalizer D E l =
      Z.rootSecond E * D.covariance l r r := by
    apply mul_left_cancel₀ (B.positive (D.ty r)).ne'
    linear_combination normalizer D E l * p - Z.rootSecond E * q
  rw [b.radial_moment m (rfl : D.depth x r = _),b.radial_wave h (rfl : D.depth x r = _),
    eq_div_iff t.ne']
  rw [mul_assoc,u]
  ring

theorem surviving_bulk (E : Expanding B) {Z : Process D} (m : Z.SolutionL2 l)
    (h : l ∈ bulk B) :
    Z.CenteredSolution l ∧ ∀ r x,
      Z.secondKernel r x = Z.rootSecond E * D.covariance l r x / normalizer D E l :=
  ⟨Z.center_off_mean E m (b.no_mean h),b.surviving E m (b.regular D h) (b.nonzero h)⟩

end Data

end GaussianWave.Biregular

end
