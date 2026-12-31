import GaussianWave.UniformApproximation
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Positive continuous sandwiches for closed windows

Both approximants take values in [0,1]. They agree with the indicator
away from the shrinking endpoint strips, also for degenerate intervals.
-/

noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace IntervalApprox

def mask (a b x : ℝ) : ℝ := if x ∈ Icc a b then 1 else 0

def ramp (c : ℝ) (n : ℕ) (x : ℝ) := min 1 (max 0 (c + n*x))

def box (a b c : ℝ) (n : ℕ) (x : ℝ) := ramp c n (x-a) * ramp c n (b-x)

variable (a b c : ℝ) (n : ℕ)

theorem box_continuous : Continuous (box a b c n) := by
  unfold box ramp
  fun_prop

theorem ramp_bounds (x : ℝ) : ramp c n x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem bounded (x : ℝ) : box a b c n x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (ramp_bounds _ _ _).1 (ramp_bounds _ _ _).1,
   mul_le_one₀ (ramp_bounds _ _ _).2 (ramp_bounds _ _ _).1 (ramp_bounds _ _ _).2⟩

theorem mask_bounds (x : ℝ) : mask a b x ∈ Icc (0:ℝ) 1 := by
  unfold mask
  split <;> simp

theorem sandwich (x : ℝ) : box a b 0 n x ≤ mask a b x ∧ mask a b x ≤ box a b 1 n x := by
  unfold mask
  split
  next h =>
    have e {z : ℝ} (p : 0 ≤ z) : ramp 1 n z = 1 := by
      exact min_eq_left (le_trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg n) p)) (le_max_right _ _))
    refine ⟨(bounded a b 0 n x).2,?_⟩
    rw [box,e (sub_nonneg.mpr h.1),e (sub_nonneg.mpr h.2),one_mul]
  next h =>
    have e {z : ℝ} (p : z ≤ 0) : ramp 0 n z = 0 := by
      rw [ramp,zero_add,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) p),
        min_eq_right zero_le_one]
    refine ⟨?_,(bounded a b 1 n x).1⟩
    simp only [mem_Icc,not_and_or,not_le] at h
    rcases h with h|h
    · rw [box,e (sub_nonpos.mpr h.le),zero_mul]
    rw [box,e (sub_nonpos.mpr h.le),mul_zero]

theorem eventual_ramp {x : ℝ} (h : x ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ramp c m x = if 0 ≤ x then 1 else 0 := by
  rcases lt_or_gt_of_ne h with p|p
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c / -x))]
      with m hm
    rw [if_neg (not_le.mpr p),ramp,max_eq_left, min_eq_right zero_le_one]
    have y := (div_le_iff₀ (neg_pos.mpr p)).mp hm
    linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((1-c) / x))]
    with m hm
  rw [if_pos p.le,ramp,min_eq_left]
  exact le_trans (by linarith [(div_le_iff₀ p).mp hm] : 1 ≤ c + m*x) (le_max_right _ _)

theorem eventual_box {x : ℝ} (p : x ≠ a) (q : x ≠ b) :
    ∀ᶠ n in atTop, box a b c n x = mask a b x := by
  filter_upwards [eventual_ramp c (sub_ne_zero.mpr p),eventual_ramp c (sub_ne_zero.mpr q.symm)]
    with m u v
  simp only [box,u,v,sub_nonneg,mask,mem_Icc]
  split_ifs <;> norm_num1
  all_goals grind

end IntervalApprox
end GaussianWave

end

/-! # Interval masses and point masses from continuous tests -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace IntervalApprox
variable (μ : Measure ℝ) [IsFiniteMeasure μ] (a b c : ℝ)

theorem ae_ne {t : ℝ} (p : μ.real {t} = 0) : ∀ᵐ x ∂μ, x ≠ t := by
  rw [ae_iff]
  simpa [measureReal_def,ENNReal.toReal_eq_zero_iff,measure_ne_top] using p

theorem integral_box (p : μ.real {a} = 0) (q : μ.real {b} = 0) :
    Tendsto (fun n => ∫ x, box a b c n x ∂μ) atTop (𝓝 (μ.real (Icc a b))) := by
  rw [← integral_indicator_one measurableSet_Icc]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (box_continuous a b c n).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (bounded a b c n x).1]
      exact (bounded a b c n x).2
  filter_upwards [ae_ne μ p,ae_ne μ q] with x h k
  rw [show (Icc a b).indicator (1 : ℝ → ℝ) x = mask a b x by simp [indicator,mask]]
  exact tendsto_const_nhds.congr' ((eventual_box a b c h k).mono fun _ e => e.symm)

theorem integral_atom :
    Tendsto (fun η => ∫ x, window a η x ∂μ) (𝓝[>] 0) (𝓝 (μ.real {a})) := by
  rw [← integral_indicator_one (measurableSet_singleton a)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) (.of_forall ?_)
  · filter_upwards [self_mem_nhdsWithin] with η h
    exact (continuous_window a h).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η h
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (window_pos a h x)]
      exact window_le a h x
  intro x
  by_cases h : x = a
  · subst x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η he
    simp [window,div_self (pow_ne_zero 2 (show 0 < η from he).ne')]
  have z : Tendsto (fun η : ℝ => η^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).pow 2)
  simpa [window,h] using z.div (tendsto_const_nhds.add z)
    (by simpa using pow_ne_zero 2 (sub_ne_zero.mpr h) : (x-a)^2 + 0 ≠ 0)

end IntervalApprox
end GaussianWave

end

/-! # Poisson inversion at continuity endpoints for a finite positive measure -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace IntervalApprox
open Real

def pKernel (η t x : ℝ) := η / ((x-t)^2 + η^2)

def poisson (μ : Measure ℝ) (η t : ℝ) := ∫ x, pKernel η t x ∂μ

def jump (a b η x : ℝ) := arctan ((b-x)/η) - arctan ((a-x)/η)

variable {a b η : ℝ} (p : 0 < η) (e : a ≤ b)

include p in
theorem kernel_cont : Continuous (Function.uncurry (pKernel η)) :=
  continuous_const.div (by fun_prop)
    (fun z => (show 0 < (z.2-z.1)^2 + η^2 by positivity).ne')

include p in
theorem kernel_bound (t x : ℝ) : ‖pKernel η t x‖ ≤ 1 / η := by
  rw [pKernel,Real.norm_eq_abs,abs_of_pos (by positivity),div_le_div_iff₀ (by positivity) p]
  nlinarith [sq_nonneg (x-t)]

include p e in
theorem kernel_interval (x : ℝ) :
    (∫ t in Ioc a b, pKernel η t x) = jump a b η x := by
  rw [← intervalIntegral.integral_of_le e]
  have c : Continuous (fun t => pKernel η t x) :=
    (kernel_cont p).comp (continuous_id.prodMk continuous_const)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => arctan ((t-x)/η)) _ (c.intervalIntegrable a b)
  intro t _
  have h := (hasDerivAt_arctan ((t-x)/η)).comp t
    (((hasDerivAt_id' t).sub_const x).div_const η)
  convert h using 1
  unfold pKernel
  have w : 0 < (x-t)^2 + η^2 := by positivity
  have v : 0 < 1 + ((t-x)/η)^2 := by positivity
  field_simp
  ring

theorem jump_bound (a b η x : ℝ) : ‖jump a b η x‖ ≤ π := by
  rw [Real.norm_eq_abs,jump,abs_le]
  constructor <;> linarith [arctan_lt_pi_div_two ((b-x)/η),arctan_lt_pi_div_two ((a-x)/η),
    neg_pi_div_two_lt_arctan ((b-x)/η),neg_pi_div_two_lt_arctan ((a-x)/η)]

theorem atan_boundary {y : ℝ} (e : y ≠ 0) :
    Tendsto (fun η => arctan (y/η)) (𝓝[>] 0) (𝓝 (if 0 < y then π/2 else -(π/2))) := by
  simp only [div_eq_mul_inv y]
  rcases lt_or_gt_of_ne e with p|p
  · rw [if_neg (not_lt_of_ge p.le)]
    exact (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg p)
  rw [if_pos p]
  exact (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop p)

include e in
theorem jump_limit (x : ℝ) (s : x ≠ a) (t : x ≠ b) :
    Tendsto (fun η => jump a b η x) (𝓝[>] 0) (𝓝 (π * (Icc a b).indicator (1 : ℝ → ℝ) x)) := by
  have u := (atan_boundary (sub_ne_zero.mpr t.symm)).sub (atan_boundary (sub_ne_zero.mpr s.symm))
  unfold jump
  convert u using 2
  simp only [sub_pos,indicator,mem_Icc,Pi.one_apply]
  split_ifs <;> first | ring1 | grind

variable (μ : Measure ℝ) [IsFiniteMeasure μ]
include p in
theorem kernel_product (a b : ℝ) :
    Integrable (Function.uncurry (pKernel η)) ((volume.restrict (Ioc a b)).prod μ) :=
  (integrable_const _).mono' (kernel_cont p).aestronglyMeasurable
    (.of_forall fun _ => kernel_bound p _ _)

include p e in
theorem poisson_interval :
    (∫ t in Ioc a b, poisson μ η t) = ∫ x, jump a b η x ∂μ := by
  unfold poisson
  rw [integral_integral_swap (kernel_product p μ a b)]
  simp_rw [kernel_interval p e]

include e in
theorem inversion (ha : μ.real {a} = 0) (hb : μ.real {b} = 0) :
    Tendsto (fun η => ∫ t in Ioc a b, poisson μ η t) (𝓝[>] 0) (𝓝 (π * μ.real (Icc a b))) := by
  rw [← integral_indicator_one measurableSet_Icc,← integral_const_mul]
  apply Tendsto.congr' (f₁ := fun η => ∫ x, jump a b η x ∂μ)
  · filter_upwards [self_mem_nhdsWithin] with η (h : 0 < η)
    exact (poisson_interval h e μ).symm
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => π) ?_
    (.of_forall fun η => .of_forall fun x => jump_bound _ _ _ _) (integrable_const _) ?_
  · exact .of_forall fun η => (show Continuous (jump a b η) by
      unfold jump
      exact (continuous_arctan.comp (by fun_prop)).sub (continuous_arctan.comp (by fun_prop))).aestronglyMeasurable
  filter_upwards [ae_ne μ ha, ae_ne μ hb] with x s t
  exact jump_limit e x s t

end IntervalApprox
end GaussianWave

end

/-! # From joint boundary values to densities of moving intervals -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace IntervalApprox
open Real CavitySystem
variable (μ : Measure ℝ) [IsFiniteMeasure μ] {a b d ε l : ℝ}

theorem density_bound (e : a < b) (ha : μ.real {a} = 0) (hb : μ.real {b} = 0)
    (h : ∀ᶠ η in 𝓝[>] 0, ∀ t ∈ Ioc a b, |poisson μ η t - d| ≤ ε) :
    |π * μ.real (Icc a b) / (b-a) - d| ≤ ε := by
  refine le_of_tendsto (((inversion e.le μ ha hb).div_const (b-a)).sub_const d).abs ?_
  filter_upwards [h,self_mem_nhdsWithin] with η v (p : 0 < η)
  have u := norm_setIntegral_le_of_norm_le_const (f := fun t => poisson μ η t - d)
    (s := Ioc a b) (μ := volume) (C := ε) (by rw [volume_Ioc]; exact ENNReal.ofReal_lt_top)
    (fun x hx => by rw [Real.norm_eq_abs]; exact v x hx)
  have m : IntegrableOn (poisson μ η) (Ioc a b) volume :=
    (kernel_product p μ a b).integral_prod_left
  rw [Real.norm_eq_abs,integral_sub m (integrable_const _),setIntegral_const,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr e.le),smul_eq_mul] at u
  rw [div_sub' (sub_ne_zero.mpr e.ne'),abs_div,abs_of_pos (sub_pos.mpr e),
    div_le_iff₀ (sub_pos.mpr e)]
  exact u

theorem point_close {t η δ : ℝ} (p : 0 < η) (q : |t-l| + η < δ) :
    dist (spectralPoint t η) (l:ℂ) < δ := by
  rw [dist_eq_norm,spectralPoint,add_sub_right_comm,← Complex.ofReal_sub]
  refine (norm_add_le _ _).trans_lt ?_
  simpa only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p] using q

theorem moving_density {α : Type} {F : Filter α} {u v : α → ℝ}
    (h : Tendsto (fun z : ℂ => poisson μ z.im z.re) (𝓝[upper] (l:ℂ)) (𝓝 d))
    (hu : Tendsto u F (𝓝 l)) (hv : Tendsto v F (𝓝 l))
    (p : ∀ᶠ n in F, u n < v n) (f : ∀ᶠ n in F, μ.real {u n} = 0)
    (g : ∀ᶠ n in F, μ.real {v n} = 0) :
    Tendsto (fun n => π * μ.real (Icc (u n) (v n)) / (v n-u n)) F (𝓝 d) := by
  refine Metric.tendsto_nhds.mpr fun ε w => ?_
  obtain ⟨δ,r,b⟩ := Metric.tendsto_nhdsWithin_nhds.mp h _ (half_pos w)
  filter_upwards [p,f,g,Metric.tendsto_nhds.mp hu _ (half_pos r),
    Metric.tendsto_nhds.mp hv _ (half_pos r)] with n pn fn gn un vn
  rw [Real.dist_eq,abs_lt] at un vn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (density_bound μ pn fn gn ?_) (half_lt_self w)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos r))]
    with η (pe : 0 < η) (qe : η < δ/2)
  intro t ht
  have m : |t-l| + η < δ := by
    rw [← lt_sub_iff_add_lt,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have s := b (x := spectralPoint t η) (by simpa [upper,spectralPoint] using pe) (point_close pe m)
  simpa [Real.dist_eq,spectralPoint] using s.le

end IntervalApprox
end GaussianWave

end

/-!
# Scalar spectral measures of the covering tree
The spectral functional is evaluated on the actual adjacency operator.
Its Riesz measure is supported on the real spectrum.
-/

noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical CompactlySupported InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace TypedTree
variable (D : TypedTree B V)
variable (v : Waves V)

set_option maxHeartbeats 900000 in
def spectralForm : C_c(spectrum ℝ D.A, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (⟪v,cfcHom (R := ℝ) (D.self_adjoint univ) f.toContinuousMap v⟫_ℂ).re
  map_add' f g := by
    change (⟪v,cfcHom (R := ℝ) (D.self_adjoint univ)
      (f.toContinuousMap + g.toContinuousMap) v⟫_ℂ).re = _
    rw [map_add,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  map_smul' a f := by
    change (⟪v,cfcHom (R := ℝ) (D.self_adjoint univ) (a • f.toContinuousMap) v⟫_ℂ).re = _
    rw [map_smul,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change _ = a * _
    rfl
  monotone' := by
    intro f g h
    have m := cfcHom_mono (D.self_adjoint univ) (show f.toContinuousMap ≤ g.toContinuousMap from h)
    have t := ((ContinuousLinearMap.le_def _ _).mp m).re_inner_nonneg_right v
    rw [ContinuousLinearMap.sub_apply,inner_sub_right] at t
    exact sub_nonneg.mp t

def spectralMeasure : Measure ℝ :=
  (RealRMK.rieszMeasure (D.spectralForm v)).map Subtype.val

instance form_finite : IsFiniteMeasure (RealRMK.rieszMeasure (D.spectralForm v)) := by
  let f : C_c(spectrum ℝ D.A, ℝ) := ⟨⟨fun _ => 1,continuous_const⟩,HasCompactSupport.of_compactSpace _⟩
  exact ⟨lt_of_le_of_lt (RealRMK.rieszMeasure_le_of_eq_one (D.spectralForm v) (f := f)
    (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)) ENNReal.ofReal_lt_top⟩

instance spectral_finite : IsFiniteMeasure (D.spectralMeasure v) := by
  unfold spectralMeasure
  infer_instance

theorem spectral_ae : ∀ᵐ t ∂D.spectralMeasure v, t ∈ spectrum ℝ D.A :=
  ae_map_iff (measurable_subtype_coe.aemeasurable)
    (spectrum.isCompact D.A).measurableSet |>.mpr (.of_forall fun t => t.property)

theorem spectral_integrable {f : ℝ → ℝ} (c : Continuous f) :
    Integrable f (D.spectralMeasure v) := by
  rw [spectralMeasure,integrable_map_measure c.aestronglyMeasurable measurable_subtype_coe.aemeasurable]
  exact (c.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem spectral_eval {f : ℝ → ℝ} (c : Continuous f) :
    (∫ t, f t ∂D.spectralMeasure v) = (⟪v,cfc f D.A v⟫_ℂ).re := by
  rw [spectralMeasure,integral_map measurable_subtype_coe.aemeasurable c.aestronglyMeasurable,
    cfc_apply _ _ (D.self_adjoint univ) c.continuousOn]
  exact RealRMK.integral_rieszMeasure (D.spectralForm v)
    ⟨⟨_,c.continuousOn.restrict⟩,HasCompactSupport.of_compactSpace _⟩

theorem spectral_mass : (D.spectralMeasure v).real univ = ‖v‖^2 := by
  have e := D.spectral_eval v (continuous_const (y := (1:ℝ)))
  have h : cfc (fun _ : ℝ => 1) D.A = 1 := cfc_one ℝ D.A (D.self_adjoint univ)
  rw [integral_const,smul_eq_mul,mul_one,h] at e
  change _ = (⟪v,v⟫_ℂ).re at e
  exact e.trans (inner_self_eq_norm_sq (𝕜 := ℂ) v)

end TypedTree
end GaussianWave

end

/-! # Polarization and the continuity points of the weighted spectral measure -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace TypedTree
open IntervalApprox
variable (D : TypedTree B V) (E : Expanding B) (x y : V) (s : ℝ)

def ray (x y : V) (s : ℝ) : Waves V := unitVector x + (s:ℂ) • unitVector y

theorem entry_inner (f : ℝ → ℝ) :
    ⟪unitVector x, cfc f D.A (unitVector y)⟫_ℂ = D.entry f x y := by
  unfold unitVector
  rw [lp.inner_single_left]
  change D.entry f x y * star (1:ℂ) = _
  rw [star_one,mul_one]

theorem real_symm (f : ℝ → ℝ) : (D.entry f x y).re = (D.entry f y x).re := by
  have h : IsSelfAdjoint (cfc f D.A) := cfc_predicate f D.A
  rw [← D.entry_inner,← D.entry_inner]
  have e := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h (unitVector x) (unitVector y)
  refine (congrArg Complex.re e.symm).trans ?_
  rw [← inner_conj_symm,Complex.conj_re]
  rfl

theorem eval_unit {f : ℝ → ℝ} (c : Continuous f) :
    (∫ t, f t ∂D.spectralMeasure (unitVector x)) = (D.entry f x x).re := by
  rw [D.spectral_eval _ c,D.entry_inner]

theorem eval_ray {f : ℝ → ℝ} (c : Continuous f) :
    (∫ t, f t ∂D.spectralMeasure (ray x y s)) = (D.entry f x x).re +
      2*s*(D.entry f x y).re + s^2*(D.entry f y y).re := by
  rw [D.spectral_eval _ c,ray,map_add,map_smul]
  simp only [inner_add_left,inner_add_right,inner_smul_right,inner_smul_left,D.entry_inner,
    Complex.conj_ofReal, Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,D.real_symm y x]
  ring

def projection (a b : ℝ) (x y : V) : ℝ :=
  ((D.spectralMeasure (ray x y 1)).real (Icc a b) -
    (D.spectralMeasure (ray x y (-1))).real (Icc a b)) / 4

def traceMass (S : Set ℝ) := ∑ i, B.w i * (D.spectralMeasure (unitVector (D.root E i))).real S

theorem atom_type (t : ℝ) {x y : V} (e : D.ty x = D.ty y) :
    (D.spectralMeasure (unitVector x)).real {t} =
      (D.spectralMeasure (unitVector y)).real {t} := by
  refine tendsto_nhds_unique_of_eventuallyEq (integral_atom _ t) (integral_atom _ t) ?_
  filter_upwards [self_mem_nhdsWithin] with η (p : 0 < η)
  have g := (D.columns (w := spectralPoint t η) (by simpa [spectralPoint] using p)).diagonal_type e
  rw [D.eval_unit _ (continuous_window t p),D.eval_unit _ (continuous_window t p),
    D.window_full t p,D.window_full t p,noiseK,noiseK,imEntry,imEntry,g]

theorem atom_zero {t : ℝ} (p : D.traceMass E {t} = 0) :
    (D.spectralMeasure (unitVector x)).real {t} = 0 := by
  rw [D.atom_type t (D.root_type E (D.ty x)).symm]
  have q := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (B.positive i).le (measureReal_nonneg (μ :=
      D.spectralMeasure (unitVector (D.root E i))) (s := {t})))).mp p (D.ty x) (Finset.mem_univ _)
  exact (mul_eq_zero.mp q).resolve_left (B.positive _).ne'

theorem regular_atom {t : ℝ} (p : D.IsRegular t) : D.traceMass E {t} = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  let u := D.root E i
  suffices (D.spectralMeasure (unitVector u)).real {t} = 0 from by rw [this,mul_zero]
  have a : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have q := a.mul (Complex.continuous_im.continuousAt.tendsto.comp
    ((D.joint_green E p u u).comp (CavitySystem.vertical_upper t)))
  rw [zero_mul] at q
  refine tendsto_nhds_unique_of_eventuallyEq (integral_atom _ t) q ?_
  filter_upwards [self_mem_nhdsWithin] with η (h : 0 < η)
  rw [D.eval_unit _ (continuous_window t h),D.window_full t h]
  rfl

theorem ray_atom {t : ℝ} (p : D.traceMass E {t} = 0) :
    (D.spectralMeasure (ray x y s)).real {t} = 0 := by
  have g := (integral_atom (D.spectralMeasure (unitVector x)) t).const_mul 2 |>.add
    ((integral_atom (D.spectralMeasure (unitVector y)) t).const_mul (2*s^2))
  rw [D.atom_zero E x p,D.atom_zero E y p,mul_zero,mul_zero,add_zero] at g
  have b : (D.spectralMeasure (ray x y s)).real {t} +
      (D.spectralMeasure (ray x y (-s))).real {t} = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq ((integral_atom _ t).add (integral_atom _ t)) g ?_
    filter_upwards [self_mem_nhdsWithin] with η (h : 0 < η)
    simp only [D.eval_ray _ _ _ (continuous_window t h),D.eval_unit _ (continuous_window t h)]
    ring
  exact (add_eq_zero_iff_of_nonneg measureReal_nonneg measureReal_nonneg).mp b |>.1

variable {a b : ℝ} (ha : D.traceMass E {a} = 0) (hb : D.traceMass E {b} = 0)
include E ha hb

theorem projection_limit (c : ℝ) :
    Tendsto (fun n => (D.entry (box a b c n) x y).re) atTop (𝓝 (D.projection a b x y)) := by
  have t (s : ℝ) := integral_box _ a b c (D.ray_atom E x y s ha) (D.ray_atom E x y s hb)
  refine (((t 1).sub (t (-1))).div_const 4).congr fun n => ?_
  rw [D.eval_ray _ _ _ (box_continuous _ _ _ _),D.eval_ray _ _ _ (box_continuous _ _ _ _)]
  ring

theorem projection_diag :
    D.projection a b x x = (D.spectralMeasure (unitVector x)).real (Icc a b) := by
  refine tendsto_nhds_unique_of_eventuallyEq (D.projection_limit E x x ha hb 0)
    (integral_box _ _ _ 0 (D.atom_zero E x ha) (D.atom_zero E x hb)) ?_
  exact .of_forall fun n => (D.eval_unit x (box_continuous _ _ _ _)).symm

theorem projection_bound : |D.projection a b x y| ≤ 1 := by
  refine le_of_tendsto (D.projection_limit E x y ha hb 0).abs (.of_forall fun n => ?_)
  let f := box a b 0 n
  apply (Complex.abs_re_le_norm _).trans
  have q : ‖cfc f D.A‖ ≤ 1 := norm_cfc_le zero_le_one (fun t _ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (bounded _ _ _ _ t).1]
    exact (bounded _ _ _ _ t).2)
  apply (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ _).trans
  have r := (cfc f D.A).le_opNorm (unitVector y)
  rw [unitVector,lp.norm_single (by norm_num),norm_one,mul_one] at r
  exact r.trans q

end TypedTree
end GaussianWave

end

/-! # Finite projections and comparison with the tree at continuity endpoints -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open IntervalApprox

namespace Eigenbasis
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.IsHermitian) (i j : ι) (s : ℝ)

def quadratic (f : ℝ → ℝ) :=
  apply h f i i + 2*s*apply h f i j + s^2*apply h f j j

theorem quadratic_sum (f : ℝ → ℝ) :
    quadratic h i j s f =
    ∑ k, ((h.eigenvectorUnitary : Matrix ι ι ℝ) i k +
       s*(h.eigenvectorUnitary : Matrix ι ι ℝ) j k)^2 * f (h.eigenvalues k) := by
  simp only [quadratic,entry_eq,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem quadratic_le {f g : ℝ → ℝ} (p : ∀ t, f t ≤ g t) :
    quadratic h i j s f ≤ quadratic h i j s g := by
  rw [quadratic_sum,quadratic_sum]
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (p _) (sq_nonneg _))

theorem recover (f : ℝ → ℝ) :
    (quadratic h i j 1 f - quadratic h i j (-1) f) / 4 = apply h f i j := by
  unfold quadratic
  ring

def band (a b : ℝ) := apply h (mask a b)

theorem band_bound (a b : ℝ) : |band h a b i j| ≤ 1 :=
  entry_bound h _ zero_le_one (fun k => by
    rw [abs_of_nonneg (mask_bounds _ _ _).1]
    exact (mask_bounds _ _ _).2) _ _

theorem band_symm (a b : ℝ) : (band h a b)ᵀ = band h a b := by
  ext x y
  rw [transpose_apply,band,entry_eq,entry_eq]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem band_idem (a b : ℝ) : band h a b * band h a b = band h a b := by
  unfold band
  rw [times]
  congr 1
  ext x
  unfold mask
  split <;> simp

end Eigenbasis

namespace Types.Parts
open TypedTree Eigenbasis
variable (D : TypedTree B V) (E : Expanding B) (x y : V) {s : ℝ} (hs : s = 1 ∨ s = -1)

include hs in
theorem local_quadratic {f : ℝ → ℝ} (c : Continuous f) {ε : ℝ} (e : 0 < ε) :
    ∃ m : ℕ, ∀ (P : B.Parts) (Q : Pairing P.Port) (L : P.Cover D Q),
      ¬P.numbering.Bad Q (L.map x) m → ¬P.numbering.Bad Q (L.map y) m →
      |quadratic (P.hermitian Q) (L.map x) (L.map y) s f -
        ∫ t, f t ∂D.spectralMeasure (ray x y s)| < ε := by
  have t : 0 < ε/4 := by positivity
  obtain ⟨i,u⟩ := local_continuous D x x c t
  obtain ⟨j,v⟩ := local_continuous D x y c t
  obtain ⟨k,w⟩ := local_continuous D y y c t
  refine ⟨i+j+k,fun P Q L p q => ?_⟩
  have r := abs_lt.mp (u P Q L (fun h => p (P.bad_mono _ _ (by omega) h)))
  have a := abs_lt.mp (v P Q L (fun h => q (P.bad_mono _ _ (by omega) h)))
  have b := abs_lt.mp (w P Q L (fun h => q (P.bad_mono _ _ (by omega) h)))
  rw [D.eval_ray _ _ _ c,quadratic,abs_lt]
  rcases hs with rfl|rfl <;> constructor <;> linarith

variable {a b : ℝ} (ha : D.traceMass E {a} = 0) (hb : D.traceMass E {b} = 0)
include E ha hb

include hs in
theorem local_ray {ε : ℝ} (e : 0 < ε) :
    ∃ m : ℕ, ∀ (P : B.Parts) (Q : Pairing P.Port) (L : P.Cover D Q),
      ¬P.numbering.Bad Q (L.map x) m → ¬P.numbering.Bad Q (L.map y) m →
      |quadratic (P.hermitian Q) (L.map x) (L.map y) s (mask a b) -
        (D.spectralMeasure (ray x y s)).real (Icc a b)| < ε := by
  have u (c : ℝ) := Metric.tendsto_nhds.mp (integral_box _ a b c
    (D.ray_atom E x y s ha) (D.ray_atom E x y s hb)) _ (half_pos e)
  obtain ⟨n,l,r⟩ := ((u 0).and (u 1)).exists
  rw [Real.dist_eq,abs_lt] at l r
  obtain ⟨i,v⟩ := local_quadratic D x y hs (box_continuous a b 0 n) (half_pos e)
  obtain ⟨j,w⟩ := local_quadratic D x y hs (box_continuous a b 1 n) (half_pos e)
  refine ⟨i+j,fun P Q L p q => ?_⟩
  have low := (abs_lt.mp (v P Q L (fun h => p (P.bad_mono _ _ (by omega) h))
    (fun h => q (P.bad_mono _ _ (by omega) h)))).1
  have high := (abs_lt.mp (w P Q L (fun h => p (P.bad_mono _ _ (by omega) h))
    (fun h => q (P.bad_mono _ _ (by omega) h)))).2
  have d := quadratic_le (P.hermitian Q) (L.map x) (L.map y) s
    (fun z => (sandwich a b n z).1)
  have f := quadratic_le (P.hermitian Q) (L.map x) (L.map y) s
    (fun z => (sandwich a b n z).2)
  rw [abs_lt]
  constructor <;> linarith

theorem local_projection {ε : ℝ} (e : 0 < ε) :
    ∃ m : ℕ, ∀ (P : B.Parts) (Q : Pairing P.Port) (L : P.Cover D Q),
      ¬P.numbering.Bad Q (L.map x) m → ¬P.numbering.Bad Q (L.map y) m →
      |band (P.hermitian Q) a b (L.map x) (L.map y) - D.projection a b x y| < ε := by
  obtain ⟨i,v⟩ := local_ray D E x y (Or.inl rfl : (1:ℝ) = 1 ∨ _ ) ha hb e
  obtain ⟨j,w⟩ := local_ray D E x y (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1) ha hb e
  refine ⟨i+j,fun P Q L p q => ?_⟩
  have l := abs_lt.mp (v P Q L (fun h => p (P.bad_mono _ _ (by omega) h))
    (fun h => q (P.bad_mono _ _ (by omega) h)))
  have r := abs_lt.mp (w P Q L (fun h => p (P.bad_mono _ _ (by omega) h))
    (fun h => q (P.bad_mono _ _ (by omega) h)))
  rw [band,← recover,projection,abs_lt]
  constructor <;> linarith

end Types.Parts
end GaussianWave

end

/-! # Rank convergence for closed intervals and every eigenbasis -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open IntervalApprox

namespace Counting

theorem Law.prob_two {Ω : Type} [Fintype Ω] (P : Law Ω) (p q r : Ω → Prop)
    (h : ∀ i, p i → q i ∨ r i) : P.prob p ≤ P.prob q + P.prob r := by
  rw [Law.prob,Law.prob,Law.prob,← Law.mean_add]
  apply Law.mono
  intro i
  split_ifs <;> norm_num
  all_goals grind

theorem InProb.both {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {P : ∀ n, Law (Ω n)}
    {A F : Type} [TopologicalSpace A] [TopologicalSpace F]
    {X : ∀ n, Ω n → A} {Y : ∀ n, Ω n → F} {x : A} {y : F}
    (u : InProb P X x) (v : InProb P Y y) :
    InProb P (fun n i => (X n i,Y n i)) (x,y) := by
  intro W w
  obtain ⟨S,p,T,q,e⟩ := mem_nhds_prod_iff.mp w
  have b := (u S p).add (v T q)
  rw [add_zero] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
    (fun _ => Law.prob_nonneg _ _)
  exact fun n => Law.prob_two _ _ _ _ fun i h => or_iff_not_imp_left.mpr fun k l =>
    h (e ⟨not_not.mp k,l⟩)

end Counting
namespace Types.Parts

variable (D : TypedTree B V) (E : Expanding B) (Z : ℕ → B.Parts)
    (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (P : B.Parts) (g : Shuffle P.color)

def fraction (a b : ℝ) := P.spectralAverage g (mask a b)

theorem fraction_rank (u : P.Modes g) (l h : ℝ) :
    P.fraction g (l-h) (l+h) = P.rankShare g u l h := by
  rw [fraction,← P.mode_mean g u,rankShare,Law.prob]
  apply congrArg P.roots.mean
  funext i
  have e : u.energy i ∈ Icc (l-h) (l+h) ↔ P.inWindow g u l h i := by
    rw [inWindow,Real.dist_eq,abs_le,mem_Icc]
    constructor <;> intro r <;> constructor <;> linarith
  simp [mask,e]

theorem fraction_count (a b : ℝ) :
    P.fraction g a b =
      ((Finset.univ.filter (fun i => P.eigen (P.draw g) i ∈ Icc a b)).card : ℝ) / P.N := by
  rw [fraction,spectralAverage,roots,Law.mean_uniform,P.sites]
  simp only [mask,Finset.sum_boole]

def proj (a b : ℝ) := Eigenbasis.band (P.hermitian (P.draw g)) a b

variable {a b : ℝ} (ha : D.traceMass E {a} = 0) (hb : D.traceMass E {b} = 0)
include ha hb

theorem trace_limits (c : ℝ) : Tendsto (fun n => D.spectralValue E (box a b c n))
    atTop (𝓝 (D.traceMass E (Icc a b))) := by
  unfold TypedTree.traceMass
  refine (tendsto_finset_sum Finset.univ fun i _ =>
    (integral_box _ a b c (D.atom_zero E (D.root E i) ha)
      (D.atom_zero E (D.root E i) hb)).const_mul (B.w i)).congr fun n => ?_
  simp_rw [D.eval_unit _ (box_continuous _ _ _ _)]
  rfl

/-- At continuity endpoints, two continuous tests bound the interval mass.
This step applies to any graph law with convergence for continuous tests. -/
theorem fraction_limit_of_spectral (U : ∀ n, Law (Shuffle (Z n).color))
    (spec : ∀ f : ℝ → ℝ, Continuous f →
      InProb U (fun n g => (Z n).spectralAverage g f) (D.spectralValue E f)) :
    InProb U (fun n g => (Z n).fraction g a b) (D.traceMass E (Icc a b)) := by
  intro W w
  obtain ⟨ε,p,e⟩ := Metric.mem_nhds_iff.mp w
  have t (c : ℝ) := Metric.tendsto_nhds.mp (trace_limits D E ha hb c) _ (half_pos p)
  obtain ⟨k,l,r⟩ := ((t 0).and (t 1)).exists
  rw [Real.dist_eq,abs_lt] at l r
  have u (c : ℝ) := spec _ (box_continuous a b c k) _
    (Metric.ball_mem_nhds _ (half_pos p))
  have q := (u 0).add (u 1)
  rw [add_zero] at q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q
    (fun _ => Law.prob_nonneg _ _)
  intro n
  apply Law.prob_two
  intro g m
  by_contra! z
  apply m
  apply e
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  simp only [Metric.mem_ball,Real.dist_eq,abs_lt] at z
  have lo : (Z n).spectralAverage g (box a b 0 k) ≤ (Z n).fraction g a b :=
    (Z n).roots.mono (fun i => (sandwich a b k _).1)
  have hi : (Z n).fraction g a b ≤ (Z n).spectralAverage g (box a b 1 k) :=
    (Z n).roots.mono (fun i => (sandwich a b k _).2)
  constructor <;> linarith

include grow in
theorem fraction_limit :
    InProb (lawOfGraphs Z) (fun n g => (Z n).fraction g a b) (D.traceMass E (Icc a b)) :=
  fraction_limit_of_spectral D E Z ha hb (lawOfGraphs Z) (spectral_in_probability D E Z grow)

end Types.Parts
end GaussianWave

end

/-! # Projected entries under a sampled typed cover -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Sampling Region IntervalApprox
namespace Types.Parts

variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts) (i : I)

/-- Uniform type root and random local orders as used by the empirical profile.
The original graph is kept fixed, even when several sites have the same image. -/
def observationRows : Rows P D (D.root E i) (B.w i)⁻¹ where
  R := Fin (P.n i) × P.Orders
  law := Law.uniform (P.samples_pos i)
  lift g z := markedCover g (P.chart D ⟨i,z.1⟩ (D.root_type E i)) (fun _ => z.2)
  root g f h := by
    rw [LawUniform_prod (P.root_pos i) P.orders_pos]
    simp_rw [marked_root]
    exact (Law.avg_const _ _).le.trans (P.type_bound i f h)

theorem observation_sample (k : ℕ) (g : Shuffle P.color) (f : P.Site → ℝ)
    (z : Fin (P.n i) × P.Orders) :
    P.sampleBall D E k i g f z =
      f ∘ (P.observationRows D E i).site g z ∘ orderOfSet (region D E k i) := by
  funext j
  exact congrArg f (constant_map g D E i z.1 z.2 k
    ((equivFin (region D E k i)).symm j).property).symm

namespace Rows
variable {D} {x : V} {C : ℝ}
    (Z : ℕ → B.Parts) (T : ∀ n, Rows (Z n) D x C)
    (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (h : 0 ≤ C) {a b : ℝ} (ha : D.traceMass E {a} = 0) (hb : D.traceMass E {b} = 0)
    (y z : V)

include grow h ha hb

theorem projection_entry :
    InProb (singleDraw Z T) (fun n p =>
      (Z n).proj p.1 a b ((T n).site p.1 p.2 y) ((T n).site p.1 p.2 z))
        (D.projection a b y z) := by
  intro W w
  obtain ⟨ε,d,u⟩ := Metric.mem_nhds_iff.mp w
  obtain ⟨m,e⟩ := local_projection D E y z ha hb d
  have q := (mean_local Z grow m).const_mul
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
    InProb (lawOfGraphs Z) (fun n g =>
      (T n).law.mean (fun r =>
        |(Z n).proj g a b ((T n).site g r y) ((T n).site g r z) - D.projection a b y z|)) 0 := by
  have q := (projection_entry E Z T grow h ha hb y z).average
    (fun v => |v-D.projection a b y z|) (by fun_prop) (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    (by fun_prop) (fun _ _ => abs_le.mp (Eigenbasis.band_bound _ _ _ _ _))
  simp only [singleDraw,Law.joint_mean,sub_self,abs_zero] at q
  exact inProb_of_mean_zero (fun _ _ => Law.mean_nonneg _ fun _ => abs_nonneg _) q

theorem projection_mean :
    InProb (lawOfGraphs Z) (fun n g =>
      (T n).law.mean (fun r =>
        (Z n).proj g a b ((T n).site g r y) ((T n).site g r z))) (D.projection a b y z) := by
  refine (projection_mean_error E Z T grow h ha hb y z).pull ?_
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
    InProb (lawOfGraphs Z) (fun n g =>
      (T n).law.mean (fun r =>
        (Z n).proj g a b ((T n).site g r y) ((T n).site g r z)) / (Z n).fraction g a b)
      (D.projection a b y z / D.traceMass E (Icc a b)) :=
  ((projection_mean E Z T grow h ha hb y z).both (fraction_limit D E Z grow ha hb)).comp
    (f := fun u => u.1/u.2) (continuousAt_fst.div continuousAt_snd p.ne')

end Rows
end Types.Parts
end GaussianWave

end

/-! # Density and ratio limits at regular energies, including moving centers -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace TypedTree
open Real IntervalApprox CavitySystem Types.Parts

variable (D : TypedTree B V) (E : Expanding B) {l : ℝ} (r : D.IsRegular l) (x y : V)

theorem poisson_ray (s : ℝ) (z : ℂ) (p : z ∈ upper) :
    poisson (D.spectralMeasure (ray x y s)) z.im z.re =
      (D.column univ z x x).im + 2*s*(D.column univ z x y).im + s^2*(D.column univ z y y).im := by
  have h : 0 < z.im := p
  have e : spectralPoint z.re z.im = z := Complex.re_add_im _
  have q : pKernel z.im z.re = fun t => window z.re z.im t / z.im := by
    funext t
    rw [pKernel,window]
    have u : 0 < (t-z.re)^2 + z.im^2 := by positivity
    field_simp
  rw [poisson,q,integral_div,D.eval_ray _ _ _ (continuous_window z.re h)]
  simp only [D.window_full z.re h,noiseK,imEntry,e]
  field_simp

include E r

theorem im_boundary :
    Tendsto (fun z : ℂ => (D.column univ z x y).im) (𝓝[upper] (l:ℂ))
      (𝓝 (D.covariance l x y)) := by
  have c := Complex.continuous_im.continuousAt.tendsto.comp (D.joint_green E r x y)
  rw [covariance,show limUnder (𝓝[>] (0:ℝ)) (fun t => (D.column univ (spectralPoint l t) x y).im)
      = _ from (c.comp (vertical_upper l)).limUnder_eq]
  exact c

variable {α : Type} {F : Filter α} {u v : α → ℝ}
    (hu : Tendsto u F (𝓝 l)) (hv : Tendsto v F (𝓝 l))
    (p : ∀ᶠ n in F, u n < v n)

theorem near_atom (hu : Tendsto u F (𝓝 l)) :
    ∀ᶠ n in F, D.traceMass E {u n} = 0 := by
  filter_upwards [hu.eventually ((D.open_regular E).mem_nhds r)] with n q
  exact D.regular_atom E q

include hu hv p

theorem ray_density (s : ℝ) :
    Tendsto (fun n => π * (D.spectralMeasure (ray x y s)).real (Icc (u n) (v n)) / (v n-u n))
      F (𝓝 (D.covariance l x x + 2*s*D.covariance l x y + s^2*D.covariance l y y)) := by
  refine moving_density _ ?_ hu hv p
    ((D.near_atom E r hu).mono fun _ m => D.ray_atom E x y s m)
    ((D.near_atom E r hv).mono fun _ m => D.ray_atom E x y s m)
  refine (((D.im_boundary E r x x).add ((D.im_boundary E r x y).const_mul (2*s))).add
    ((D.im_boundary E r y y).const_mul (s^2))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z q
  exact (D.poisson_ray x y s z q).symm

theorem projection_density :
    Tendsto (fun n => π * D.projection (u n) (v n) x y / (v n-u n)) F
      (𝓝 (D.covariance l x y)) := by
  have m (s : ℝ) := D.ray_density E r x y hu hv p s
  have t := ((m 1).sub (m (-1))).div_const 4
  convert t using 2
  · rw [projection]
    ring
  ring

theorem trace_density :
    Tendsto (fun n => π * D.traceMass E (Icc (u n) (v n)) / (v n-u n)) F
      (𝓝 (normalizer D E l)) := by
  refine (tendsto_finset_sum Finset.univ (fun i _ => (D.projection_density E r
    (D.root E i) (D.root E i) hu hv p).const_mul (B.w i))).congr' ?_
  filter_upwards [D.near_atom E r hu, D.near_atom E r hv] with n ha hb
  rw [traceMass,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.projection_diag E _ ha hb]
  ring

theorem positive_trace :
    ∀ᶠ n in F, 0 < D.traceMass E (Icc (u n) (v n)) := by
  filter_upwards [p,(D.trace_density E r hu hv p).eventually
    (lt_mem_nhds (normalizer_pos D E r))] with n t g
  rw [lt_div_iff₀ (sub_pos.mpr t),zero_mul] at g
  exact pos_of_mul_pos_right g pi_pos.le

theorem projection_ratio :
    Tendsto (fun n => D.projection (u n) (v n) x y / D.traceMass E (Icc (u n) (v n))) F
      (𝓝 (D.covariance l x y / normalizer D E l)) := by
  refine ((D.projection_density E r x y hu hv p).div (D.trace_density E r hu hv p)
    (normalizer_pos D E r).ne').congr' ?_
  filter_upwards [p] with n e
  rw [Pi.div_apply,div_div_div_cancel_right₀ (sub_ne_zero.mpr e.ne'),mul_div_mul_left _ _ pi_ne_zero]

theorem local_ratio :
    Tendsto (fun n => D.projection (u n) (v n) x y /
      D.projection (u n) (v n) x x) F (𝓝 (D.covariance l x y / D.covariance l x x)) := by
  refine ((D.projection_density E r x y hu hv p).div (D.projection_density E r x x hu hv p)
    (StarKernel.positive (r.star_kernel E) E x).ne').congr' ?_
  filter_upwards [p] with n e
  rw [Pi.div_apply,div_div_div_cancel_right₀ (sub_ne_zero.mpr e.ne'),mul_div_mul_left _ _ pi_ne_zero]

end TypedTree
end GaussianWave

end
