import GaussianWave.BranchGeometry
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-!
# Regressions between branching vertices

Work with actual random variables and Gaussian laws on ℝ. At one end V is
a linear regression on U with independent Gaussian residual. At the other
end the same holds with the roles reversed. No mutual independence of the
two noises is assumed. The proof cancels the Gaussian characteristic
function before iterating the contraction.
-/

namespace GaussianWave

def scaledVar (c : ℝ) (b : ℝ≥0) : ℝ≥0 := ⟨c ^ 2, sq_nonneg _⟩ * b

@[simp] theorem scaledVar_val (c : ℝ) (b : ℝ≥0) :
    (scaledVar c b : ℝ) = c ^ 2 * (b : ℝ) := rfl

theorem continuous_char (μ : Measure ℝ) [IsFiniteMeasure μ] : Continuous (charFun μ) := by
  rw [show charFun μ = fun t : ℝ => ∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I) ∂μ from
    funext charFun_apply_real]
  apply continuous_of_dominated (bound := fun _ => 1)
  · intro t
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro t
    exact Eventually.of_forall fun x => by simp [Complex.norm_exp]
  · exact integrable_const _
  · exact Eventually.of_forall fun _ => by fun_prop

theorem char_gaussian_ne (b : ℝ≥0) (s : ℝ) : charFun (gaussianReal 0 b) s ≠ 0 := by
  rw [charFun_gaussianReal]
  exact Complex.exp_ne_zero _

/-- The reference Gaussian is fixed by the same regression kernel. -/
theorem char_gaussian_step {θ : ℝ} (ht : θ ^ 2 < 1) (b : ℝ≥0) (s : ℝ) :
    charFun (gaussianReal 0 b) s = charFun (gaussianReal 0 b) (θ*s) *
      charFun (gaussianReal 0 (scaledVar (Real.sqrt (1-θ^2)) b)) s := by
  have hvar : scaledVar θ b + scaledVar (Real.sqrt (1-θ^2)) b = b := by
    apply NNReal.eq
    rw [NNReal.coe_add, scaledVar_val, scaledVar_val, Real.sq_sqrt (sub_nonneg.mpr ht.le)]
    ring
  rw [← charFun_map_mul, gaussianReal_map_const_mul, ← charFun_conv,
    gaussianReal_conv_gaussianReal, mul_zero, zero_add]
  exact congrArg (fun v => charFun (gaussianReal 0 v) s) hvar.symm

theorem contraction_constant {f : ℝ → ℂ} (hf : ContinuousAt f 0)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (step : ∀ s, f s = f (c*s)) (s : ℝ) :
    f s = f 0 := by
  have it (n : ℕ) : f (c^n * s) = f s := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, ← step, ih]
  have hlim : Tendsto (fun n : ℕ => c^n * s) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').mul_const s
  have hh := hf.tendsto.comp hlim
  simp only [Function.comp_def, it] at hh
  exact tendsto_nhds_unique tendsto_const_nhds hh

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U V N M : Ω → ℝ} {θ : ℝ} {b c : ℝ≥0}

/-- Inputs supplied by the endpoint decompositions of Lemma 5.5. -/
structure Regression (μ : Measure Ω) (U V N : Ω → ℝ) (θ : ℝ) (b : ℝ≥0) : Prop where
  root : Measurable U
  noise : Measurable N
  square : MemLp U 2 μ
  centered : ∫ ω, U ω ∂μ = 0
  gaussian : μ.map N = gaussianReal 0 b
  independent : IndepFun U N μ
  equation : V =ᵐ[μ] fun ω => θ * U ω + Real.sqrt (1-θ^2) * N ω

namespace Regression
variable (R : Regression μ U V N θ b)
include R

omit [IsProbabilityMeasure μ] in
theorem noise_square : MemLp N 2 μ := by
  have h : MemLp id 2 (μ.map N) := by
    rw [R.gaussian]
    exact memLp_id_gaussianReal' _ (by norm_num)
  exact (memLp_map_measure_iff (continuous_id.aestronglyMeasurable) R.noise.aemeasurable).mp h

omit [IsProbabilityMeasure μ] in
theorem cross : (∫ ω, U ω * V ω ∂μ) = θ * Var[U; μ] := by
  have hind := R.independent.integral_mul_eq_mul_integral R.root.aestronglyMeasurable
    R.noise.aestronglyMeasurable
  rw [R.centered, zero_mul] at hind
  have hU : Integrable (fun ω => U ω ^ 2) μ := by
    simp only [sq]
    exact R.square.integrable_mul R.square
  have hUN : Integrable (fun ω => U ω * N ω) μ := R.square.integrable_mul R.noise_square
  calc
    _ = ∫ ω, θ * U ω ^ 2 + Real.sqrt (1-θ^2) * (U ω * N ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [R.equation] with ω hω
      rw [hω]
      ring
    _ = θ * Var[U; μ] := by
      change (∫ ω, (U * N) ω ∂μ) = 0 at hind
      simp only [Pi.mul_apply] at hind
      rw [integral_add (hU.const_mul _) (hUN.const_mul _), integral_const_mul, integral_const_mul,
        hind, mul_zero, add_zero, variance_of_integral_eq_zero R.root.aemeasurable R.centered]

omit [IsProbabilityMeasure μ] in
theorem var_eq (ht : θ ^ 2 < 1) : Var[V; μ] = θ ^ 2 * Var[U; μ] + (1-θ^2) * b := by
  let r := Real.sqrt (1-θ^2)
  have ind : IndepFun (fun ω => θ * U ω) (fun ω => r * N ω) μ :=
    R.independent.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hvar : Var[N; μ] = (b : ℝ) := by
    rw [← variance_id_map R.noise.aemeasurable, R.gaussian, variance_id_gaussianReal]
  exact (variance_congr R.equation).trans <| (ind.variance_add (R.square.const_mul θ)
    (R.noise_square.const_mul r)).trans (by
      rw [variance_mul, variance_mul, hvar, show r ^ 2 = 1-θ^2 from
        Real.sq_sqrt (sub_nonneg.mpr ht.le)])

theorem char_eq (s : ℝ) :
    charFun (μ.map V) s = charFun (μ.map U) (θ*s) *
      charFun (gaussianReal 0 (scaledVar (Real.sqrt (1-θ^2)) b)) s := by
  let r := Real.sqrt (1-θ^2)
  have ind : IndepFun (fun ω => θ * U ω) (fun ω => r * N ω) μ :=
    R.independent.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hm := ind.map_add_eq_map_conv_map (measurable_const.mul R.root)
    (measurable_const.mul R.noise)
  have hn : μ.map (fun ω => r * N ω) = gaussianReal 0 (scaledVar r b) := by
    rw [← show (fun x => r*x) ∘ N = (fun ω => r * N ω) from rfl,
      ← Measure.map_map (g := fun x => r*x) (by fun_prop) R.noise, R.gaussian,
      gaussianReal_map_const_mul, mul_zero]
    rfl
  have hu : μ.map (fun ω => θ * U ω) = (μ.map U).map (θ * ·) :=
    (Measure.map_map (measurable_const.mul measurable_id) R.root).symm
  rw [hu, hn] at hm
  rw [(Measure.map_congr R.equation).trans hm, charFun_conv, charFun_map_mul]

theorem ratio (ht : θ^2 < 1) (s : ℝ) :
    charFun (μ.map V) s / charFun (gaussianReal 0 b) s =
      charFun (μ.map U) (θ*s) / charFun (gaussianReal 0 b) (θ*s) := by
  rw [R.char_eq, char_gaussian_step ht b s, mul_div_mul_right _ _ (char_gaussian_ne _ _)]

omit [IsProbabilityMeasure μ] in
/-- The regressions agree in scale, including the zero-correlation case
when the endpoint variances agree. -/
theorem same_scale (L : Regression μ V U M θ c) (ht : θ^2 < 1)
    (hcase : θ ≠ 0 ∨ Var[U; μ] = Var[V; μ]) :
    Var[U; μ] = (b : ℝ) ∧ Var[V; μ] = (b : ℝ) ∧ c = b := by
  have eq : Var[U; μ] = Var[V; μ] := by
    rcases hcase with h | h
    · apply mul_left_cancel₀ h
      rw [← R.cross, ← L.cross]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    · exact h
  have hp := sub_pos.mpr ht
  have hu : Var[U; μ] = (b : ℝ) := by
    apply mul_left_cancel₀ hp.ne'
    have he := R.var_eq ht
    rw [← eq] at he
    linarith
  have hv : Var[V; μ] = (b : ℝ) := eq.symm.trans hu
  refine ⟨hu, hv, NNReal.eq ?_⟩
  apply mul_left_cancel₀ hp.ne'
  have he := L.var_eq ht
  rw [hu, hv] at he
  linarith

theorem root_gaussian (L : Regression μ V U M θ b) (ht : θ^2 < 1) :
    μ.map U = gaussianReal 0 b := by
  haveI : IsProbabilityMeasure (μ.map U) := Measure.isProbabilityMeasure_map R.root.aemeasurable
  let f := fun s => charFun (μ.map U) s / charFun (gaussianReal 0 b) s
  have hc : ContinuousAt f 0 :=
    (continuous_char _).continuousAt.div (continuous_char _).continuousAt (char_gaussian_ne _ _)
  have step (s : ℝ) : f s = f (θ^2*s) := by
    unfold f
    rw [L.ratio ht s, R.ratio ht (θ*s), sq, mul_assoc]
  have hf : f 0 = 1 := by simp [f, charFun_zero]
  apply Measure.ext_of_charFun
  funext s
  have he := (contraction_constant hc (sq_nonneg θ) ht step s).trans hf
  exact (div_eq_one_iff_eq (char_gaussian_ne _ _)).mp he

/-- The two regression equations force a common variance when the correlation
is nonzero or the root variances already agree. The noise at each endpoint
is independent of its own root label. -/
theorem two_roots (L : Regression μ V U M θ c) (hθ : |θ| < 1)
    (hcase : θ ≠ 0 ∨ Var[U; μ] = Var[V; μ]) :
    c = b ∧ Var[U; μ] = (b : ℝ) ∧ Var[V; μ] = (b : ℝ) ∧
      μ.map U = gaussianReal 0 b ∧ μ.map V = gaussianReal 0 b := by
  have ht := (sq_lt_one_iff_abs_lt_one θ).mpr hθ
  obtain ⟨hu, hv, hc⟩ := R.same_scale L ht hcase
  subst c
  exact ⟨rfl, hu, hv, R.root_gaussian L ht, L.root_gaussian R ht⟩

end Regression
end GaussianWave

end

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

/-!
# Translating the quadratic density

A transverse translation determines the moment generating function of
each perpendicular coordinate, even on an event determined by the root.
This supplies Gaussianity and independence without a formal change of
variables on a moving hyperplane.
-/

namespace GaussianWave

variable {d : ℕ}

def label (v : Vec d) (x : Vec d) : ℝ := v ⬝ᵥ x

theorem continuous_label (v : Vec d) : Continuous (label v) := by
  unfold label dotProduct
  fun_prop

variable {a b v : Vec d} {c : ℝ} {μ : Measure (Vec d)} {f : Vec d → ℝ}
    {s : Vec d → Vec d}

theorem PositiveDensity.integrate (D : PositiveDensity μ f s) (g : Vec d → ℝ) :
    (∫ x, g x ∂μ) = ∫ x, f x * g x := by
  rw [D.law, integral_withDensity_eq_integral_toReal_smul
    D.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (D.positive _).le, smul_eq_mul]

namespace TransverseQuadratic

variable (H : TransverseQuadratic a f b c) (D : PositiveDensity μ f s)

include H D

theorem translate (hv : a ⬝ᵥ v = 0) (t : ℝ) (g : Vec d → ℝ) :
    (∫ x, g x ∂μ) = Real.exp (t * (b ⬝ᵥ v) + c * (t^2 * (v ⬝ᵥ v) / 2)) *
      ∫ x, Real.exp (c * t * label v x) * g (x + t • v) ∂μ := by
  rw [D.integrate g, ← integral_add_right_eq_self (fun x => f x * g x) (t • v),
    D.integrate, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hf : f (x + t • v) = f x *
      (Real.exp (t * (b ⬝ᵥ v) + c * (t^2 * (v ⬝ᵥ v) / 2)) * Real.exp (c*t*label v x)) := by
    rw [← Real.exp_log (D.positive (x + t • v)), H _ _ hv, ← Real.exp_add,
      ← Real.exp_log (D.positive x)]
    simp only [Real.log_exp, ← Real.exp_add, label]
    congr 1
    ring
  dsimp only
  rw [hf]
  ring

/-- A is invariant under translations along v. -/
theorem restricted_mgf (hv : a ⬝ᵥ v = 0) (t : ℝ) {A : Set (Vec d)} (hA : MeasurableSet A)
    (hinv : ∀ x (r : ℝ), x + r • v ∈ A ↔ x ∈ A) :
    mgf (label v) (μ.restrict A) (c*t) =
      μ.real A * Real.exp (-(t * (b ⬝ᵥ v) + c * (t^2 * (v ⬝ᵥ v) / 2))) := by
  have hh := H.translate D hv t (A.indicator (fun _ => 1))
  have he : (fun x => Real.exp (c*t*label v x) * A.indicator (fun _ => (1:ℝ)) (x + t • v)) =
      A.indicator (fun x => Real.exp (c*t*label v x)) := by
    funext x
    by_cases hx : x ∈ A <;> simp [indicator, hinv, hx]
  rw [he, integral_indicator hA, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one] at hh
  rw [Real.exp_neg, hh, mgf]
  field_simp

variable [IsProbabilityMeasure μ]

theorem mgf_eq (hv : a ⬝ᵥ v = 0) (t : ℝ) :
    mgf (label v) μ (c*t) =
      Real.exp (-(t * (b ⬝ᵥ v) + c * (t^2 * (v ⬝ᵥ v) / 2))) := by
  simpa only [Measure.restrict_univ, measureReal_univ_eq_one, one_mul] using
    H.restricted_mgf D hv t MeasurableSet.univ (by simp)

/-- Integrability and centering force strict decay in every nonzero
transverse direction. This also rules out the constant-density case c = 0. -/
theorem negative (hv : a ⬝ᵥ v = 0) (hne : v ≠ 0)
    (hi : Integrable (label v) μ) (hm : ∫ x, label v x ∂μ = 0) : c < 0 := by
  have hbound (t : ℝ) : t * (b ⬝ᵥ v) + c * (t^2 * (v ⬝ᵥ v) / 2) ≤ 0 := by
    have hp : 0 < mgf (label v) μ (c*t) := (H.mgf_eq D hv t).symm ▸ Real.exp_pos _
    have he : Integrable (fun x => Real.exp (c*t*label v x)) μ := mgf_pos_iff.mp hp
    have hj : Integrable (fun x => c*t*label v x + 1) μ :=
      (hi.const_mul _).add (integrable_const _)
    have hg := integral_mono hj he (fun x => Real.add_one_le_exp _)
    rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, hm,
      mul_zero, zero_add, integral_const, measureReal_univ_eq_one, one_smul] at hg
    change 1 ≤ mgf (label v) μ (c*t) at hg
    rw [H.mgf_eq D hv, ← Real.exp_zero, Real.exp_le_exp] at hg
    linarith
  have hp := self_pos hne
  have h1 := hbound 1
  have h2 := hbound (-1)
  have hle : c ≤ 0 := nonpos_of_mul_nonpos_left (by linarith : c * (v ⬝ᵥ v) ≤ 0) hp
  refine lt_of_le_of_ne hle ?_
  intro hc
  have hb : b ⬝ᵥ v = 0 := by rw [hc] at h1 h2; linarith
  have hh := H.translate D hv 1 (label v)
  have he : (fun x => label v (x + v)) = fun x => label v x + v ⬝ᵥ v :=
    funext fun x => dotProduct_add _ _ _
  simp only [hc, hb, zero_mul, mul_zero, zero_add, Real.exp_zero, one_mul, one_smul] at hh
  rw [he, integral_add hi (integrable_const _), integral_const,
    measureReal_univ_eq_one, one_smul] at hh
  linarith

end TransverseQuadratic
end GaussianWave

end

/-!
# The transverse Gaussian and its independence from the root

The real scalar projections determine Gaussianity. We compare the moment
generating functions on restrictions to every root event. This proves
independence of each projected variable, sufficient for the regressions,
and a later lemma upgrades it to independence of the entire vector.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

variable {d : ℕ}

/-- Finite-measure uniqueness when the moment generating function has
Gaussian shape. The proof uses analytic continuation as provided by mathlib. -/
theorem law_of_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hx : Measurable X) {m : ℝ} {v : ℝ≥0}
    (h : ∀ t, mgf X μ t = μ.real univ * Real.exp (m*t + v*t^2/2)) :
    μ.map X = μ univ • gaussianReal m v := by
  by_cases hμ : μ = 0
  · simp [hμ]
  haveI : NeZero μ := ⟨hμ⟩
  let ν := μ univ • gaussianReal m v
  have hu : ν univ = μ univ := by simp [ν]
  haveI : IsFiniteMeasure ν := ⟨hu ▸ measure_lt_top μ univ⟩
  have hne : μ = 0 ↔ ν = 0 := by
    constructor
    · exact fun h0 => (hμ h0).elim
    · intro h0
      exact Measure.measure_univ_eq_zero.mp (by rw [← hu, h0]; rfl)
  have hm : mgf X μ = mgf id ν := by
    funext t
    rw [h]
    have hν : mgf id ν t = μ.real univ * mgf id (gaussianReal m v) t := by
      rw [mgf, mgf, integral_smul_measure]
      rfl
    rw [hν, mgf_id_gaussianReal]
  have hall : integrableExpSet X μ = univ := by
    apply Set.eq_univ_of_forall
    intro t
    apply mgf_pos_iff.mp
    rw [h]
    exact mul_pos (ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp hμ)
      (measure_ne_top _ _)) (Real.exp_pos _)
  have he : complexMGF X μ = complexMGF id ν := by
    funext z
    exact eqOn_complexMGF_of_mgf' hm hne (show z.re ∈ interior (integrableExpSet X μ) by
      rw [hall, interior_univ]; trivial)
  simpa only [Measure.map_id] using Measure.ext_of_complexMGF_eq hx.aemeasurable aemeasurable_id he

variable {a b v : Vec d} {c : ℝ} {μ : Measure (Vec d)} {f : Vec d → ℝ}
    {s : Vec d → Vec d} [IsProbabilityMeasure μ]

def spread (r : ℝ≥0) (v : Vec d) : ℝ≥0 :=
  ⟨(r : ℝ) * (v ⬝ᵥ v), mul_nonneg r.coe_nonneg
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))⟩

@[simp] theorem spread_val (r : ℝ≥0) (v : Vec d) :
    (spread r v : ℝ) = (r : ℝ) * (v ⬝ᵥ v) := rfl

namespace TransverseQuadratic
variable (H : TransverseQuadratic a f b c) (D : PositiveDensity μ f s)
include H D

theorem restricted_law (hc : c < 0) (hv : a ⬝ᵥ v = 0)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hinv : ∀ x (t : ℝ), x + t • v ∈ A ↔ x ∈ A) :
    (μ.restrict A).map (label v) = μ A • gaussianReal (-(b ⬝ᵥ v) / c)
      (spread ⟨(-c)⁻¹, (inv_pos.mpr (neg_pos.mpr hc)).le⟩ v) := by
  have hh : (μ.restrict A) univ = μ A := by simp
  rw [← hh]
  apply law_of_mgf (continuous_label _).measurable
  intro t
  rw [measureReal_def, hh, ← measureReal_def]
  have he := H.restricted_mgf D hv (t / c) hA hinv
  rw [mul_div_cancel₀ _ hc.ne] at he
  rw [he, spread_val, NNReal.coe_mk]
  congr 2
  field_simp
  ring

theorem marginal (hc : c < 0) (hv : a ⬝ᵥ v = 0) :
    μ.map (label v) = gaussianReal (-(b ⬝ᵥ v) / c)
      (spread ⟨(-c)⁻¹, (inv_pos.mpr (neg_pos.mpr hc)).le⟩ v) := by
  simpa using H.restricted_law D hc hv MeasurableSet.univ (by simp)

theorem independent (hc : c < 0) (hv : a ⬝ᵥ v = 0) :
    IndepFun (label a) (label v) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hinv : ∀ x (t : ℝ), x + t • v ∈ label a ⁻¹' A ↔ x ∈ label a ⁻¹' A := by
    intro x t
    simp only [mem_preimage, label, dotProduct_add, dotProduct_smul, hv, smul_zero, add_zero]
  have hm := H.restricted_law D hc hv ((continuous_label a).measurable hA) hinv
  rw [← H.marginal D hc hv] at hm
  have e := congrArg (fun ν : Measure ℝ => ν B) hm
  simp only [Measure.map_apply (continuous_label v).measurable hB,
    Measure.restrict_apply ((continuous_label v).measurable hB), Measure.smul_apply,
    smul_eq_mul] at e
  rw [inter_comm]
  exact e

end TransverseQuadratic

end GaussianWave

end

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

/-!
# Lemma 5.5: the entire transverse vector

The complement is represented intrinsically as the image of perpendicular
projection inside the original star. Thus its law is singular in the ambient
space. Its covariance on the perpendicular directions is exactly b times
the identity, and the product assertion is genuine mathlib independence.
-/

namespace GaussianWave

variable {d : ℕ}

theorem dual_label (L : StrongDual ℝ (Vec d)) : ∃ v : Vec d, ⇑L = label v := by
  refine ⟨fun i => L (Pi.single i 1), ?_⟩
  funext x
  have hx : ∑ i, x i • (Pi.single i (1:ℝ) : Vec d) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    L x = L (∑ i, x i • (Pi.single i (1:ℝ) : Vec d)) := congrArg L hx.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, label, dotProduct, mul_comm]

theorem ext_labels {μ ν : Measure (Vec d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v, μ.map (label v) = ν.map (label v)) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨v, hv⟩ := dual_label L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hv, h]

theorem gaussian_of_labels {μ : Measure (Vec d)}
    (h : ∀ v, ∃ r : ℝ≥0, μ.map (label v) = gaussianReal 0 r) : IsGaussian μ := by
  constructor
  intro L
  obtain ⟨v, hv⟩ := dual_label L
  obtain ⟨r, hr⟩ := h v
  have hL : μ.map L = gaussianReal 0 r := by rw [hv, hr]
  have hmean : (∫ x, L x ∂μ) = 0 := by
    rw [← integral_map_of_stronglyMeasurable (f := fun z : ℝ => z) L.continuous.measurable stronglyMeasurable_id, hL]
    exact integral_id_gaussianReal
  rw [hmean, ← variance_id_map L.continuous.measurable.aemeasurable, hL,
    variance_id_gaussianReal, Real.toNNReal_coe]

theorem independent_of_labels {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {Y : Ω → Vec d}
    (hy : Measurable Y) (h : ∀ v, IndepFun X (label v ∘ Y) μ) : IndepFun X Y μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  let R := X ⁻¹' A
  haveI : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map hy.aemeasurable
  haveI : IsFiniteMeasure (μ R • μ.map Y) := by
    constructor
    simp [measure_lt_top]
  have hm : (μ.restrict R).map Y = μ R • μ.map Y := by
    apply ext_labels
    intro v
    have hv := (continuous_label v).measurable
    rw [Measure.map_smul, Measure.map_map hv hy, Measure.map_map hv hy]
    ext C hC
    have hc := hv.comp hy
    rw [Measure.map_apply hc hC, Measure.restrict_apply (hc hC), inter_comm,
      Measure.smul_apply, Measure.map_apply hc hC, smul_eq_mul]
    exact indepFun_iff_measure_inter_preimage_eq_mul.mp (h v) A C hA hC
  have e := congrArg (fun ν : Measure (Vec d) => ν B) hm
  simp only [Measure.map_apply hy hB, Measure.restrict_apply (hy hB), Measure.smul_apply,
    smul_eq_mul] at e
  rw [inter_comm]
  exact e

theorem continuous_perp (a : Vec d) : Continuous (perp a) := by
  unfold perp coeff dotProduct
  exact continuous_id.sub (((continuous_label a).div_const _).smul continuous_const)

theorem label_perp (a v : Vec d) : label v ∘ perp a = label (perp a v) := by
  funext x
  simp only [Function.comp_apply, label, perp, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, coeff, dotProduct_comm v a]
  ring

/-- Centered with integrable projections. -/
structure Centered (μ : Measure (Vec d)) : Prop where
  integrable : ∀ v, Integrable (label v) μ
  mean : ∀ v, ∫ z, label v z ∂μ = 0

/-- Characterization of the standardized covariance I by its quadratic form. -/
def IdentityCov (μ : Measure (Vec d)) := ∀ v, Var[label v; μ] = v ⬝ᵥ v

/-- All standardized linear projections have their centered, isotropic law. -/
def Spherical (μ : Measure (Vec d)) (r : ℝ≥0) :=
  ∀ v, μ.map (label v) = gaussianReal 0 (spread r v)

theorem Spherical.gaussian {μ : Measure (Vec d)} {r : ℝ≥0}
    (h : Spherical μ r) : IsGaussian μ :=
  gaussian_of_labels (fun v => ⟨spread r v, h v⟩)

/-- Distributional conclusion at a branching vertex. The root is carried
by label a. The projected vector lives in the d−1 dimensional complement. -/
structure BranchLaw (a : Vec d) (μ : Measure (Vec d)) (r : ℝ≥0) : Prop where
  root_ne : a ≠ 0
  scale_pos : 0 < r
  orthogonal : ∀ v, a ⬝ᵥ v = 0 → μ.map (label v) = gaussianReal 0 (spread r v)
  indep : IndepFun (label a) (perp a) μ

namespace BranchLaw
variable {a : Vec d} {μ : Measure (Vec d)} {r : ℝ≥0} (L : BranchLaw a μ r)

include L

theorem perp_proj (v : Vec d) :
    (μ.map (perp a)).map (label v) = gaussianReal 0 (spread r (perp a v)) := by
  rw [Measure.map_map (continuous_label _).measurable (continuous_perp _).measurable, label_perp]
  exact L.orthogonal _ (orth_perp L.root_ne _)

theorem gaussian_complement : IsGaussian (μ.map (perp a)) :=
  gaussian_of_labels (fun v => ⟨_, L.perp_proj v⟩)

theorem variance {v : Vec d} (h : a ⬝ᵥ v = 0) : Var[label v; μ] = (r : ℝ) * (v ⬝ᵥ v) := by
  rw [← variance_id_map (continuous_label v).measurable.aemeasurable, L.orthogonal _ h,
    variance_id_gaussianReal, spread_val]

theorem variance_one (cov : IdentityCov μ) {v : Vec d} (hv : a ⬝ᵥ v = 0) (hne : v ≠ 0) :
    r = 1 := by
  apply NNReal.eq
  apply mul_right_cancel₀ (self_pos hne).ne'
  rw [← L.variance hv, cov, NNReal.coe_one, one_mul]

end BranchLaw

/-- Lemma 5.5 in standardized coordinates. All assumptions refer to one star.
No assumption of identity covariance is used to obtain the product law. -/
theorem branching_star {S : Star d} (hd : 3 ≤ d)
    {μ : Measure (Vec d)} [IsProbabilityMeasure μ] {f : Vec d → ℝ} {s : Vec d → Vec d}
    (D : PositiveDensity μ f s) (sm : SmoothLog f) (mean : Centered μ)
    (fac : ∀ i, ∃ g, Factors (S.J i) f g) :
    ∃ r : ℝ≥0, BranchLaw S.a μ r ∧ IsGaussian (μ.map (perp S.a)) ∧
      (IdentityCov μ → r = 1) := by
  have P := preserves_of_factors D fac
  obtain ⟨c, H⟩ := P.quadratic D sm hd
  let i : Fin d := ⟨0, by omega⟩
  have hc := H.negative D (S.r_orth i) (S.r_ne i) (mean.integrable _) (mean.mean _)
  let r : ℝ≥0 := ⟨(-c)⁻¹, (inv_pos.mpr (neg_pos.mpr hc)).le⟩
  have L : BranchLaw S.a μ r := by
    refine ⟨S.root_ne i, show (0:ℝ) < (-c)⁻¹ from inv_pos.mpr (neg_pos.mpr hc), ?_, ?_⟩
    · intro v hv
      have e := H.marginal D hc hv
      have he : -(s 0 ⬝ᵥ v) / c = 0 := by
        rw [← mean.mean v, ← integral_map_of_stronglyMeasurable (f := fun z : ℝ => z)
          (continuous_label v).measurable stronglyMeasurable_id, e]
        exact integral_id_gaussianReal.symm
      rw [he] at e
      exact e
    · apply independent_of_labels (continuous_perp _).measurable
      intro v
      rw [label_perp]
      exact H.independent D hc (orth_perp (S.root_ne i) _)
  exact ⟨r, L, L.gaussian_complement, fun h => L.variance_one h (S.r_orth i) (S.r_ne i)⟩

end GaussianWave

end

/-!
# Compatible pairs on possibly different standardized stars

A pair carries both its actual joint law and its wave Gram matrix.
They are separate pieces of data, since Section 6 reuses the argument
without assuming the covariance of the process equals that of the wave.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

variable {d e k : ℕ} {μ : Measure (Vec d)} {ν : Measure (Vec e)} {ρ : Measure (Vec k)}

def ordered (a b : Vec d) (x : Vec d) := (label a x, label b x)

def combine (p q : ℝ) (a b : Vec d) := p • a + q • b

theorem label_combine (p q : ℝ) (a b x : Vec d) :
    label (combine p q a b) x = p * label a x + q * label b x := by
  simp only [label, combine, add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem label_smul (p : ℝ) (a x : Vec d) : label (p • a) x = p * label a x := by
  rw [label, smul_dotProduct, smul_eq_mul, label]

structure PairLink (μ : Measure (Vec d)) (a b : Vec d) (ν : Measure (Vec e))
    (c f : Vec e) : Prop where
  law : IdentDistrib (ordered a b) (ordered c f) μ ν
  left : a ⬝ᵥ a = c ⬝ᵥ c
  cross : a ⬝ᵥ b = c ⬝ᵥ f
  right : b ⬝ᵥ b = f ⬝ᵥ f

namespace PairLink
variable {a b : Vec d} {c f : Vec e} {g h : Vec k} (L : PairLink μ a b ν c f)
include L

theorem symm : PairLink ν c f μ a b := ⟨L.law.symm, L.left.symm, L.cross.symm, L.right.symm⟩

theorem flip : PairLink μ b a ν f c := by
  refine ⟨L.law.comp (u := Prod.swap) (by fun_prop), L.right, ?_, L.left⟩
  rw [dotProduct_comm b a, dotProduct_comm f c, L.cross]

theorem trans (R : PairLink ν c f ρ g h) : PairLink μ a b ρ g h :=
  ⟨L.law.trans R.law, L.left.trans R.left, L.cross.trans R.cross, L.right.trans R.right⟩

theorem dot (p q r s : ℝ) :
    combine p q a b ⬝ᵥ combine r s a b = combine p q c f ⬝ᵥ combine r s c f := by
  simp only [combine, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm b a, dotProduct_comm f c, L.left, L.right, L.cross]

theorem change_pair (p q r s : ℝ) : PairLink μ (combine p q a b) (combine r s a b)
    ν (combine p q c f) (combine r s c f) := by
  refine ⟨?_, L.dot _ _ _ _, L.dot _ _ _ _, L.dot _ _ _ _⟩
  let M := fun x : ℝ × ℝ => (p * x.1 + q * x.2, r * x.1 + s * x.2)
  have he (a' b' : Vec d) : ordered (combine p q a' b') (combine r s a' b') =
      M ∘ ordered a' b' := by funext x; simp [ordered, M, label_combine]
  have he' (c' f' : Vec e) : ordered (combine p q c' f') (combine r s c' f') =
      M ∘ ordered c' f' := by funext x; simp [ordered, M, label_combine]
  rw [he, he']
  exact L.law.comp (by unfold M; fun_prop)

theorem rescale (p q : ℝ) : PairLink μ (p • a) (q • b) ν (p • c) (q • f) := by
  simpa [combine] using L.change_pair p 0 0 q

theorem law_left : IdentDistrib (label a) (label c) μ ν := L.law.comp measurable_fst

theorem transfer {r : ℝ≥0} (hs : Spherical μ r) (p q : ℝ) :
    ν.map (label (combine p q c f)) = gaussianReal 0 (spread r (combine p q c f)) := by
  have m := (L.change_pair p q p q).law_left.map_eq
  rw [← m, hs]
  congr 1
  exact NNReal.eq (by rw [spread_val, spread_val, L.dot])

end PairLink

theorem BranchLaw.indep_label {a : Vec d} {r : ℝ≥0} (L : BranchLaw a μ r)
    {v : Vec d} (hv : a ⬝ᵥ v = 0) : IndepFun (label a) (label v) μ := by
  have h := L.indep.comp measurable_id (continuous_label v).measurable
  have he : perp a v = v := by rw [perp, coeff, hv, zero_div, zero_smul, sub_zero]
  rw [label_perp, he] at h
  exact h

theorem spread_decomp (a v : Vec d) (ha : a ≠ 0) (r : ℝ≥0) :
    scaledVar (coeff a v) (spread r a) + spread r (perp a v) = spread r v := by
  apply NNReal.eq
  rw [NNReal.coe_add, scaledVar_val, spread_val, spread_val, spread_val, perp_dot_perp ha, coeff]
  have hp := self_pos ha
  field_simp
  ring

/-- Once the root has the right Gaussian law the whole star is spherical. -/
theorem BranchLaw.of_root {a : Vec d} {r : ℝ≥0} (L : BranchLaw a μ r)
    (h : μ.map (label a) = gaussianReal 0 (spread r a)) : Spherical μ r := by
  intro v
  let p := coeff a v
  have hv := orth_perp L.root_ne v
  have hi : IndepFun (fun z => p * label a z) (label (perp a v)) μ :=
    (L.indep_label hv).comp (measurable_const.mul measurable_id) measurable_id
  have hm : μ.map (fun z => p * label a z) = gaussianReal 0 (scaledVar p (spread r a)) := by
    rw [← show (fun x : ℝ => p*x) ∘ label a = (fun z => p * label a z) from rfl,
      ← Measure.map_map (g := fun x : ℝ => p*x) (by fun_prop) (continuous_label a).measurable,
      h, gaussianReal_map_const_mul, mul_zero]
    rfl
  have he := gaussianReal_add_gaussianReal_of_indepFun hi hm (L.orthogonal _ hv)
  have hf : (fun z => p * label a z) + label (perp a v) = label v := by
    funext z
    simp only [Pi.add_apply, label, perp_dot, p]
    ring
  rw [hf, zero_add, spread_decomp a v L.root_ne] at he
  exact he

theorem BranchLaw.of_pair {a b : Vec d} {r r' : ℝ≥0} (L : BranchLaw a μ r')
    (hn : perp a b ≠ 0)
    (h : ∀ p q, μ.map (label (combine p q a b)) = gaussianReal 0 (spread r (combine p q a b))) :
    Spherical μ r := by
  have hv : μ.map (label (perp a b)) = gaussianReal 0 (spread r (perp a b)) := by
    simpa only [combine, neg_smul, one_smul, neg_add_eq_sub, perp] using h (-coeff a b) 1
  have hv' := L.variance (orth_perp L.root_ne b)
  rw [← variance_id_map (continuous_label _).measurable.aemeasurable, hv,
    variance_id_gaussianReal, spread_val] at hv'
  have hr := NNReal.eq (mul_right_cancel₀ (self_pos hn).ne' hv')
  subst r'
  apply L.of_root
  simpa [combine] using h 1 0

/-- In dimension two an edge spans the entire star. -/
theorem Star.of_pair_degree_two {S : Star d} (hd : d = 2) (i : Fin d)
    {r : ℝ≥0} (h : ∀ p q, μ.map (label (combine p q S.a (S.b i))) =
      gaussianReal 0 (spread r (combine p q S.a (S.b i)))) : Spherical μ r := by
  subst d
  have hp : (S.J i)ᵀ * S.J i = 1 := Matrix.mul_eq_one_comm.mp (S.coisometry i)
  intro v
  have hv := in_plane (z := v) (S.root_ne i) (S.r_ne i) (S.r_orth i) (by
    intro w ha hr
    have hw := S.ker_of_orth i ha hr
    have hw' := congrArg (fun u => (S.J i)ᵀ *ᵥ u) hw
    simp only [mulVec_mulVec, hp, one_mulVec, mulVec_zero] at hw'
    rw [hw', dotProduct_zero])
  let q := coeff (S.r i) (perp S.a v)
  have he : v = combine (coeff S.a v - q * coeff S.a (S.b i)) q S.a (S.b i) := by
    change v - coeff S.a v • S.a = q • (S.b i - coeff S.a (S.b i) • S.a) at hv
    refine (sub_eq_iff_eq_add.mp hv).trans ?_
    simp only [combine, smul_sub, smul_smul, sub_smul]
    abel
  exact he.symm ▸ h _ _

/-- Transfer from a spherical star to an adjacent star of arbitrary degree
at least two. This step never needs nonvanishing of a long-path coefficient. -/
theorem PairLink.propagate {a b : Vec d} {S : Star e} {i : Fin e}
    (L : PairLink μ a b ν S.a (S.b i)) (he : 2 ≤ e)
    (branch : 3 ≤ e → ∃ r, BranchLaw S.a ν r)
    {r : ℝ≥0} (hs : Spherical μ r) : Spherical ν r := by
  by_cases h : e = 2
  · exact Star.of_pair_degree_two (S := S) h i (L.transfer hs)
  obtain ⟨_, HB⟩ := branch (by omega)
  exact HB.of_pair (S.r_ne i) (L.transfer hs)

end GaussianWave

end

/-!
# From a nonsingular pair of endpoint labels to Gaussian stars

Both regressions are constructed from the standardized star geometry. A
pair link transports the reverse regression by equality in distribution.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped NNReal

variable {d e : ℕ} {a b : Vec d} {u v : Vec e}
    {μ : Measure (Vec d)} {ν : Measure (Vec e)} {r r' : ℝ≥0}

def unitLabel (a : Vec d) : Vec d := (Real.sqrt (a ⬝ᵥ a))⁻¹ • a
theorem unit_sq (ha : a ≠ 0) : unitLabel a ⬝ᵥ unitLabel a = 1 := by
  have hp := self_pos ha
  have hq := Real.sqrt_pos.mpr hp
  rw [unitLabel, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  exact (Real.sq_sqrt hp.le).symm

theorem perp_scale (a x : Vec d) {p : ℝ} (hp : p ≠ 0) : perp (p • a) x = perp a x := by
  by_cases ha : a = 0
  · simp [ha]
  have hx := self_pos ha
  rw [perp, perp, coeff, coeff, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_smul]
  congr 2
  field_simp

theorem BranchLaw.normalize (L : BranchLaw a μ r) : BranchLaw (unitLabel a) μ r := by
  have hp := (inv_pos.mpr (Real.sqrt_pos.mpr (self_pos L.root_ne))).ne'
  refine ⟨smul_ne_zero hp L.root_ne, L.scale_pos, ?_, ?_⟩
  · intro v hv
    rw [unitLabel, smul_dotProduct, smul_eq_mul] at hv
    exact L.orthogonal v ((mul_eq_zero.mp hv).resolve_left hp)
  · rw [unitLabel, perp_scale_fun]
    have h := L.indep.comp (measurable_const.mul measurable_id :
      Measurable (fun x : ℝ => (Real.sqrt (a ⬝ᵥ a))⁻¹ * x)) measurable_id
    rw [show label ((Real.sqrt (a ⬝ᵥ a))⁻¹ • a) =
      (fun x : ℝ => (Real.sqrt (a ⬝ᵥ a))⁻¹ * x) ∘ label a from funext (label_smul _ _)]
    exact h
  where
    perp_scale_fun : perp ((Real.sqrt (a ⬝ᵥ a))⁻¹ • a) = perp a :=
      funext fun x => perp_scale _ x (inv_pos.mpr (Real.sqrt_pos.mpr (self_pos L.root_ne))).ne'

theorem PairLink.normalized (L : PairLink μ a b ν u v) :
    PairLink μ (unitLabel a) (unitLabel b) ν (unitLabel u) (unitLabel v) := by
  unfold unitLabel
  rw [L.left, L.right]
  exact L.rescale _ _

theorem normalized_nonparallel (hn : ∀ t : ℝ, b ≠ t • a) :
    ∀ t : ℝ, unitLabel b ≠ t • unitLabel a := by
  have hb : b ≠ 0 := by simpa using hn 0
  intro t h
  have hp := (inv_pos.mpr (Real.sqrt_pos.mpr (self_pos hb))).ne'
  apply hn ((Real.sqrt (b ⬝ᵥ b))⁻¹⁻¹ * (t * (Real.sqrt (a ⬝ᵥ a))⁻¹))
  unfold unitLabel at h
  rw [← smul_smul, ← smul_smul, ← h, inv_smul_smul₀ hp]

theorem correlation_lt (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hn : ∀ t : ℝ, b ≠ t • a) : |a ⬝ᵥ b| < 1 := by
  have ha' : a ≠ 0 := by intro e; simp [e] at ha
  have hp := self_pos (show perp a b ≠ 0 from fun h => hn _ (sub_eq_zero.mp h))
  rw [perp_dot_perp ha', ha, hb, div_one] at hp
  rw [← sq_lt_one_iff_abs_lt_one, sq]
  linarith

def residualCoord (θ : ℝ) (p : ℝ × ℝ) := (p.2 - θ * p.1) / Real.sqrt (1-θ^2)

theorem BranchLaw.regression (L : BranchLaw a μ r) (C : Centered μ)
    (h₂ : MemLp (label a) 2 μ) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    {θ : ℝ} (he : a ⬝ᵥ b = θ) (ht : |θ| < 1) :
    Regression μ (label a) (label b) (residualCoord θ ∘ ordered a b) θ r := by
  let p := Real.sqrt (1-θ^2)
  have ht' := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one θ).mpr ht)
  have hp : 0 < p := Real.sqrt_pos.mpr ht'
  let w := p⁻¹ • perp a b
  have hw : a ⬝ᵥ w = 0 := by
    rw [show w = p⁻¹ • perp a b from rfl, dotProduct_smul, orth_perp L.root_ne, smul_zero]
  have hs : w ⬝ᵥ w = 1 := by
    have hpp : p^2 = 1-θ^2 := Real.sq_sqrt ht'.le
    unfold w
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      perp_dot_perp L.root_ne, ha, hb, he, div_one, ← sq, ← hpp]
    field_simp
  have hnoise : residualCoord θ ∘ ordered a b = label w := by
    funext z
    simp only [Function.comp_apply, residualCoord, ordered, label, w, smul_dotProduct,
      smul_eq_mul, perp_dot, coeff, he, ha, p, div_eq_mul_inv, inv_one, mul_one]
    ring
  refine ⟨(continuous_label a).measurable, ?_, h₂, C.mean _, ?_, ?_, ?_⟩
  · rw [hnoise]; exact (continuous_label _).measurable
  · rw [hnoise, L.orthogonal _ hw, show spread r w = r by
      apply NNReal.eq; rw [spread_val, hs, mul_one]]
  · rw [hnoise]
    exact L.indep_label hw
  · filter_upwards with z
    change label b z = θ * label a z + p * ((label b z - θ * label a z) / p)
    rw [mul_div_cancel₀ _ hp.ne']
    ring

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem PairLink.transport_regression (L : PairLink μ a b ν u v)
    {θ : ℝ} (ht : |θ| < 1)
    (R : Regression μ (label a) (label b) (residualCoord θ ∘ ordered a b) θ r) :
    Regression ν (label u) (label v) (residualCoord θ ∘ ordered u v) θ r := by
  have hm : Measurable (residualCoord θ) := by unfold residualCoord; fun_prop
  have hi := L.law.comp (u := fun p : ℝ × ℝ => (p.1, residualCoord θ p)) (by fun_prop)
  refine ⟨(continuous_label u).measurable, ?_, L.law_left.memLp_snd R.square,
    L.law_left.integral_eq.symm.trans R.centered,
    (L.law.comp hm).map_eq.symm.trans R.gaussian,
    indepFun_of_identDistrib_pair R.independent hi, ?_⟩
  · exact hm.comp ((continuous_label _).measurable.prodMk (continuous_label _).measurable)
  · filter_upwards with z
    simp only [Function.comp_apply, residualCoord, ordered]
    have hp := Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one θ).mpr ht))
    rw [mul_div_cancel₀ _ hp.ne']
    ring

/-- A nonsingular pair of endpoint labels gives two regressions. Nonzero wave
covariance or matching root variances then gives a common scale. -/
theorem PairLink.two_branches (L : PairLink μ a b ν u v)
    (A : BranchLaw a μ r) (B : BranchLaw v ν r') (C : Centered μ) (D : Centered ν)
    (h₂ : ∀ x, MemLp (label x) 2 μ) (h₂' : ∀ y, MemLp (label y) 2 ν)
    (hn : ∀ p : ℝ, b ≠ p • a)
    (hcase : a ⬝ᵥ b ≠ 0 ∨
      (Var[label (unitLabel a); μ] = Var[label (unitLabel v); ν])) :
    r' = r ∧ Spherical μ r ∧ Spherical ν r := by
  let θ := unitLabel a ⬝ᵥ unitLabel b
  have hb : b ≠ 0 := by simpa using hn 0
  have hu : u ≠ 0 := by
    intro h
    have h' := L.left
    rw [h, zero_dotProduct] at h'
    exact (self_pos A.root_ne).ne' h'
  have ht : |θ| < 1 := correlation_lt (unit_sq A.root_ne) (unit_sq hb)
    (normalized_nonparallel hn)
  have ht' : unitLabel v ⬝ᵥ unitLabel u = θ :=
    (dotProduct_comm _ _).trans L.normalized.cross.symm
  have R := A.normalize.regression C (h₂ _) (unit_sq A.root_ne) (unit_sq hb) rfl ht
  have R' := B.normalize.regression D (h₂' _) (unit_sq B.root_ne) (unit_sq hu) ht' ht
  have revR := L.normalized.flip.symm.transport_regression ht R'
  have hc : θ ≠ 0 ∨ (Var[label (unitLabel a); μ] = Var[label (unitLabel b); μ]) := by
    rcases hcase with h | h
    · left
      unfold θ unitLabel
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact mul_ne_zero (inv_pos.mpr (Real.sqrt_pos.mpr (self_pos A.root_ne))).ne'
        (mul_ne_zero (inv_pos.mpr (Real.sqrt_pos.mpr (self_pos hb))).ne' h)
    · exact Or.inr (h.trans L.normalized.flip.law_left.variance_eq.symm)
  obtain ⟨he, _, _, h1, h2⟩ := R.two_roots revR ht hc
  have hv : ν.map (label (unitLabel v)) = gaussianReal 0 r :=
    L.normalized.flip.law_left.map_eq.symm.trans h2
  subst r'
  refine ⟨rfl, A.normalize.of_root ?_, B.normalize.of_root ?_⟩
  · rw [h1]
    congr 1
    exact NNReal.eq (by rw [spread_val, unit_sq A.root_ne, mul_one])
  · rw [hv]
    congr 1
    exact NNReal.eq (by rw [spread_val, unit_sq B.root_ne, mul_one])

end GaussianWave

end

noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

/-!
# The boundary cavity recursion implies the label equation and flux identity

All scalar equations are at the regular real energy. Apart from the star
data only the diagonal equation of (finitecones) is required here.
-/

namespace GaussianWave

theorem erase_two {d : ℕ} (hd : d = 2) {i j : Fin d} (hji : j ≠ i) :
    Finset.univ.erase i = {j} := by
  have h : (Finset.univ.erase i).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hd]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have he : j ∈ Finset.univ.erase i := by simp [hji]
  rw [ha, Finset.mem_singleton] at he
  rw [ha, he]

namespace Star
variable {d : ℕ} (S : Star d)

def Diagonal (l : ℝ) : Prop := S.g * (-(l : ℂ) - ∑ i, S.h i) = 1
def forward (j : Fin d) := ∑ i ∈ Finset.univ.erase j, S.h i

namespace Diagonal
variable {S} {l : ℝ} (H : S.Diagonal l)
include H

theorem cavity (j : Fin d) : S.k j * (l + S.forward j) = -1 := by
  have hg : S.g ≠ 0 := by
    intro he
    have h : 0 < S.g.im := S.green.root ▸ self_pos (S.root_ne j)
    simp [he] at h
  have e : S.g * (-(l : ℂ) - (S.h j + S.forward j)) = 1 := by
    rw [forward, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    exact H
  apply mul_left_cancel₀ hg
  calc
    _ = (S.g + S.k j * (-S.g * S.h j)) -
        S.k j * (S.g * (-(l : ℂ) - (S.h j + S.forward j))) - S.g := by ring
    _ = _ := by rw [S.rev_delete, e]; ring

theorem flux (j : Fin d) :
    (S.k j).im = Complex.normSq (S.k j) * (S.forward j).im := by
  have h : (Complex.normSq (S.k j) : ℂ) * (l + S.forward j) = -conj (S.k j) := by
    rw [← Complex.mul_conj, mul_comm (S.k j), mul_assoc, H.cavity, mul_neg_one]
  simpa using (congrArg Complex.im h).symm

theorem eigenvectors : ∑ i, S.b i = l • S.a := by
  have hg : -S.g * (∑ i, S.h i) = 1 + (l:ℂ) * S.g := by
    change S.g * (-(l:ℂ) - ∑ i, S.h i) = 1 at H
    linear_combination H
  have ha : S.a ⬝ᵥ ((∑ i, S.b i) - l • S.a) = 0 := by
    rw [dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, S.green.root]
    simp_rw [S.green.edge]
    rw [← Complex.im_sum, ← Finset.mul_sum, hg]
    simp
  have hb (j : Fin d) : S.b j ⬝ᵥ ((∑ i, S.b i) - l • S.a) = 0 := by
    rw [dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_comm (S.b j),
      S.green.edge]
    simp_rw [S.green.leaves]
    rw [← Complex.im_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
      ← Finset.mul_sum]
    have hh : S.h j + S.g * S.h j * ∑ i, S.h i = (l : ℂ) * (-S.g * S.h j) := by
      linear_combination -(S.h j) * hg
    rw [hh]
    simp
    ring
  apply sub_eq_zero.mp
  apply S.separating ha
  intro i
  rw [r, perp_dot, ha, hb, mul_zero, sub_zero]

theorem degree_two (hd : d = 2) {i j : Fin d} (h : j ≠ i) :
    S.b j = l • S.a - S.b i := by
  have e := H.eigenvectors
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), erase_two hd h,
    Finset.sum_singleton] at e
  exact eq_sub_of_add_eq e

end Diagonal
end Star

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T}

def Types.adj (B : Types T) (a b : T) : Prop := ∃ i, B.dst a i = b

/-- Only the portions of expansion used in Section 5. -/
structure Expanding (B : Types T) : Prop where
  min_degree : ∀ a, 2 ≤ B.deg a
  branch : ∃ a, 3 ≤ B.deg a
  connected : ∀ a b, Relation.ReflTransGen B.adj a b

theorem Types.opposite (B : Types T) {a b : T} {i : Fin (B.deg a)} (hi : B.dst a i = b) :
    ∃ j, B.dst b j = a := by
  obtain ⟨j, hj⟩ := B.block_nonempty a b ⟨i, (B.mem_slots _ _ _).mpr hi⟩
  exact ⟨j, (B.mem_slots _ _ _).mp hj⟩

def StarSystem.Regular (G : StarSystem B) (l : ℝ) := ∀ a, (G.star a).Diagonal l

end GaussianWave

end

/-!
# Degree-two chains and their endpoint coefficients

Chain records the terminal type and reverse slot together with coefficients
p, q satisfying X_end = p X_start + q X_first. The initial values (0,1)
and update (p,q) ↦ (−q,p+λq) are exactly (5.4), with q = c_{r−1}.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}

/-- An oriented starting slot followed by zero or more internal degree-two
vertices. The first step directly handles adjacent branching vertices. -/
inductive Chain (B : Types T) (l : ℝ) (a : T) (i : Fin (B.deg a)) :
    (b : T) → Fin (B.deg b) → ℝ → ℝ → Prop where
  | start {b j} (h : B.dst a i = b) (h' : B.dst b j = a) :
      Chain B l a i b j 0 1
  | extend {b j c k p q} (C : Chain B l a i b j p q) (hd : B.deg b = 2)
      (m : Fin (B.deg b)) (hne : m ≠ j) (h : B.dst b m = c) (h' : B.dst c k = b) :
      Chain B l a i c k (-q) (p + l*q)

variable {l : ℝ} {a b : T} {i : Fin (B.deg a)} {j : Fin (B.deg b)} {p q : ℝ}

theorem Chain.invariant (C : Chain B l a i b j p q) : p^2 + q^2 + l*p*q = 1 := by
  induction C with
  | start => ring
  | extend _ _ _ _ _ _ ih => linear_combination ih

theorem Chain.singular (C : Chain B l a i b j p q) (h : q = 0) : p^2 = 1 := by
  simpa [h] using C.invariant

/-- A continuation across a degree-two type, considered as a relation on
ordered pairs of types, including repeated types. -/
def Types.next (B : Types T) (x y : T × T) : Prop :=
  x.2 = y.1 ∧ B.deg y.1 = 2 ∧
    ∃ j m : Fin (B.deg y.1), m ≠ j ∧ B.dst y.1 j = x.1 ∧ B.dst y.1 m = y.2

theorem Types.previous_unique {x z y : T × T} (h : B.next x y) (g : B.next z y) : x = z := by
  obtain ⟨hx, hd, i, j, hji, hi, hj⟩ := h
  obtain ⟨hz, _, k, m, hmk, hk, hm⟩ := g
  apply Prod.ext _ (hx.trans hz.symm)
  rw [← hi, ← hk]
  by_cases e : i = k
  · rw [e]
  have h1 : i = m := by omega
  have h2 : k = j := by omega
  rw [h1, h2, hm, hj]

/-- A branch-started chain reaches another branching type. Otherwise a
finite set of reachable states admits an injective successor map missing
the starting state. No choice of a finite graph realization is needed. -/
theorem chain_finishes (l : ℝ) (B : Types T) (E : Expanding B) (a : T) (ha : 3 ≤ B.deg a)
    (i : Fin (B.deg a)) :
    ∃ b j p q, Chain B l a i b j p q ∧ 3 ≤ B.deg b := by
  classical
  let P : T × T → Prop := fun x => ∃ j : Fin (B.deg x.2),
    B.dst x.2 j = x.1 ∧ ∃ p q, Chain B l a i x.2 j p q
  obtain ⟨j₀, hj₀⟩ := B.opposite (a := a) (i := i) rfl
  let start : {x // P x} := ⟨(a, B.dst a i), j₀, hj₀, 0, 1, Chain.start rfl hj₀⟩
  by_contra hn
  have hs (x : {x // P x}) : ∃ y : {x // P x}, B.next x.val y.val := by
    obtain ⟨j, hj, p, q, hc⟩ := x.property
    have hsmall : ¬ 3 ≤ B.deg x.val.2 := fun hb => hn ⟨_, j, p, q, hc, hb⟩
    have hd : B.deg x.val.2 = 2 := by have := E.min_degree x.val.2; omega
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_ne
      (s := Finset.univ) (by rw [Finset.card_univ, Fintype.card_fin, hd]; omega) j
    obtain ⟨k, hk⟩ := B.opposite (a := x.val.2) (i := m) rfl
    refine ⟨⟨(x.val.2, B.dst x.val.2 m), k, hk, -q, p+l*q, hc.extend hd m hm rfl hk⟩, ?_⟩
    exact ⟨rfl, hd, j, m, hm, hj, rfl⟩
  choose next hnext using hs
  have inj : Function.Injective next := by
    intro x z he
    have hh := hnext x
    rw [he] at hh
    exact Subtype.ext (Types.previous_unique hh (hnext z))
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj start
  have h := hnext x
  rw [hx] at h
  have hdeg : B.deg a = 2 := h.2.1
  omega

/-- Along a chain, p−q h₁ is the product of negative cavities. The second
part states the telescoping imaginary-part identity with no loss through
the internal degree-two vertices. -/
theorem Chain.flux (C : Chain B l a i b j p q) (R : G.Regular l) :
    let h := (G.star a).h i
    (p - q*h : ℂ) = -(G.star b).k j * ((q:ℂ) + l*p + p*h) ∧
    h.im = Complex.normSq ((p:ℂ) - q*h) * ((G.star b).forward j).im := by
  induction C with
  | @start b j h h' =>
    dsimp only
    have he := G.reverse b j a i h' h
    simp only [Complex.ofReal_zero, Complex.ofReal_one, he, zero_mul, mul_zero, add_zero,
      one_mul, mul_one, zero_sub, Complex.normSq_neg, true_and]
    exact (R b).flux j
  | @extend b j c k p q C hd m hne h h' ih =>
    dsimp only at ih ⊢
    let z := (G.star a).h i
    let w := (G.star b).h m
    let y := (G.star b).k j
    have hf : (G.star b).forward j = w := by
      rw [Star.forward, erase_two hd hne, Finset.sum_singleton]
    have hrev : w = (G.star c).k k := G.reverse c k b m h' h
    have hrec : y * ((l:ℂ) + w) = -1 := hf ▸ (R b).cavity j
    have hu : (q:ℂ) + l*p + p*z = ((l:ℂ) + w) * ((p:ℂ) - q*z) := by
      have e : (p:ℂ) - q*z = -y * ((q:ℂ) + l*p + p*z) := ih.1
      linear_combination -((l:ℂ) + w) * e + ((q:ℂ) + l*p + p*z) * hrec
    have hm : ((-q:ℝ) : ℂ) - ((p+l*q:ℝ) : ℂ)*z = -w * ((p:ℂ) - q*z) := by
      push_cast
      linear_combination -hu
    change ((-q:ℝ) : ℂ) - ((p+l*q:ℝ) : ℂ)*z =
      -(G.star c).k k * (((p+l*q:ℝ):ℂ) + l*((-q:ℝ):ℂ) + ((-q:ℝ):ℂ)*z) ∧
      z.im = Complex.normSq (((-q:ℝ):ℂ) - ((p+l*q:ℝ):ℂ)*z) * ((G.star c).forward k).im
    rw [hm, hrev]
    refine ⟨by push_cast; ring, ?_⟩
    rw [map_mul, Complex.normSq_neg, mul_comm (Complex.normSq ((G.star c).k k)),
      mul_assoc, ← (R c).flux k, ← hrev, ← hf]
    exact ih.2

/-- Pick a smallest positive outgoing imaginary part at a branch. If its
chain were singular the transfer invariant would make the endpoint ratio
have modulus one. The flux identity would then express the minimum as a
sum of at least two entries each no smaller than it. -/
theorem good_chain (E : Expanding B) (R : G.Regular l) :
    ∃ a i b j p q, 3 ≤ B.deg a ∧ 3 ≤ B.deg b ∧ Chain B l a i b j p q ∧ q ≠ 0 := by
  classical
  let A := (Finset.univ : Finset ((t : T) × Fin (B.deg t))).filter (fun x => 3 ≤ B.deg x.1)
  let mass := fun x : (t : T) × Fin (B.deg t) => ((G.star x.1).h x.2).im
  obtain ⟨a₀, ha₀⟩ := E.branch
  have hn : A.Nonempty := ⟨⟨a₀, ⟨0, by omega⟩⟩, by simp [A, ha₀]⟩
  obtain ⟨⟨a, i⟩, hi, hmin⟩ := Finset.exists_min_image A mass hn
  have ha : 3 ≤ B.deg a := (Finset.mem_filter.mp hi).2
  obtain ⟨b, j, p, q, hc, hb⟩ := chain_finishes l B E a ha i
  refine ⟨a, i, b, j, p, q, ha, hb, hc, ?_⟩
  intro hz
  have hp := hc.singular hz
  have he := (hc.flux R).2
  have hnorm : Complex.normSq (p:ℂ) = 1 := by
    simpa [Complex.normSq_apply, sq] using hp
  rw [hz, Complex.ofReal_zero, zero_mul, sub_zero, hnorm, one_mul, Star.forward,
    Complex.im_sum] at he
  have hs : ∑ _m ∈ Finset.univ.erase j, ((G.star a).h i).im ≤
      ∑ m ∈ Finset.univ.erase j, ((G.star b).h m).im := by
    exact Finset.sum_le_sum fun m _ => hmin ⟨b,m⟩ (by simp [A, hb])
  rw [← he, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin] at hs
  have htwo : (2 : ℝ) ≤ ↑(B.deg b - 1) := by exact_mod_cast (by omega : 2 ≤ B.deg b - 1)
  nlinarith [(G.star a).green.pos i]

end GaussianWave

end

/-!
# Propagation of Gaussianity and a common scale

Only the law of each standardized star and consistency of overlapping edge
marginals are needed. There is no global independence or Markov hypothesis.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}
    {l : ℝ} {a b : T} {i : Fin (B.deg a)} {j : Fin (B.deg b)} {p q : ℝ}

theorem link_from_covariance {d e : ℕ} {μ : Measure (Vec d)} {ν : Measure (Vec e)}
    {x y : Vec d} {z w : Vec e} (h : IdentDistrib (ordered x y) (ordered z w) μ ν)
    (hk : edgeK x y = edgeK z w) : PairLink μ x y ν z w := by
  refine ⟨h, ?_, ?_, ?_⟩
  · exact congrArg (fun M : EdgeMat => M 0 0) hk
  · exact congrArg (fun M : EdgeMat => M 0 1) hk
  · exact congrArg (fun M : EdgeMat => M 1 1) hk

/-- Actual star distributions and matching unstandardized label pairs. -/
structure StarLaws (G : StarSystem B) where
  μ : (a : T) → Measure (Vec (B.deg a))
  prob : ∀ a, IsProbabilityMeasure (μ a)
  agree : ∀ a i b j, B.dst a i = b → B.dst b j = a →
    IdentDistrib (ordered (G.star a).a ((G.star a).b i))
      (ordered ((G.star b).b j) (G.star b).a) (μ a) (μ b)

namespace StarLaws
attribute [instance] prob
variable (P : StarLaws G)

theorem link (hi : B.dst a i = b) (hj : B.dst b j = a) :
    PairLink (P.μ a) (G.star a).a ((G.star a).b i)
      (P.μ b) ((G.star b).b j) (G.star b).a := by
  apply link_from_covariance (P.agree a i b j hi hj)
  rw [swap_covariance (G.star b).a ((G.star b).b j)]
  exact G.swapK b j a i hj hi

def Branches : Prop := ∀ a, 3 ≤ B.deg a → ∃ r, BranchLaw (G.star a).a (P.μ a) r

theorem propagate (E : Expanding B) (h : P.Branches) {r : ℝ≥0}
    (hs : Spherical (P.μ a) r) : ∀ b, Spherical (P.μ b) r := by
  intro b
  have reach := E.connected a b
  induction reach with
  | refl => exact hs
  | @tail x y _ hy ih =>
    obtain ⟨i, hi⟩ := hy
    obtain ⟨j, hj⟩ := B.opposite hi
    exact (P.link hi hj).flip.propagate (S := G.star y) (i := j)
      (E.min_degree y) (h y) ih

end StarLaws

/-- The pair at the end of a degree-two chain as a linear image of the initial pair.
The first vector is the penultimate label, the second is the endpoint. -/
theorem Chain.transport (C : Chain B l a i b j p q) (R : G.Regular l) (P : StarLaws G) :
    PairLink (P.μ a) (combine (q+l*p) (-p) (G.star a).a ((G.star a).b i))
      (combine p q (G.star a).a ((G.star a).b i))
      (P.μ b) ((G.star b).b j) (G.star b).a := by
  induction C with
  | start h h' => simpa [combine] using P.link h h'
  | @extend b j c k p q C hd m hne h h' ih =>
    have M := ih.change_pair 0 1 (-1) l
    have h1 {d : ℕ} (x y : Vec d) :
        combine (p+l*q+l*(-q)) (- -q) x y =
          combine 0 1 (combine (q+l*p) (-p) x y) (combine p q x y) := by
      funext z
      simp only [combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 {d : ℕ} (x y : Vec d) :
        combine (-q) (p+l*q) x y =
          combine (-1) l (combine (q+l*p) (-p) x y) (combine p q x y) := by
      funext z
      simp only [combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, h2]
    have he : combine (-1) l ((G.star b).b j) (G.star b).a = (G.star b).b m := by
      rw [combine, neg_one_smul, neg_add_eq_sub, (R b).degree_two hd hne]
    have he' : combine 0 1 ((G.star b).b j) (G.star b).a = (G.star b).a := by simp [combine]
    rw [he, he'] at M
    exact M.trans (P.link h h')

theorem Chain.endpoint_link (C : Chain B l a i b j p q) (R : G.Regular l) (P : StarLaws G) :
    PairLink (P.μ a) (G.star a).a (combine p q (G.star a).a ((G.star a).b i))
      (P.μ b) (combine p q (G.star b).a ((G.star b).b j)) (G.star b).a := by
  have M := (C.transport R P).change_pair q p 0 1
  have back {d : ℕ} (x y : Vec d) :
      combine q p (combine (q+l*p) (-p) x y) (combine p q x y) = x := by
    funext z
    simp only [combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (x z) * C.invariant
  rw [back, show combine q p ((G.star b).b j) (G.star b).a =
    combine p q (G.star b).a ((G.star b).b j) from add_comm _ _] at M
  simpa [combine] using M

theorem Star.endpoint_nonparallel {d : ℕ} (S : Star d) (m : Fin d) (p : ℝ) (hq : q ≠ 0) :
    ∀ t : ℝ, combine p q S.a (S.b m) ≠ t • S.a := by
  intro t h
  have hz (i : Fin d) : (p-t)*S.a i + q*S.b m i = 0 := by
    have e := congrFun h i
    simp only [combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    linarith
  exact hq ((S.edge m).independent hz).2

namespace StarLaws
variable (P : StarLaws G)

/-- Input regularity at a star. Finite second moments and centering are
stated in all linear directions. The density and its score need only be
provided at branching vertices. -/
structure Smooth : Prop where
  mean : ∀ a, Centered (P.μ a)
  square : ∀ a v, MemLp (label v) 2 (P.μ a)
  planes : ∀ a, 3 ≤ B.deg a → ∃ f s, PositiveDensity (P.μ a) f s ∧ SmoothLog f ∧
    ∀ i, ∃ g, Factors ((G.star a).J i) f g

theorem Smooth.branches {P : StarLaws G} (H : P.Smooth) : P.Branches := by
  intro a ha
  obtain ⟨f, s, D, hf, hp⟩ := H.planes a ha
  obtain ⟨r, h, _⟩ := branching_star ha D hf (H.mean a) hp
  exact ⟨r, h⟩

/-- A common scale follows from nonzero wave covariance between the endpoints
or equal variances of their standardized root coordinates. -/
theorem two_branches (E : Expanding B) (R : G.Regular l) (H : P.Smooth)
    (ha : 3 ≤ B.deg a) (hb : 3 ≤ B.deg b) (C : Chain B l a i b j p q) (hq : q ≠ 0)
    (hcase : (G.star a).a ⬝ᵥ combine p q (G.star a).a ((G.star a).b i) ≠ 0 ∨
      (Var[label (unitLabel (G.star a).a); P.μ a] =
       Var[label (unitLabel (G.star b).a); P.μ b])) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ x, Spherical (P.μ x) r := by
  obtain ⟨r, h₁⟩ := H.branches a ha
  obtain ⟨r', h₂⟩ := H.branches b hb
  have tr := C.endpoint_link R P
  obtain ⟨_, hs, _⟩ := tr.two_branches h₁ h₂ (H.mean a) (H.mean b)
    (H.square a) (H.square b) ((G.star a).endpoint_nonparallel i p hq) hcase
  exact ⟨r, h₁.scale_pos, P.propagate E H.branches hs⟩

/-- Prescribed variances determine the scale of every standardized star. -/
theorem gaussian_stars_scaled {κ : ℝ≥0} (E : Expanding B) (R : G.Regular l) (H : P.Smooth)
    (K : ∀ a v, Var[label v; P.μ a] = (κ : ℝ) * (v ⬝ᵥ v)) :
    ∀ a, Spherical (P.μ a) κ := by
  obtain ⟨a, i, b, j, p, q, ha, hb, C, hq⟩ := good_chain E R
  obtain ⟨r, _, hs⟩ := P.two_branches E R H ha hb C hq (Or.inr (by
    rw [K a, K b, unit_sq ((G.star a).root_ne i), unit_sq ((G.star b).root_ne j)]))
  let v := (G.star a).a
  have hr : Var[label v; P.μ a] = (r : ℝ) * (v ⬝ᵥ v) := by
    rw [← variance_id_map (continuous_label v).measurable.aemeasurable, hs a,
      variance_id_gaussianReal, spread_val]
  rw [K a] at hr
  have he : r = κ := by
    apply NNReal.eq
    apply mul_right_cancel₀ (self_pos ((G.star a).root_ne i)).ne'
    exact hr.symm
  exact he ▸ hs

theorem gaussian_stars (E : Expanding B) (R : G.Regular l) (H : P.Smooth)
    (K : ∀ a, IdentityCov (P.μ a)) : ∀ a, Spherical (P.μ a) 1 :=
  P.gaussian_stars_scaled E R H (by intro a v; rw [K a, NNReal.coe_one, one_mul])

end StarLaws
end GaussianWave

end
