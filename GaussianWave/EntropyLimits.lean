import GaussianWave.EntropyComparison
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

/-!
# Relative entropy by bounded measurable tests

We use the linear penalty ∫ exp φ dν − 1. This form of the variational
formula also detects integrability of the likelihood ratio logarithm.
-/

namespace GaussianWave

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}

def cost (μ ν : Measure Ω) := ∫ x, llr μ ν x ∂μ

structure FiniteCost (μ ν : Measure Ω) : Prop where
  ac : μ ≪ ν
  finite : Integrable (llr μ ν) μ

def Test (φ : Ω → ℝ) : Prop := Measurable φ ∧ ∃ C, ∀ x, |φ x| ≤ C

namespace Test
variable {φ : Ω → ℝ}

theorem integrable (h : Test φ) (ρ : Measure Ω) [IsFiniteMeasure ρ] : Integrable φ ρ := by
  obtain ⟨hm, C, hC⟩ := h
  exact Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)

theorem exp (h : Test φ) : Test (fun x => Real.exp (φ x)) := by
  obtain ⟨hm, C, hC⟩ := h
  refine ⟨hm.exp, Real.exp C, fun x => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x))

theorem comp {Y : Type*} [MeasurableSpace Y] {X : Y → Ω} (h : Test φ) (hX : Measurable X) :
    Test (φ ∘ X) := ⟨h.1.comp hX, h.2.choose, fun y => h.2.choose_spec (X y)⟩

end Test

def gain (μ ν : Measure Ω) (φ : Ω → ℝ) :=
  (∫ x, φ x ∂μ) - (∫ x, Real.exp (φ x) ∂ν) + 1

theorem variational_point (r y : ℝ) (hr : 0 ≤ r) :
    r * (y - Real.log r + 1) ≤ Real.exp y := by
  rcases hr.eq_or_lt with h|h
  · rw [← h, zero_mul]; exact (Real.exp_pos y).le
  apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - Real.log r)) hr).trans
  rw [Real.exp_sub, Real.exp_log h, mul_div_cancel₀ _ h.ne']

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem FiniteCost.inequality (H : FiniteCost μ ν) {φ : Ω → ℝ}
    (hφ : Integrable φ μ) (he : Integrable (fun x => Real.exp (φ x)) ν) :
    gain μ ν φ ≤ cost μ ν := by
  have hi := (hφ.sub H.finite).add (integrable_const (1:ℝ))
  have h := integral_mono ((integrable_rnDeriv_smul_iff H.ac).mpr hi) he
    (fun x => variational_point _ _ ENNReal.toReal_nonneg)
  rw [integral_rnDeriv_smul H.ac] at h
  simp only [Pi.sub_apply, Pi.add_apply] at h
  have hi' : Integrable (fun x => φ x - llr μ ν x) μ := hφ.sub H.finite
  rw [integral_add hi' (integrable_const _)] at h
  rw [integral_sub hφ H.finite, integral_const, show μ.real univ = 1 by simp, one_smul] at h
  unfold gain cost
  linarith

theorem FiniteCost.bound (H : FiniteCost μ ν) {φ : Ω → ℝ} (hφ : Test φ) :
    gain μ ν φ ≤ cost μ ν := H.inequality (hφ.integrable _) (hφ.exp.integrable _)

theorem FiniteCost.nonneg (H : FiniteCost μ ν) : 0 ≤ cost μ ν := by
  simpa [gain] using H.bound (φ := fun _ => 0) ⟨measurable_const, 0, fun _ => by simp⟩

namespace Variational

variable (μ ν)

def window (n : ℕ) := {x : Ω | |llr μ ν x| ≤ (n:ℝ)}

def truncate (n : ℕ) (x : Ω) :=
  if (μ.rnDeriv ν x).toReal = 0 then -(n : ℝ) else
    (window μ ν n).indicator (llr μ ν) x

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem measurable_window (n : ℕ) : MeasurableSet (window μ ν n) :=
  measurableSet_le (measurable_llr _ _).abs measurable_const

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem cover : AECover μ atTop (window μ ν) :=
  ⟨Eventually.of_forall fun x => tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop |llr μ ν x|), measurable_window μ ν⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem isTest (n : ℕ) : Test (truncate μ ν n) := by
  refine ⟨Measurable.ite (measurableSet_eq_fun (μ.measurable_rnDeriv ν).ennreal_toReal
    measurable_const) measurable_const
    ((measurable_llr _ _).indicator (measurable_window _ _ _)), n, ?_⟩
  intro x
  unfold truncate
  split
  · simp
  · by_cases h : x ∈ window μ ν n
    · rw [indicator_of_mem h]; exact h
    · rw [indicator_of_notMem h, abs_zero]; positivity

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem exp_bound (n : ℕ) (x : Ω) :
    Real.exp (truncate μ ν n x) ≤ (μ.rnDeriv ν x).toReal + 1 := by
  unfold truncate
  split
  next e => rw [e, zero_add, Real.exp_le_one_iff]; simp
  next e =>
    by_cases h : x ∈ window μ ν n
    · rw [indicator_of_mem h, llr, Real.exp_log (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm e))]
      linarith
    · rw [indicator_of_notMem h, Real.exp_zero]
      exact le_add_of_nonneg_left ENNReal.toReal_nonneg

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem exp_tendsto (x : Ω) :
    Tendsto (fun n => Real.exp (truncate μ ν n x)) atTop (𝓝 (μ.rnDeriv ν x).toReal) := by
  by_cases h : (μ.rnDeriv ν x).toReal = 0
  · simp only [truncate, h, if_true]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |llr μ ν x|)]
      with n hn
    rw [truncate, if_neg h, indicator_of_mem (show x ∈ window μ ν n from hn), llr,
      Real.exp_log (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h))]

variable {μ ν}

theorem truncate_integral (ac : μ ≪ ν) (n : ℕ) :
    (∫ x, truncate μ ν n x ∂μ) = ∫ x in window μ ν n, llr μ ν x ∂μ := by
  rw [← integral_indicator (measurable_window _ _ _)]
  apply integral_congr_ae
  filter_upwards [exp_llr_of_ac μ ν ac] with x hx
  exact if_neg (show (μ.rnDeriv ν x).toReal ≠ 0 from hx ▸ (Real.exp_pos _).ne')

theorem truncate_gain (H : FiniteCost μ ν) :
    Tendsto (fun n => gain μ ν (truncate μ ν n)) atTop (𝓝 (cost μ ν)) := by
  have hl := (cover μ ν).integral_tendsto_of_countably_generated H.finite
  have he := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n x => Real.exp (truncate μ ν n x))
    (fun x => (μ.rnDeriv ν x).toReal + 1)
    (fun n => (isTest _ _ n).exp.1.aestronglyMeasurable)
    (Measure.integrable_toReal_rnDeriv.add (integrable_const _))
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact exp_bound _ _ n x)
    (Eventually.of_forall (exp_tendsto μ ν))
  rw [Measure.integral_toReal_rnDeriv H.ac, show μ.real univ = 1 by simp] at he
  have h := (hl.sub he).add_const 1
  rw [sub_add_cancel] at h
  simp_rw [gain, truncate_integral H.ac]
  exact h

theorem window_bound (ac : μ ≪ ν) {K : ℝ} (h : ∀ φ, Test φ → gain μ ν φ ≤ K) (n : ℕ) :
    (∫ x in window μ ν n, llr μ ν x ∂μ) ≤ K + 1 := by
  have hl := h _ (isTest μ ν n)
  unfold gain at hl
  rw [truncate_integral ac] at hl
  have he := integral_mono ((isTest μ ν n).exp.integrable ν)
    ((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν)).add (integrable_const (1:ℝ)))
    (exp_bound μ ν n)
  rw [integral_add' Measure.integrable_toReal_rnDeriv (integrable_const _),
    Measure.integral_toReal_rnDeriv ac] at he
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ,
    ENNReal.toReal_one] at he
  linarith

theorem finite_of_bound (ac : μ ≪ ν) {K : ℝ} (h : ∀ φ, Test φ → gain μ ν φ ≤ K) :
    FiniteCost μ ν := by
  have hi (n : ℕ) : IntegrableOn (llr μ ν) (window μ ν n) μ :=
    Integrable.of_bound (measurable_llr _ _).aestronglyMeasurable n
      (ae_restrict_mem (measurable_window _ _ _))
  let g := fun x => 2 * Real.exp (-llr μ ν x)
  have hg : Integrable g μ :=
    (Measure.integrable_toReal_rnDeriv.congr (exp_neg_llr ac).symm).const_mul _
  refine ⟨ac, (cover μ ν).integrable_of_integral_norm_bounded (K+1 + ∫ x, g x ∂μ)
    hi (Eventually.of_forall fun n => ?_)⟩
  calc
    _ ≤ ∫ x in window μ ν n, llr μ ν x + g x ∂μ := by
      apply integral_mono (hi n).integrable.norm ((hi n).integrable.add hg.integrableOn)
      intro x
      simp only [Pi.add_apply, Real.norm_eq_abs, g]
      rcases le_total 0 (llr μ ν x) with hpos|hneg
      · rw [abs_of_nonneg hpos]; exact le_add_of_nonneg_right (by positivity)
      · rw [abs_of_nonpos hneg]
        linarith [Real.add_one_le_exp (-llr μ ν x)]
    _ ≤ _ := by
      rw [integral_add (hi n) hg.integrableOn]
      exact add_le_add (window_bound ac h n) (setIntegral_le_integral hg
        (Eventually.of_forall fun x => by unfold g; positivity))

end Variational

open Variational

theorem cost_of_tests {K : ℝ} (ac : μ ≪ ν) (h : ∀ φ, Test φ → gain μ ν φ ≤ K) :
    FiniteCost μ ν ∧ cost μ ν ≤ K := by
  have H := finite_of_bound ac h
  exact ⟨H, le_of_tendsto (truncate_gain H)
    (Eventually.of_forall fun n => h _ (isTest _ _ n))⟩

theorem FiniteCost.exists_test (H : FiniteCost μ ν) {c : ℝ} (hc : c < cost μ ν) :
    ∃ φ, Test φ ∧ c < gain μ ν φ := by
  obtain ⟨n, hn⟩ := ((truncate_gain H).eventually (lt_mem_nhds hc)).exists
  exact ⟨_, isTest _ _ n, hn⟩

end GaussianWave

end

/-!
# Data processing and the Gaussian noise channel
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Filter Set Topology

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem FiniteCost.map (H : FiniteCost μ ν) {X : Ω → Y} (hX : Measurable X) :
    FiniteCost (μ.map X) (ν.map X) ∧ cost (μ.map X) (ν.map X) ≤ cost μ ν := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hX.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) hX.aemeasurable
  apply cost_of_tests (H.ac.map hX)
  intro φ hφ
  rw [gain, integral_map hX.aemeasurable hφ.1.aestronglyMeasurable,
    integral_map hX.aemeasurable hφ.exp.1.aestronglyMeasurable]
  exact H.bound (hφ.comp hX)

theorem FiniteCost.prod (H : FiniteCost μ ν) (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    FiniteCost (μ.prod ρ) (ν.prod ρ) ∧ cost (μ.prod ρ) (ν.prod ρ) ≤ cost μ ν := by
  apply cost_of_tests (H.ac.prod (Measure.AbsolutelyContinuous.rfl))
  intro φ hφ
  have hi := hφ.integrable (μ.prod ρ)
  have he := hφ.exp.integrable (ν.prod ρ)
  have B (y : Y) := H.bound (hφ.comp
    (show Measurable (fun x : Ω => (x,y)) from measurable_id.prodMk measurable_const))
  unfold gain at B ⊢
  rw [integral_prod_symm _ hi, integral_prod_symm _ he,
    ← integral_sub hi.integral_prod_right he.integral_prod_right]
  have h := integral_mono (hi.integral_prod_right.sub he.integral_prod_right)
    (integrable_const (cost μ ν - 1)) (fun y => sub_le_iff_le_add'.mpr (by
      have hb := B y
      simp only [Function.comp_apply] at hb
      linarith))
  simpa only [integral_const, show ρ.real univ = 1 by simp, one_smul, Pi.sub_apply] using
    (le_sub_iff_add_le.mp (show (∫ y, (∫ x, φ (x,y) ∂μ) -
      (∫ x, Real.exp (φ (x,y)) ∂ν) ∂ρ) ≤ cost μ ν - 1 by simpa using h))

variable {d : ℕ} {P Q : Measure (Vec d)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem FiniteCost.conv (H : FiniteCost P Q) (ρ : Measure (Vec d)) [IsProbabilityMeasure ρ] :
    FiniteCost (P ∗ ρ) (Q ∗ ρ) ∧ cost (P ∗ ρ) (Q ∗ ρ) ≤ cost P Q := by
  obtain ⟨M, h⟩ := H.prod ρ
  obtain ⟨N, k⟩ := M.map (measurable_add : Measurable (fun p : Vec d × Vec d => p.1 + p.2))
  exact ⟨N, k.trans h⟩

theorem FiniteCost.heat (H : FiniteCost P Q) (γ : Measure (Vec d)) [IsProbabilityMeasure γ]
    (t : ℝ) : FiniteCost (hotLaw P γ t) (hotLaw Q γ t) ∧
      cost (hotLaw P γ t) (hotLaw Q γ t) ≤ cost P Q := by
  haveI : IsProbabilityMeasure (γ.map (fun x => Real.sqrt t • x)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  exact H.conv _

def noisy (t : ℝ) (p : Vec d × Vec d) := p.1 + Real.sqrt t • p.2

theorem measurable_noisy (t : ℝ) : Measurable (noisy (d := d) t) := by unfold noisy; fun_prop

theorem hotLaw_prod (t : ℝ) :
    hotLaw P Q t = (P.prod Q).map (noisy t) := by
  have e := Measure.map_prod_map P Q measurable_id
    (show Measurable (fun x => Real.sqrt t • x) by fun_prop)
  rw [Measure.map_id] at e
  rw [hotLaw, Measure.conv, e, Measure.map_map measurable_add (by fun_prop)]
  rfl

theorem integral_heat {t : ℝ} {φ : Vec d → ℝ} (h : Integrable φ (hotLaw P Q t)) :
    (∫ z, φ z ∂hotLaw P Q t) = ∫ y, ∫ x, φ (x + Real.sqrt t • y) ∂P ∂Q := by
  rw [hotLaw_prod] at h ⊢
  rw [integral_map (measurable_noisy t).aemeasurable h.aestronglyMeasurable]
  exact integral_prod_symm _ (h.comp_measurable (measurable_noisy t))

end GaussianWave

end

/-!
# Relative entropy at zero noise

For an absolutely continuous initial law the heat converges even against
bounded measurable tests. Translate its density in L¹ and use Fubini and
dominated convergence. The variational formula gives the lower bound.
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ : Ω → ℝ}

theorem Test.continuous_pair (h : Test φ) (μ : Measure Ω) :
    Continuous (fun g : Ω →₁[μ] ℝ => ∫ x, φ x * g x ∂μ) := by
  obtain ⟨C, hC⟩ := h.2
  have hb (x : Ω) : ‖φ x‖ ≤ (C.toNNReal : ℝ) :=
    (hC x).trans (Real.le_coe_toNNReal _)
  have hi (g : Ω →₁[μ] ℝ) := (L1.integrable_coeFn g).bdd_mul
    h.1.aestronglyMeasurable ⟨_, hb⟩
  apply LipschitzWith.continuous (K := C.toNNReal)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro f g
  simp only [dist_eq_norm, ← integral_sub (hi f) (hi g), L1.norm_eq_integral_norm]
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((hi f).sub (hi g)).norm ((L1.integrable_coeFn (f-g)).norm.const_mul _) ?_)
  filter_upwards [Lp.coeFn_sub f g] with x hx
  simp only [hx, Pi.sub_apply, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

variable {d : ℕ} {P Q γ : Measure (Vec d)}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure γ]
  {ψ : Vec d → ℝ}

theorem Test.shift_continuous (h : Test ψ) (hP : P ≪ volume) (y : Vec d) :
    Continuous (fun t : ℝ => ∫ x, ψ (x + Real.sqrt t • y) ∂P) := by
  let τ : C(ℝ, C(Vec d, Vec d)) :=
    (⟨fun p => p.2 + -(Real.sqrt p.1 • y), by fun_prop⟩ : C(ℝ × Vec d, Vec d)).curry
  have hp (t : ℝ) : MeasurePreserving (τ t) volume volume :=
    measurePreserving_add_right volume (-(Real.sqrt t • y))
  let f := fun x => (P.rnDeriv volume x).toReal
  have hf : Integrable f := Measure.integrable_toReal_rnDeriv
  have hc := (continuous_const (y := hf.toL1 f)).compMeasurePreservingLp
    τ.continuous hp ENNReal.one_ne_top
  refine ((h.continuous_pair volume).comp hc).congr ?_
  intro t
  rw [← integral_rnDeriv_smul hP,
    ← integral_add_right_eq_self (fun x => (P.rnDeriv volume x).toReal •
      ψ (x + Real.sqrt t • y)) (-(Real.sqrt t • y))]
  apply integral_congr_ae
  filter_upwards [((Lp.coeFn_compMeasurePreserving (hf.toL1 f) (hp t)).trans
    ((hp t).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toL1))] with x hx
  rw [hx, add_assoc, neg_add_cancel, add_zero, smul_eq_mul, mul_comm]
  rfl

theorem Test.heat_zero (h : Test ψ) (hP : P ≪ volume) (γ : Measure (Vec d))
    [IsProbabilityMeasure γ] :
    Tendsto (fun t => ∫ x, ψ x ∂hotLaw P γ t) (𝓝[>] 0) (𝓝 (∫ x, ψ x ∂P)) := by
  obtain ⟨C, hc⟩ := h.2
  let F := fun (t : ℝ) (y : Vec d) => ∫ x, ψ (x + Real.sqrt t • y) ∂P
  have hB (t : ℝ) (y : Vec d) : ‖F t y‖ ≤ C := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi := h.comp (show Measurable (fun x => x + Real.sqrt t • y) by fun_prop)
    have hn := integral_mono (hi.integrable P).norm (integrable_const C)
      (fun x => hc (x + Real.sqrt t • y))
    simpa [Function.comp_def] using hn
  have hm (t : ℝ) : AEStronglyMeasurable (F t) γ :=
    ((h.comp (measurable_noisy t)).integrable (P.prod γ)).integral_prod_right.aestronglyMeasurable
  have hl (y : Vec d) : Tendsto (fun t => F t y) (𝓝[>] 0) (𝓝 (∫ x, ψ x ∂P)) := by
    simpa [F] using (h.shift_continuous hP y).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have H := tendsto_integral_filter_of_dominated_convergence (μ := γ)
    (l := 𝓝[>] (0:ℝ)) (F := F) (f := fun _ => ∫ x, ψ x ∂P)
    (fun _ => C) (Eventually.of_forall hm) (Eventually.of_forall fun t =>
      Eventually.of_forall (hB t)) (integrable_const _) (Eventually.of_forall hl)
  simp only [integral_const, show γ.real univ = 1 by simp, one_smul] at H
  exact H.congr (fun _ => (integral_heat (h.integrable _)).symm)

theorem FiniteCost.heat_lsc (H : FiniteCost P Q) (hQ : Q ≪ volume)
    (γ : Measure (Vec d)) [IsProbabilityMeasure γ] {c : ℝ} (hc : c < cost P Q) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c < cost (hotLaw P γ t) (hotLaw Q γ t) := by
  obtain ⟨φ, hφ, h⟩ := H.exists_test hc
  have hl : Tendsto (fun t => gain (hotLaw P γ t) (hotLaw Q γ t) φ)
      (𝓝[>] 0) (𝓝 (gain P Q φ)) :=
    ((hφ.heat_zero (H.ac.trans hQ) γ).sub (hφ.exp.heat_zero hQ γ)).add_const 1
  filter_upwards [hl.eventually (lt_mem_nhds h)] with t ht
  exact lt_of_lt_of_le ht ((H.heat γ t).1.bound hφ)

theorem FiniteCost.heat_tendsto (H : FiniteCost P Q) (hQ : Q ≪ volume)
    (γ : Measure (Vec d)) [IsProbabilityMeasure γ] :
    Tendsto (fun t => cost (hotLaw P γ t) (hotLaw Q γ t)) (𝓝[>] 0) (𝓝 (cost P Q)) :=
  tendsto_order.mpr ⟨fun _ hc => H.heat_lsc hQ γ hc, fun _ hc =>
    Eventually.of_forall fun t => lt_of_le_of_lt (H.heat γ t).2 hc⟩

end GaussianWave

end

/-!
# Joint Lebesgue density of the spherical Gaussian in finite coordinates

All norms in the heat kernel are Euclidean quadratic forms. Identification
of the measure uses the generating function of every linear projection.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

variable {d : ℕ} {t : ℝ}

def logKernel (t : ℝ) (x : Vec d) :=
  -(d:ℝ) / 2 * Real.log (2 * Real.pi * t) - (x ⬝ᵥ x) / (2*t)

def kernel (t : ℝ) (x : Vec d) := Real.exp (logKernel t x)

def normal (d : ℕ) (t : ℝ) : Measure (Vec d) :=
  volume.withDensity (fun x => ENNReal.ofReal (kernel t x))

theorem kernel_pos (t : ℝ) (x : Vec d) : 0 < kernel t x := Real.exp_pos _

theorem kernel_cont (t : ℝ) : Continuous (kernel (d := d) t) := by
  unfold kernel logKernel dotProduct
  fun_prop

theorem kernel_prod (ht : 0 < t) (x : Vec d) :
    kernel t x = ∏ i, gaussianPDFReal 0 t.toNNReal (x i) := by
  have e (i : Fin d) : gaussianPDFReal 0 t.toNNReal (x i) =
      Real.exp (-Real.log (2 * Real.pi * t) / 2 - x i * x i / (2*t)) := by
    rw [← Real.exp_log (gaussianPDFReal_pos _ _ _ (by exact (Real.toNNReal_pos.mpr ht).ne'))]
    congr 1
    rw [gaussianPDFReal, Real.coe_toNNReal _ ht.le, sub_zero, Real.log_mul (by positivity)
      (by positivity), Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    ring
  simp_rw [e]
  rw [← Real.exp_sum, kernel, logKernel, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, dotProduct]
  congr 1
  ring

theorem integral_kernel (d : ℕ) (ht : 0 < t) :
    (∫ x : Vec d, kernel t x) = 1 := by
  simp_rw [kernel_prod ht]
  rw [integral_fintype_prod_volume_eq_pow (gaussianPDFReal 0 t.toNNReal),
    integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr ht).ne', one_pow]

theorem normal_prob (d : ℕ) (ht : 0 < t) : IsProbabilityMeasure (normal d t) := by
  have hi : Integrable (kernel (d := d) t) := by
    by_contra hh
    exact one_ne_zero ((integral_kernel d ht).symm.trans (integral_undef hh))
  constructor
  rw [normal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (kernel_pos _ x).le),
    integral_kernel d ht, ENNReal.ofReal_one]

theorem normal_integrate (t : ℝ) (g : Vec d → ℝ) :
    (∫ x, g x ∂normal d t) = ∫ x, kernel t x * g x := by
  rw [normal, integral_withDensity_eq_integral_toReal_smul
    (kernel_cont _).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (kernel_pos _ _).le, smul_eq_mul]

theorem gaussian_integral_exp (ht : 0 < t) (c : ℝ) :
    (∫ x, gaussianPDFReal 0 t.toNNReal x * Real.exp (c*x)) = Real.exp (t*c^2/2) := by
  have e := congrFun (mgf_id_gaussianReal (μ := 0) (v := t.toNNReal)) c
  rw [mgf, gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr ht).ne',
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at e
  simpa only [toReal_gaussianPDF, Real.coe_toNNReal _ ht.le, zero_mul, zero_add,
    smul_eq_mul, id] using e

theorem normal_spherical (d : ℕ) (ht : 0 < t) : Spherical (normal d t) t.toNNReal := by
  haveI := normal_prob d ht
  intro v
  have e : ∀ c, mgf (label v) (normal d t) c = (normal d t).real univ *
      Real.exp (0*c + (spread t.toNNReal v : ℝ)*c^2/2) := by
    intro c
    have hp (x : Vec d) : kernel t x * Real.exp (c * label v x) =
        ∏ i, (gaussianPDFReal 0 t.toNNReal (x i) * Real.exp (c*v i*x i)) := by
      rw [kernel_prod ht, Finset.prod_mul_distrib, ← Real.exp_sum, label,
        dotProduct, Finset.mul_sum]
      simp_rw [mul_assoc]
    rw [mgf, normal_integrate]
    simp_rw [hp]
    rw [integral_fintype_prod_volume_eq_prod
      (fun (i : Fin d) (x : ℝ) => gaussianPDFReal 0 t.toNNReal x * Real.exp (c*v i*x))]
    simp_rw [gaussian_integral_exp ht, ← Real.exp_sum]
    rw [show (normal d t).real univ = 1 by simp, one_mul, zero_mul, zero_add, spread_val,
      Real.coe_toNNReal _ ht.le, dotProduct, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simpa using law_of_mgf (continuous_label v).measurable e

variable {μ : Measure (Vec d)} [IsProbabilityMeasure μ]

theorem Spherical.eq_normal {r : ℝ≥0} (h : Spherical μ r)
    (ht : 0 < t) (he : (r : ℝ) = t) : μ = normal d t := by
  haveI := normal_prob d ht
  have hr : t.toNNReal = r := NNReal.eq ((Real.coe_toNNReal _ ht.le).trans he.symm)
  have hh := normal_spherical d ht
  rw [hr] at hh
  exact ext_labels fun v => (h v).trans (hh v).symm

theorem Spherical.scale (h : Spherical μ 1) (ht : 0 < t) :
    μ.map (fun x => Real.sqrt t • x) = normal d t := by
  haveI := normal_prob d ht
  apply ext_labels
  intro v
  have e : label v ∘ (fun x => Real.sqrt t • x) = (Real.sqrt t * ·) ∘ label v := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, label, label, dotProduct_smul, smul_eq_mul]
  rw [Measure.map_map (continuous_label _).measurable (by fun_prop), e,
    ← Measure.map_map (by fun_prop) (continuous_label _).measurable,
    h, gaussianReal_map_const_mul, mul_zero, normal_spherical d ht v]
  congr 1
  exact NNReal.eq (by simp [spread_val, Real.coe_toNNReal _ ht.le, Real.sq_sqrt ht.le])

theorem Spherical.hot_normal (h : Spherical μ 1) (ht : 0 < t) :
    hotLaw μ μ t = normal d (1+t) :=
  (hot_wave h t).eq_normal (by positivity) (hotScale_val ht.le)

theorem Spherical.hot_eq {P : Measure (Vec d)} (h : Spherical μ 1) (ht : 0 < t) :
    hotLaw P μ t = P ∗ normal d t := by rw [hotLaw, h.scale ht]

end GaussianWave

end

/-!
# Cross entropy with a spherical Gaussian

The matched covariance hypothesis fixes the quadratic term in the logarithm
of the Gaussian density. This identifies the actual initial and heated
entropy deficits with relative entropies.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

variable {d : ℕ} {t : ℝ} {μ ν : Measure (Vec d)} {r : ℝ≥0}
    {f : Vec d → ℝ} {s : Vec d → Vec d}

theorem PositiveDensity.ac (D : PositiveDensity μ f s) : μ ≪ volume := by
  rw [D.law]
  exact withDensity_absolutelyContinuous _ _

theorem PositiveDensity.reverse_ac (D : PositiveDensity μ f s) : volume ≪ μ := by
  rw [D.law]
  exact withDensity_absolutelyContinuous' D.continuous.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (D.positive z)).ne')

theorem PositiveDensity.log_eq (D : PositiveDensity μ f s) :
    logDensity μ =ᵐ[volume] fun x => Real.log (f x) := by
  rw [D.law]
  filter_upwards [Measure.rnDeriv_withDensity volume D.continuous.measurable.ennreal_ofReal]
    with x hx
  rw [logDensity, hx, ENNReal.toReal_ofReal (D.positive x).le]

theorem PositiveDensity.entropy_eq (D : PositiveDensity μ f s) :
    entropy μ = -(∫ x, Real.log (f x) ∂μ) :=
  congrArg Neg.neg (integral_congr_ae (D.ac D.log_eq))

theorem PositiveDensity.entropy_integral (D : PositiveDensity μ f s) :
    entropy μ = ∫ x, -(f x * Real.log (f x)) := by
  rw [D.entropy_eq, D.integrate, integral_neg]

theorem llr_chain [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ ≪ ν) (k : ν ≪ volume) :
    (fun x => llr μ ν x + logDensity ν x) =ᵐ[μ] logDensity μ := by
  haveI := Measure.haveLebesgueDecomposition_of_sigmaFinite μ ν
  filter_upwards [exp_llr_of_ac μ ν h, h (exp_llr_of_ac ν volume k),
    exp_llr_of_ac μ volume (h.trans k), h (Measure.rnDeriv_mul_rnDeriv' k (μ := μ))]
      with x a b c e
  change llr μ ν x + llr ν volume x = llr μ volume x
  apply Real.exp_injective
  rw [Real.exp_add, a, b, c, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal e

theorem normal_ac (d : ℕ) (t : ℝ) : normal d t ≪ volume :=
  withDensity_absolutelyContinuous _ _

theorem normal_reverse (d : ℕ) (t : ℝ) : volume ≪ normal d t :=
  withDensity_absolutelyContinuous' (kernel_cont _).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (kernel_pos t z)).ne')

theorem normal_log (d : ℕ) (t : ℝ) :
    logDensity (normal d t) =ᵐ[volume] logKernel t := by
  filter_upwards [Measure.rnDeriv_withDensity volume
    (kernel_cont (d := d) t).measurable.ennreal_ofReal] with x hx
  rw [logDensity, normal, hx, ENNReal.toReal_ofReal (kernel_pos _ _).le,
    kernel, Real.log_exp]

def normalH (d : ℕ) (t : ℝ) := (d:ℝ) / 2 * (Real.log (2 * Real.pi * t) + 1)

theorem normalH_ref (d : ℕ) (ht : 0 ≤ t) : normalH d (1+t) = d * reference t := by
  unfold normalH reference
  have e : 2 * Real.pi * Real.exp 1 * (1+t) = 2 * Real.pi * (1+t) * Real.exp 1 := by ring
  rw [e, Real.log_mul (x := 2 * Real.pi * (1+t)) (by positivity) (by positivity), Real.log_exp]
  ring

namespace Matched
variable (M : Matched μ r)
include M

theorem coordinates : ScoreL2 μ id := by
  intro i
  have e : label (Pi.single i 1) = (fun x : Vec d => x i) := by
    funext x; rw [label, single_dotProduct, one_mul]
  simpa only [e, id] using M.square (Pi.single i 1)

theorem quadratic : Integrable (fun x => x ⬝ᵥ x) μ := M.coordinates.dot M.coordinates

theorem trace : (∫ x, x ⬝ᵥ x ∂μ) = (d:ℝ) * r := by
  have h (i : Fin d) : (∫ x, x i * x i ∂μ) = (r:ℝ) := by
    let v : Vec d := Pi.single i 1
    have e := M.var v
    rw [variance_of_integral_eq_zero (continuous_label _).measurable.aemeasurable
      (M.centered.mean v)] at e
    simpa [v, label, single_dotProduct, sq] using e
  unfold dotProduct
  have hi (i) : Integrable (fun x => x i * x i) μ :=
    (M.coordinates i).integrable_mul (M.coordinates i)
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp [h]

theorem cross_integrable [IsProbabilityMeasure μ] (t : ℝ) : Integrable (logKernel t) μ := by
  exact (integrable_const _).sub (M.quadratic.div_const _)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem cross (hr : 0 < r) : (∫ x, logKernel (r:ℝ) x ∂μ) = -normalH d r := by
  have hr' : 0 < (r:ℝ) := hr
  unfold logKernel normalH
  rw [integral_sub (integrable_const _) (M.quadratic.div_const _), integral_const,
    show μ.real univ = 1 by simp, one_smul, integral_div, M.trace]
  field_simp
  ring

theorem cost_iff (N : Spherical ν r) (hr : 0 < r) : FiniteCost μ ν ↔ FiniteEntropy μ := by
  have e := N.eq_normal (t := r) hr rfl
  have hn : ν ≪ volume := e.symm ▸ normal_ac d r
  have hn' : volume ≪ ν := e.symm ▸ normal_reverse d r
  have hl : logDensity ν =ᵐ[volume] logKernel r := by rw [e]; exact normal_log _ _
  constructor
  · intro H
    have ha := H.ac.trans hn
    have hi := (M.cross_integrable r).congr (ha hl.symm)
    exact ⟨ha, (H.finite.add hi).congr (llr_chain H.ac hn)⟩
  · rintro ⟨ha, hi⟩
    have h := ha.trans hn'
    have hq := (M.cross_integrable r).congr (ha hl.symm)
    refine ⟨h, (hi.sub hq).congr ?_⟩
    filter_upwards [llr_chain h hn] with x hx
    exact sub_eq_of_eq_add hx.symm

theorem cost_eq (N : Spherical ν r) (hr : 0 < r) (H : FiniteCost μ ν) :
    cost μ ν = normalH d r - entropy μ := by
  have e := N.eq_normal (t := r) hr rfl
  have hn : ν ≪ volume := e.symm ▸ normal_ac d r
  have hl : logDensity ν =ᵐ[volume] logKernel r := by rw [e]; exact normal_log _ _
  have eq : logDensity ν =ᵐ[μ] logKernel r := (H.ac.trans hn) hl
  have hi := (M.cross_integrable r).congr eq.symm
  have h := integral_congr_ae (llr_chain H.ac hn)
  rw [integral_add H.finite hi, integral_congr_ae eq, M.cross hr] at h
  unfold cost entropy
  linarith

end Matched

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem Spherical.entropy_eq (N : Spherical ν r) (hr : 0 < r) :
    entropy ν = normalH d r := by
  have e := N.eq_normal (t := r) hr rfl
  have hn : ν ≪ volume := e.symm ▸ normal_ac d r
  have hl : logDensity ν =ᵐ[volume] logKernel r := by rw [e]; exact normal_log _ _
  rw [entropy, integral_congr_ae (hn hl), N.matched.cross hr, neg_neg]

theorem initial_cost (M : Matched μ 1) (N : Spherical ν 1) (H : FiniteEntropy μ) :
    FiniteCost μ ν ∧ cost μ ν = entropy ν - entropy μ := by
  have h := (M.cost_iff N zero_lt_one).mpr H
  exact ⟨h, by rw [M.cost_eq N zero_lt_one h, N.entropy_eq zero_lt_one]⟩

theorem projected_entropy (M : Matched μ 1) (N : Spherical ν 1) (H : FiniteEntropy μ)
    {m : ℕ} {J : Matrix (Fin m) (Fin d) ℝ} (hJ : J * Jᵀ = 1) :
    FiniteEntropy (μ.map J.mulVec) := by
  have hm := (continuous_applyMatrix J).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) hm.aemeasurable
  exact ((M.project hJ).cost_iff (N.project hJ) zero_lt_one).mp
    (((initial_cost M N H).1.map hm).1)

end GaussianWave

end

/-!
# The endpoint bounds in Lemma 5.3 under covariance matching

These proofs concern the actual entropy, including at the unheated endpoint.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

variable {d : ℕ} {μ ν γ : Measure (Vec d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]

theorem FiniteEntropy.test (h : FiniteEntropy ν) {φ : Vec d → ℝ}
    (hi : Integrable φ ν) (he : Integrable (fun x => Real.exp (φ x)))
    (hn : (∫ x, Real.exp (φ x)) = 1) :
    (∫ x, φ x ∂ν) ≤ -entropy ν := by
  have hi' : Integrable (fun x => φ x - logDensity ν x) ν := hi.sub h.2
  have hI := hi'.add (integrable_const (1:ℝ))
  have hl := integral_mono ((integrable_rnDeriv_smul_iff h.1).mpr hI) he
    (fun x => variational_point _ _ ENNReal.toReal_nonneg)
  rw [integral_rnDeriv_smul h.1, hn] at hl
  simp only [Pi.add_apply] at hl
  rw [integral_add hi' (integrable_const _), integral_sub hi h.2,
    integral_const, show ν.real univ = 1 by simp, one_smul] at hl
  unfold entropy
  linarith

theorem entropy_conv_lower (hν : FiniteEntropy ν) (hk : FiniteEntropy (μ ∗ ν))
    {f : Vec d → ℝ} {s : Vec d → Vec d} (D : PositiveDensity (μ ∗ ν) f s) :
    entropy ν ≤ entropy (μ ∗ ν) := by
  have hf := D.integrable
  have hi : Integrable (fun z => Real.log (f z)) (μ ∗ ν) := hk.2.congr (D.ac D.log_eq)
  have hprod : Integrable (fun p : Vec d × Vec d => Real.log (f (p.1 + p.2))) (μ.prod ν) :=
    hi.comp_measurable measurable_add
  have he (x : Vec d) : Integrable (fun y => Real.exp (Real.log (f (x+y)))) := by
    simp_rw [Real.exp_log (D.positive _)]
    exact (measurePreserving_add_left volume x).integrable_comp_of_integrable hf
  have hn (x : Vec d) : (∫ y, Real.exp (Real.log (f (x+y)))) = 1 := by
    simp_rw [Real.exp_log (D.positive _)]
    rw [integral_add_left_eq_self]
    simpa using (D.integrate (fun _ => 1)).symm
  have h := integral_mono_ae hprod.integral_prod_left (integrable_const (-entropy ν))
    (hprod.prod_right_ae.mono fun x hx => hν.test hx (he x) (hn x))
  rw [D.entropy_eq, integral_conv hi]
  simpa only [integral_const, show μ.real univ = 1 by simp, one_smul,
    le_neg, neg_le_neg_iff] using h

variable {t : ℝ}

theorem heat_cost (M : Matched μ 1) (N : Spherical γ 1) (H : FiniteEntropy μ) (ht : 0 < t) :
    FiniteEntropy (hotLaw μ γ t) ∧
    cost (hotLaw μ γ t) (hotLaw γ γ t) = -relativeH d (hotEntropy μ γ) t := by
  have K := ((initial_cost M N H).1.heat γ t).1
  have hp : 0 < hotScale t := by unfold hotScale; positivity
  refine ⟨((M.hot N t).cost_iff (hot_wave N t) hp).mp K, ?_⟩
  rw [(M.hot N t).cost_eq (hot_wave N t) hp K, hotScale_val ht.le, normalH_ref _ ht.le,
    relativeH, hotEntropy, neg_sub]

theorem cold_bounds (M : Matched μ 1) (N : Spherical γ 1) (H : FiniteEntropy μ) :
    ColdBounds d (hotEntropy μ γ) (entropy γ - entropy μ) := by
  obtain ⟨K, e⟩ := initial_cost M N H
  have ac : γ ≪ volume := by
    rw [N.eq_normal (t := 1) zero_lt_one rfl]
    exact normal_ac d 1
  constructor
  · intro t ht
    rw [← e, ← (heat_cost M N H ht).2]
    exact (K.heat γ t).2
  · intro c hc
    rw [← e] at hc
    filter_upwards [K.heat_lsc ac γ hc, self_mem_nhdsWithin] with t ht ht'
    rw [← (heat_cost M N H ht').2]
    exact ht

theorem heat_upper (M : Matched μ 1) (N : Spherical γ 1) (H : FiniteEntropy μ) (ht : 0 < t) :
    relativeH d (hotEntropy μ γ) t ≤ 0 := by
  have h := ((initial_cost M N H).1.heat γ t).1.nonneg
  rw [(heat_cost M N H ht).2] at h
  exact neg_nonneg.mp h

theorem normal_entropy (d : ℕ) (ht : 0 < t) :
    FiniteEntropy (normal d t) ∧ entropy (normal d t) = normalH d t := by
  haveI := normal_prob d ht
  have S := normal_spherical d ht
  have hp := Real.toNNReal_pos.mpr ht
  have F : FiniteCost (normal d t) (normal d t) := by
    refine ⟨Measure.AbsolutelyContinuous.rfl, ?_⟩
    exact (integrable_zero _ _ _).congr (llr_self _).symm
  exact ⟨(S.matched.cost_iff S hp).mp F,
    by rw [S.entropy_eq hp, Real.coe_toNNReal _ ht.le]⟩

theorem hot_cov_identity (d : ℕ) (ht : 0 < t) :
    hotCov (1 : Cov d) t = 1 := by
  rw [hotCov, ← add_smul, show (1+t)⁻¹ + t/(1+t) = 1 by field_simp, one_smul]

theorem normal_difference (d : ℕ) (ht : 0 < t) :
    normalH d t - d * reference t = (d:ℝ)/2 * Real.log (t / (1+t)) := by
  rw [← normalH_ref d ht.le, normalH, normalH, Real.log_div ht.ne' (by positivity),
    Real.log_mul (x := 2 * Real.pi) (y := t) (by positivity) ht.ne',
    Real.log_mul (x := 2 * Real.pi) (y := 1+t) (by positivity) (by positivity)]
  ring

theorem hot_bounds (M : Matched μ 1) (N : Spherical γ 1) (H : FiniteEntropy μ)
    (D : ∀ t, 0 < t → ∃ f s, PositiveDensity (hotLaw μ γ t) f s) :
    HotBounds d (hotEntropy μ γ) 1 := by
  constructor
  · intro t ht
    haveI := normal_prob d ht
    obtain ⟨f, s, hD⟩ := D t ht
    have hK := (heat_cost M N H ht).1
    rw [N.hot_eq ht] at hK hD
    have h := entropy_conv_lower (normal_entropy d ht).1 hK hD
    rw [(normal_entropy d ht).2] at h
    rw [← normal_difference d ht, relativeH, hotEntropy, N.hot_eq ht]
    exact sub_le_sub_right h _
  · intro t ht
    rw [hot_cov_identity _ ht, Matrix.det_one, Real.log_one, zero_div]
    exact heat_upper M N H ht

/-- Remaining one-region input after proving both endpoint bounds. -/
def HeatRegular (μ γ : Measure (Vec d)) : Prop :=
  ∃ s : ℝ → Vec d → Vec d,
    (∀ t, 0 < t → ∃ f, PositiveDensity (hotLaw μ γ t) f (s t) ∧ SmoothLog f) ∧
    (∀ t, 0 < t → ScoreL2 (hotLaw μ γ t) (s t)) ∧
    DeBruijn (hotEntropy μ γ) (fun t => information (hotLaw μ γ t) (s t))

theorem HeatRegular.analytic (D : HeatRegular μ γ)
    (M : Matched μ 1) (N : Spherical γ 1) (H : FiniteEntropy μ) : Analytic μ γ := by
  obtain ⟨s, hs, h₂, hd⟩ := D
  exact ⟨s, ⟨hs, hd, hot_bounds M N H (fun t ht =>
    ⟨_, s t, (hs t ht).choose_spec.1⟩), cold_bounds M N H⟩, h₂⟩

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B} {l : ℝ}

theorem StarLaws.comparison_of_heat (P W : StarLaws G) (E : Expanding B) (R : G.Regular l)
    (M : ∀ a, Matched (P.μ a) 1) (N : ∀ a, Spherical (W.μ a) 1)
    (H : ∀ a, FiniteEntropy (P.μ a))
    (hs : ∀ a, HeatRegular (P.μ a) (W.μ a))
    (he : ∀ a i, HeatRegular (P.edgeLaw a i) (W.edgeLaw a i)) :
    P.delta ≤ W.delta ∧ (P.delta = W.delta ↔ ∀ a, P.μ a = W.μ a) := by
  apply P.star_comparison W (fun a => (hs a).analytic (M a) (N a) (H a)) _ E R M N
  intro a i
  have J := (G.star a).coisometry i
  exact (he a i).analytic ((M a).project J) ((N a).project J)
    (projected_entropy (M a) (N a) (H a) J)

end GaussianWave

end
