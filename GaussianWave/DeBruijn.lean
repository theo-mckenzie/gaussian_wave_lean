import GaussianWave.EntropyLimits
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

/-!
# Spatial differentiation of convolution against an arbitrary probability

The ambient Pi space has its usual supremum norm. The gradient below
represents the Fréchet derivative by the Euclidean dot product.
-/
namespace GaussianWave

variable {d : ℕ}

def euclideanDual : Vec d →L[ℝ] Vec d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := labelL
    map_add' := by
      intro v w
      ext x
      exact add_dotProduct v w x
    map_smul' := by
      intro c v
      ext x
      exact smul_dotProduct c v x }

def Gradient (g : Vec d → ℝ) (s : Vec d → Vec d) :=
  ∀ x, HasFDerivAt g (labelL (s x)) x

variable {g : Vec d → ℝ} {s : Vec d → Vec d}

theorem Gradient.line (h : Gradient g s) (x v : Vec d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => g (x + r • v)) (s (x + t • v) ⬝ᵥ v) t := by
  have hl : HasDerivAt (fun r : ℝ => x + r • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (h _).comp_hasDerivAt t hl

theorem Gradient.smooth {n : ℕ} (h : Gradient g s) (hs : ContDiff ℝ n s) :
    ContDiff ℝ (↑n + 1) g :=
  contDiff_succ_iff_hasFDerivAt.mpr ⟨fun x => euclideanDual (s x),
    euclideanDual.contDiff.comp hs, h⟩

def mix (μ : Measure (Vec d)) (g : Vec d → ℝ) (x : Vec d) :=
  ∫ y, g (x-y) ∂μ

def mixVec (μ : Measure (Vec d)) (s : Vec d → Vec d) (x : Vec d) :=
  fun i => mix μ (fun z => s z i) x

def UniformBound {E : Type*} [NormedAddCommGroup E] (g : Vec d → E) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C

theorem uniform_pi (h : ∀ i, UniformBound (fun z => s z i)) : UniformBound s := by
  choose C hc hb using h
  have hh : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hc i
  refine ⟨_, hh, fun x => (pi_norm_le_iff_of_nonneg hh).mpr fun i => ?_⟩
  exact (hb i x).trans (Finset.single_le_sum (f := C) (fun j _ => hc j) (Finset.mem_univ i))

variable (μ : Measure (Vec d)) [IsProbabilityMeasure μ]

theorem mix_integrable {E : Type*} [NormedAddCommGroup E] {f : Vec d → E}
    (hf : Continuous f) (hb : UniformBound f) (x : Vec d) :
    Integrable (fun y => f (x-y)) μ := by
  obtain ⟨C, _, hC⟩ := hb
  exact Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) C
    (Eventually.of_forall fun y => hC _)

theorem mix_cont (hg : Continuous g) (hb : UniformBound g) : Continuous (mix μ g) := by
  obtain ⟨C, _, hC⟩ := hb
  apply continuous_of_dominated (bound := fun _ => C)
  · exact fun _ => Continuous.aestronglyMeasurable (by fun_prop)
  · exact fun _ => Eventually.of_forall fun _ => hC _
  · exact integrable_const _
  · exact Eventually.of_forall fun _ => by fun_prop

theorem Gradient.mix (h : Gradient g s) (hg : Continuous g) (bg : UniformBound g)
    (hs : Continuous s) (bs : UniformBound s) : Gradient (GaussianWave.mix μ g) (mixVec μ s) := by
  intro x
  let F := fun w y => g (w-y)
  let D := fun w y : Vec d => euclideanDual (s (w-y))
  have hi := mix_integrable μ hs bs x
  obtain ⟨C, _, hC⟩ := bs
  have bd (w y : Vec d) : ‖D w y‖ ≤ ‖(euclideanDual (d := d))‖ * C :=
    (euclideanDual.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have hd (w y : Vec d) : HasFDerivAt (fun z => F z y) (D w y) w := by
    have e := (h (w-y)).comp w ((hasFDerivAt_id (𝕜 := ℝ) w).sub_const y)
    exact e
  have der := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (x₀ := x)
    (F := F) (F' := D) (bound := fun _ => ‖(euclideanDual (d := d))‖ * C)
    zero_lt_one (Eventually.of_forall fun w =>
      Continuous.aestronglyMeasurable (by unfold F; fun_prop)) (mix_integrable μ hg bg x)
    (Continuous.aestronglyMeasurable (by unfold D; fun_prop))
    (Eventually.of_forall fun y w _ => bd w y) (integrable_const _)
    (Eventually.of_forall fun y w _ => hd w y)
  have eq : mixVec μ s x = ∫ y, s (x-y) ∂μ := by
    funext i
    exact (ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hi
  rw [eq]
  have e : (∫ y, D x y ∂μ) = euclideanDual (∫ y, s (x-y) ∂μ) :=
    euclideanDual.integral_comp_comm hi
  rw [e] at der
  exact der

end GaussianWave

end

/-!
# Derivatives and heat equation of the Gaussian kernel
-/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
variable {d : ℕ} {t : ℝ}

def firstK (t : ℝ) (x : Vec d) (i : Fin d) := kernel t x * (-x i / t)

def secondK (t : ℝ) (i : Fin d) (x : Vec d) (j : Fin d) :=
  kernel t x * (x i * x j / t^2 - (if j = i then 1 else 0) / t)

def timeK (t : ℝ) (x : Vec d) :=
  kernel t x * ((x ⬝ᵥ x) / (2*t^2) - d / (2*t))

theorem firstK_vec (t : ℝ) (x : Vec d) :
    firstK t x = (-kernel t x / t) • x := by
  funext i
  rw [firstK, Pi.smul_apply, smul_eq_mul]
  ring

theorem secondK_vec (t : ℝ) (x : Vec d) (i : Fin d) :
    secondK t i x = (-x i / t) • firstK t x - (kernel t x / t) • (Pi.single i 1 : Vec d) := by
  funext j
  simp only [secondK, firstK, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split <;> ring

theorem quadratic_gradient (d : ℕ) :
    Gradient (fun x : Vec d => x ⬝ᵥ x) (fun x => (2:ℝ) • x) := by
  intro x
  have e (i : Fin d) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun i (x : Vec d) => x i * x i) (fun i _ => (e i).fun_mul (e i))
  convert h using 1
  ext v
  change (2:ℝ) • x ⬝ᵥ v = _
  simp only [Pi.smul_apply, dotProduct, smul_eq_mul,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem labelL_apply (v x : Vec d) : labelL v x = v ⬝ᵥ x := rfl

theorem kernel_gradient (d : ℕ) (t : ℝ) :
    Gradient (kernel (d := d) t) (firstK t) := by
  intro x
  have h := (((quadratic_gradient d x).fun_const_smul (2*t)⁻¹).const_sub
    (-(d:ℝ) / 2 * Real.log (2 * Real.pi * t)))
  have e : (fun y : Vec d => -(d:ℝ) / 2 * Real.log (2 * Real.pi * t) -
      (2*t)⁻¹ • (y ⬝ᵥ y)) = logKernel t := by
    funext y
    rw [logKernel, smul_eq_mul, div_eq_inv_mul (y ⬝ᵥ y)]
  rw [e] at h
  convert h.exp using 1
  ext v
  rw [firstK_vec]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    labelL_apply, smul_dotProduct,
    smul_eq_mul, kernel]
  ring

theorem firstK_gradient (t : ℝ) (i : Fin d) :
    Gradient (fun x => firstK t x i) (secondK t i) := by
  intro x
  have e := ((hasFDerivAt_apply (𝕜 := ℝ) i x).neg).fun_const_smul t⁻¹
  have eq : (fun y : Vec d => t⁻¹ • (- (fun z : Vec d => z i)) y) =
      (fun y => -y i / t) := by
    funext y
    rw [Pi.neg_apply, smul_eq_mul, div_eq_inv_mul]
  rw [eq] at e
  convert (kernel_gradient d t x).fun_mul e using 1
  ext v
  rw [secondK_vec]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.proj_apply,
    labelL_apply, sub_dotProduct,
    smul_dotProduct, single_dotProduct, smul_eq_mul]
  ring

theorem kernel_time (ht : 0 < t) (x : Vec d) :
    HasDerivAt (fun u => kernel u x) (timeK t x) t := by
  have h := ((((hasDerivAt_id' t).const_mul (2 * Real.pi)).log
    (by positivity)).const_mul (-(d:ℝ) / 2)).sub
      ((hasDerivAt_const t (x ⬝ᵥ x)).div ((hasDerivAt_id' t).const_mul 2) (by positivity))
  convert h.exp using 1
  simp only [timeK, kernel, logKernel, Pi.sub_apply, Pi.div_apply]
  field_simp
  ring

theorem kernel_heat (t : ℝ) (x : Vec d) :
    2 * timeK t x = ∑ i, secondK t i x i := by
  simp only [secondK, timeK, ↓reduceIte, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, dotProduct]
  ring

theorem firstK_cont (t : ℝ) : Continuous (firstK (d := d) t) := by
  have h := kernel_cont (d := d) t
  apply continuous_pi
  intro i
  unfold firstK
  fun_prop

theorem secondK_cont (t : ℝ) (i : Fin d) : Continuous (secondK t i) := by
  have h := kernel_cont (d := d) t
  apply continuous_pi
  intro j
  unfold secondK
  fun_prop

theorem timeK_cont (t : ℝ) : Continuous (timeK (d := d) t) := by
  have h := kernel_cont (d := d) t
  unfold timeK dotProduct
  fun_prop

end GaussianWave

end

/-!
# Gaussian domination on a compact positive time interval

A single wider Gaussian controls the spatial derivatives through order
two, the time derivative, and the noise second moment.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology

variable {d : ℕ} {a b t : ℝ}

theorem quadratic_nonneg (x : Vec d) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem entry_sq (x : Vec d) (i : Fin d) : x i * x i ≤ x ⬝ᵥ x :=
  Finset.single_le_sum (f := fun j => x j * x j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem entry_bound (x : Vec d) (i : Fin d) : |x i| ≤ 1 + x ⬝ᵥ x := by
  rw [abs_le]
  constructor <;> nlinarith [entry_sq x i, sq_nonneg (x i + 1), sq_nonneg (x i - 1)]

theorem entry_product (x : Vec d) (i j : Fin d) : |x i * x j| ≤ x ⬝ᵥ x := by
  rw [abs_le]
  constructor <;> nlinarith [entry_sq x i, entry_sq x j,
    sq_nonneg (x i + x j), sq_nonneg (x i - x j)]

def logHeight (d : ℕ) (t : ℝ) := -(d:ℝ) / 2 * Real.log (2 * Real.pi * t)

theorem height_anti (d : ℕ) (ha : 0 < a) (hat : a ≤ t) :
    logHeight d t ≤ logHeight d a := by
  apply mul_le_mul_of_nonpos_left _ (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (by norm_num))
  exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hat (by positivity))

theorem kernel_le_height (ht : 0 < t) (x : Vec d) :
    kernel t x ≤ Real.exp (logHeight d t) :=
  Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (quadratic_nonneg x) (by positivity)))

theorem kernel_bound (d : ℕ) (ht : 0 < t) : UniformBound (kernel (d := d) t) :=
  ⟨_, (Real.exp_pos _).le, fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _)]
    exact kernel_le_height ht x⟩

/-- Uniform majorization over all x, with one constant on [a,b]. -/
def Wider (a b : ℝ) (g : ℝ → Vec d → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x, |g t x| ≤ C * kernel (2*b) x

theorem quadratic_wider (d : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    Wider a b (fun t (x : Vec d) => (1 + x ⬝ᵥ x) * kernel t x) := by
  have hb := ha.trans_le hab
  let L := logHeight d a - logHeight d (2*b)
  refine ⟨(1+4*b) * Real.exp L, by positivity, ?_⟩
  intro t ht x
  have hp := ha.trans_le ht.1
  have hq := quadratic_nonneg x
  let q := x ⬝ᵥ x
  let u := q / (4*b)
  have hu : 0 ≤ u := div_nonneg hq (by positivity)
  have h₁ : 1 + q ≤ (1+4*b) * Real.exp u := by
    have e : 4*b*u = q := mul_div_cancel₀ _ (by positivity)
    nlinarith [Real.add_one_le_exp u, mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp u) (show 0 ≤ 4*b by positivity)]
  have h₂ : Real.exp u * kernel t x ≤ Real.exp L * kernel (2*b) x := by
    rw [kernel, kernel, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hx : q / (2*b) ≤ q / (2*t) :=
      div_le_div_of_nonneg_left hq (by positivity) (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
    have e : u + q/(2*(2*b)) = q/(2*b) := by unfold u; ring
    change u + (logHeight d t - q / (2*t)) ≤ L + (logHeight d (2*b) - q / (2*(2*b)))
    unfold L
    linarith [height_anti d ha ht.1]
  rw [abs_of_nonneg (mul_nonneg (by linarith) (kernel_pos _ _).le)]
  exact (mul_le_mul_of_nonneg_right h₁ (kernel_pos _ _).le).trans (by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem wider_of_ratio (ha : 0 < a) (hab : a ≤ b) (f : ℝ → Vec d → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ C * (1 + x ⬝ᵥ x)) :
    Wider a b (fun t x => kernel t x * f t x) := by
  obtain ⟨L, hL, hb⟩ := quadratic_wider d ha hab
  refine ⟨C*L, mul_nonneg hC hL, ?_⟩
  intro t ht x
  have p := kernel_pos t x
  have q := quadratic_nonneg x
  have e := hb t ht x
  rw [abs_of_nonneg (mul_nonneg (by linarith) p.le)] at e
  rw [abs_mul, abs_of_pos p, mul_comm (kernel t x)]
  exact (mul_le_mul_of_nonneg_right (h t ht x) p.le).trans (by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left e hC)

theorem first_wider (ha : 0 < a) (hab : a ≤ b) (i : Fin d) :
    Wider a b (fun t x => firstK t x i) := by
  apply wider_of_ratio ha hab (fun t x => -x i / t) a⁻¹ (by positivity)
  intro t ht x
  have hp := ha.trans_le ht.1
  rw [abs_div, abs_neg, abs_of_pos hp, ← div_eq_inv_mul]
  exact div_le_div₀ (by linarith [quadratic_nonneg x]) (entry_bound x i) ha ht.1

theorem second_wider (ha : 0 < a) (hab : a ≤ b) (i j : Fin d) :
    Wider a b (fun t x => secondK t i x j) := by
  apply wider_of_ratio ha hab (fun t x => x i * x j / t^2 - (if j = i then 1 else 0) / t)
    ((a^2)⁻¹ + a⁻¹) (by positivity)
  intro t ht x
  have hp := ha.trans_le ht.1
  have hq := quadratic_nonneg x
  apply (abs_sub _ _).trans
  rw [add_mul, abs_div, abs_div, abs_of_pos hp, abs_of_pos (sq_pos_of_pos hp),
    ← div_eq_inv_mul, ← div_eq_inv_mul]
  refine add_le_add (div_le_div₀ (by linarith) ((entry_product x i j).trans (by linarith))
    (by positivity) (pow_le_pow_left₀ ha.le ht.1 _)) ?_
  apply div_le_div₀ (by linarith) _ ha ht.1
  split <;> simp only [abs_zero, abs_one] <;> linarith

theorem time_wider (d : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    Wider a b (timeK (d := d)) := by
  apply wider_of_ratio ha hab (fun t x => (x ⬝ᵥ x) / (2*t^2) - (d:ℝ)/(2*t))
    ((2*a^2)⁻¹ + d / (2*a)) (by positivity)
  intro t ht x
  have hp := ha.trans_le ht.1
  have hq := quadratic_nonneg x
  apply (abs_sub _ _).trans
  rw [add_mul, abs_of_nonneg (div_nonneg hq (by positivity)),
    abs_of_nonneg (show 0 ≤ (d:ℝ) / (2*t) by positivity), ← div_eq_inv_mul]
  refine add_le_add (div_le_div₀ (by linarith) (by linarith) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ht.1 _) (by positivity))) ?_
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity)
    (mul_le_mul_of_nonneg_left ht.1 (show (0:ℝ) ≤ 2 by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))

theorem Wider.bounded {g : ℝ → Vec d → ℝ} (hs : Wider a b g) (hb : 0 < b)
    (ht : t ∈ Icc a b) : UniformBound (g t) := by
  obtain ⟨C, hC, H⟩ := hs
  refine ⟨C * Real.exp (logHeight d (2*b)), by positivity, ?_⟩
  intro x
  exact (H t ht x).trans (mul_le_mul_of_nonneg_left (kernel_le_height (by positivity) x) hC)

theorem first_bound (d : ℕ) (ht : 0 < t) : UniformBound (firstK (d := d) t) :=
  uniform_pi fun i => (first_wider ht le_rfl i).bounded ht (left_mem_Icc.mpr le_rfl)

theorem second_bound (ht : 0 < t) (i : Fin d) : UniformBound (secondK t i) :=
  uniform_pi fun j => (second_wider ht le_rfl i j).bounded ht (left_mem_Icc.mpr le_rfl)

theorem time_bound (d : ℕ) (ht : 0 < t) : UniformBound (timeK (d := d) t) :=
  (time_wider d ht le_rfl).bounded ht (left_mem_Icc.mpr le_rfl)

end GaussianWave

end

/-!
# Gaussian smoothing of arbitrary probability measures

We identify the actual density by Fubini and translation, differentiate
under the integral, and obtain twice continuous differentiability in space.
-/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

variable {d : ℕ} {t a b : ℝ} (μ : Measure (Vec d)) [IsProbabilityMeasure μ]
  {γ : Measure (Vec d)} [IsProbabilityMeasure γ]

def densityAt (t : ℝ) := mix μ (kernel t)
def firstAt (t : ℝ) := mixVec μ (firstK t)
def secondAt (t : ℝ) (i : Fin d) := mixVec μ (secondK t i)
def timeAt (t : ℝ) := mix μ (timeK t)
def scoreAt (t : ℝ) (z : Vec d) := (densityAt μ t z)⁻¹ • firstAt μ t z

theorem kernel_shift (ht : 0 < t) (x : Vec d) :
    Integrable (fun y => kernel t (x-y)) μ :=
  mix_integrable μ (kernel_cont t) (kernel_bound d ht) x

theorem density_pos (ht : 0 < t) (x : Vec d) : 0 < densityAt μ t x := by
  have e : Function.support (fun y => kernel t (x-y)) = univ :=
    eq_univ_of_forall fun y => (kernel_pos t _).ne'
  apply (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun y => (kernel_pos t _).le) (kernel_shift μ ht x)).mpr
  rw [e, measure_univ]
  exact zero_lt_one

theorem density_law (N : Spherical γ 1) (ht : 0 < t) :
    hotLaw μ γ t = volume.withDensity (fun x => ENNReal.ofReal (densityAt μ t x)) := by
  haveI := normal_prob d ht
  have hD (x : Vec d) : ENNReal.ofReal (densityAt μ t x) =
      ∫⁻ y, ENNReal.ofReal (kernel t (x-y)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (kernel_shift μ ht x)
      (Eventually.of_forall fun _ => (kernel_pos _ _).le)
  ext A hA
  rw [N.hot_eq ht, Measure.conv, Measure.map_apply measurable_add hA,
    Measure.prod_apply (measurable_add hA), withDensity_apply _ hA]
  simp_rw [hD]
  have hm : Measurable (Function.uncurry
      (fun x y : Vec d => ENNReal.ofReal (kernel t (x-y)))) :=
    ((kernel_cont t).measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro y
  change normal d t ((fun z => y+z) ⁻¹' A) = _
  have hpre := (measurable_const.add measurable_id : Measurable (fun z => y+z)) hA
  rw [normal, withDensity_apply _ hpre, ← lintegral_indicator hpre,
    ← lintegral_indicator hA]
  conv_rhs => rw [← lintegral_add_left_eq_self _ y]
  apply lintegral_congr
  intro z
  simp only [indicator, mem_preimage]
  simp [add_comm y z]
  rfl

theorem density_gradient (ht : 0 < t) :
    Gradient (densityAt μ t) (firstAt μ t) :=
  (kernel_gradient d t).mix μ (kernel_cont t) (kernel_bound d ht)
    (firstK_cont t) (first_bound d ht)

theorem first_gradient (ht : 0 < t) (i : Fin d) :
    Gradient (fun z => firstAt μ t z i) (secondAt μ t i) := by
  have h₁ := continuous_pi_iff.mp (firstK_cont (d := d) t) i
  have h₂ := (first_wider ht le_rfl i).bounded ht (left_mem_Icc.mpr le_rfl)
  exact (firstK_gradient t i).mix μ h₁ h₂ (secondK_cont t i) (second_bound ht i)

theorem second_cont (ht : 0 < t) (i : Fin d) : Continuous (secondAt μ t i) := by
  apply continuous_pi
  intro j
  exact mix_cont μ (continuous_pi_iff.mp (secondK_cont t i) j)
    ((second_wider ht le_rfl i j).bounded ht (left_mem_Icc.mpr le_rfl))

theorem first_smooth (ht : 0 < t) : ContDiff ℝ 1 (firstAt μ t) := by
  apply contDiff_pi.mpr
  intro i
  exact (first_gradient μ ht i).smooth (n := 0)
    (by simpa using second_cont μ ht i)

theorem density_smooth (ht : 0 < t) : ContDiff ℝ 2 (densityAt μ t) :=
  (density_gradient μ ht).smooth (n := 1) (first_smooth μ ht)

theorem density_log_smooth (ht : 0 < t) : SmoothLog (densityAt μ t) :=
  (density_smooth μ ht).log fun x => (density_pos μ ht x).ne'

theorem positive_heat (N : Spherical γ 1) (ht : 0 < t) :
    PositiveDensity (hotLaw μ γ t) (densityAt μ t) (scoreAt μ t) := by
  refine ⟨density_law μ N ht, density_pos μ ht, (density_smooth μ ht).continuous, ?_, ?_⟩
  · exact ((density_smooth μ ht).continuous.inv₀ fun x => (density_pos μ ht x).ne').smul
      (first_smooth μ ht).continuous
  · intro z v u
    have h := ((density_gradient μ ht).line z v u).log (density_pos μ ht _).ne'
    rw [scoreAt, smul_dotProduct, smul_eq_mul, ← div_eq_inv_mul]
    exact h

end GaussianWave

end

/-!
# The heat equation and integrable bounds for the mixed density
-/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

variable {d : ℕ} {t a b : ℝ} (μ : Measure (Vec d)) [IsProbabilityMeasure μ]
  {γ : Measure (Vec d)} [IsProbabilityMeasure γ]

theorem Wider.mixed {g : ℝ → Vec d → ℝ} (h : Wider a b g) (hb : 0 < b)
    (hg : ∀ t, Continuous (g t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x,
      |mix μ (g t) x| ≤ C * densityAt μ (2*b) x := by
  obtain ⟨C, hC, hl⟩ := h
  refine ⟨C, hC, ?_⟩
  intro u hu x
  have hi := mix_integrable μ (hg u) ((show Wider a b g from ⟨C,hC,hl⟩).bounded hb hu) x
  rw [mix, densityAt, mix, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono hi.abs
    ((kernel_shift μ (by positivity) x).const_mul C) (fun y => hl u hu _))

theorem slab_ball (ht : 0 < t) {u : ℝ} (hu : u ∈ Metric.ball t (t/2)) :
    u ∈ Icc (t/2) (2*t) := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
  constructor <;> linarith

theorem density_time (ht : 0 < t) (x : Vec d) :
    HasDerivAt (fun u => densityAt μ u x) (timeAt μ t x) t := by
  obtain ⟨C, _, hc⟩ := time_wider d (show 0 < t/2 by positivity) (b := 2*t) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun u y => kernel u (x-y)) (F' := fun u y => timeK u (x-y))
    (x₀ := t) (bound := fun y => C * kernel (2*(2*t)) (x-y)) (half_pos ht)
    (Eventually.of_forall fun u => ((kernel_cont u).comp
      (continuous_const.sub continuous_id')).aestronglyMeasurable)
    (kernel_shift μ ht x) ((timeK_cont t).comp
      (continuous_const.sub continuous_id')).aestronglyMeasurable
    (Eventually.of_forall fun y u hu => hc u (slab_ball ht hu) _)
    ((kernel_shift μ (by positivity) x).const_mul C)
    (Eventually.of_forall fun y u hu =>
      kernel_time ((half_pos ht).trans_le (slab_ball ht hu).1) (x-y))
  exact h.2

theorem first_shift (ht : 0 < t) (x : Vec d) (i : Fin d) :
    Integrable (fun y => firstK t (x-y) i) μ :=
  mix_integrable μ (continuous_pi_iff.mp (firstK_cont t) i)
    ((first_wider ht le_rfl i).bounded ht (left_mem_Icc.mpr le_rfl)) x

theorem second_shift (ht : 0 < t) (x : Vec d) (i j : Fin d) :
    Integrable (fun y => secondK t i (x-y) j) μ :=
  mix_integrable μ (continuous_pi_iff.mp (secondK_cont t i) j)
    ((second_wider ht le_rfl i j).bounded ht (left_mem_Icc.mpr le_rfl)) x

theorem heat_equation (ht : 0 < t) (z : Vec d) :
    2 * timeAt μ t z = ∑ i, secondAt μ t i z i := by
  unfold timeAt secondAt mixVec mix
  rw [← integral_const_mul, ← integral_finset_sum _ (fun i _ => second_shift μ ht z i i)]
  exact integral_congr_ae (Eventually.of_forall fun _ => kernel_heat _ _)

theorem time_cont (ht : 0 < t) : Continuous (timeAt μ t) :=
  mix_cont μ (timeK_cont t) (time_bound d ht)

theorem first_cont (ht : 0 < t) (i : Fin d) :
    Continuous (fun x => firstAt μ t x i) :=
  continuous_pi_iff.mp (first_smooth μ ht).continuous i

theorem second_cont_entry (ht : 0 < t) (i j : Fin d) :
    Continuous (fun x => secondAt μ t i x j) :=
  continuous_pi_iff.mp (second_cont μ ht i) j

theorem Wider.integrable_mix {g : ℝ → Vec d → ℝ} (h : Wider t t g) (ht : 0 < t)
    (hg : ∀ t, Continuous (g t)) (N : Spherical γ 1) :
    Integrable (mix μ (g t)) := by
  obtain ⟨C, _, hC⟩ := h.mixed μ ht hg
  have hi := (positive_heat μ N (show 0 < 2*t by positivity)).integrable
  exact (hi.const_mul C).mono'
    (mix_cont μ (hg t) (h.bounded ht (left_mem_Icc.mpr le_rfl))).aestronglyMeasurable
    (Eventually.of_forall (hC t (left_mem_Icc.mpr le_rfl)))

theorem first_integrable (N : Spherical γ 1) (ht : 0 < t) (i : Fin d) :
    Integrable (fun z => firstAt μ t z i) :=
  (first_wider ht le_rfl i).integrable_mix μ ht
    (fun u => continuous_pi_iff.mp (firstK_cont u) i) N

theorem second_integrable (N : Spherical γ 1) (ht : 0 < t) (i j : Fin d) :
    Integrable (fun z => secondAt μ t i z j) :=
  (second_wider ht le_rfl i j).integrable_mix μ ht
    (fun u => continuous_pi_iff.mp (secondK_cont u i) j) N

end GaussianWave

end

/-!
# The score is the conditional mean of minus the scaled Gaussian noise

The proof is on the independent product space itself. L² and the bound
I(t) ≤ d/t will follow from conditional variance.
-/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology

variable {d : ℕ} {t : ℝ} (μ : Measure (Vec d)) [IsProbabilityMeasure μ]
  {γ : Measure (Vec d)} [IsProbabilityMeasure γ]

def noiseScore (t : ℝ) (p : Vec d × Vec d) : Vec d :=
  (-(Real.sqrt t)⁻¹) • p.2

theorem noise_square (N : Spherical γ 1) (t : ℝ) :
    ScoreL2 (μ.prod γ) (noiseScore t) := by
  intro i
  exact ((N.matched.coordinates i).comp_snd μ).const_mul _

theorem normal_integrable {g : Vec d → ℝ} (t : ℝ) :
    Integrable g (normal d t) ↔ Integrable (fun x => kernel t x * g x) := by
  rw [normal, integrable_withDensity_iff_integrable_smul'
    (kernel_cont t).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (kernel_pos _ _).le, smul_eq_mul]

theorem integrable_firstK (ht : 0 < t) (i : Fin d) : Integrable (fun x => firstK t x i) := by
  haveI := normal_prob d ht
  have h := ((normal_spherical d ht).matched.coordinates i).integrable (by norm_num)
  exact (normal_integrable t (g := fun x => -x i / t)).mp (h.neg.div_const t)

theorem mix_swap {g : Vec d → ℝ} (hg : Continuous g) (hi : Integrable g) (A : Set (Vec d)) :
    (∫ x in A, mix μ g x) = ∫ y, (∫ x in A, g (x-y)) ∂μ := by
  have h : Integrable (Function.uncurry (fun y x => g (x-y))) (μ.prod volume) := by
    refine (integrable_prod_iff (Continuous.aestronglyMeasurable
      (by unfold Function.uncurry; fun_prop))).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun y =>
        (measurePreserving_sub_right volume y).integrable_comp_of_integrable hi
    · change Integrable (fun y => ∫ x, ‖g (x-y)‖) μ
      have e (y : Vec d) : (∫ x, ‖g (x-y)‖) = ∫ x, ‖g x‖ :=
        integral_sub_right_eq_self (fun z => ‖g z‖) y
      simp_rw [e]
      exact integrable_const _
  have hA : Integrable (Function.uncurry (fun y x => g (x-y))) (μ.prod (volume.restrict A)) := by
    rw [show μ.prod (volume.restrict A) = (μ.prod volume).restrict (univ ×ˢ A) by
      rw [← Measure.prod_restrict, Measure.restrict_univ]]
    exact h.integrableOn
  exact (integral_integral_swap hA).symm

theorem noise_test (N : Spherical γ 1) (ht : 0 < t) (i : Fin d)
    {A : Set (Vec d)} (hA : MeasurableSet A) :
    (∫ p in (noisy t) ⁻¹' A, noiseScore t p i ∂μ.prod γ) =
    ∫ z in A, firstAt μ t z i := by
  let X := noisy (d := d) t
  have hi := (noise_square μ N t i).integrable (by norm_num)
  have hX := (measurable_noisy t) hA
  rw [← integral_indicator hX, integral_prod _ (hi.indicator hX)]
  change _ = ∫ z in A, mix μ (fun x => firstK t x i) z
  rw [mix_swap μ (continuous_pi_iff.mp (firstK_cont t) i) (integrable_firstK ht i)]
  apply integral_congr_ae
  filter_upwards with y
  let g : Vec d → ℝ := fun w => A.indicator (fun z => -(z-y) i / t) (y+w)
  have hm : Measurable g := by
    have h : Measurable (fun z : Vec d => -(z-y) i / t) := by fun_prop
    exact (h.indicator hA).comp (measurable_const.add measurable_id)
  calc
    _ = ∫ w, g w ∂normal d t := by
      rw [← N.scale ht, integral_map (by fun_prop) hm.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with w
      change ((X ⁻¹' A).indicator (fun p => noiseScore t p i) (y,w)) = _
      have e : noiseScore t (y,w) i = -(y + Real.sqrt t • w - y) i / t := by
        rw [noiseScore, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
        have hp := Real.sqrt_pos.mpr ht
        field_simp
        nlinarith [congrArg (fun a => a * w i) (Real.sq_sqrt ht.le)]
      by_cases h : y + Real.sqrt t • w ∈ A
      · rw [indicator_of_mem (show (y,w) ∈ X ⁻¹' A from h), e]
        simp [g,h]
      · rw [indicator_of_notMem (show (y,w) ∉ X ⁻¹' A from h)]
        simp [g,h]
    _ = _ := by
      rw [normal_integrate, ← integral_indicator hA]
      conv_rhs => rw [← integral_add_left_eq_self _ y]
      apply integral_congr_ae
      filter_upwards with w
      by_cases h : y + w ∈ A <;> simp [g, h, firstK]

theorem density_score (ht : 0 < t) (x : Vec d) (i : Fin d) :
    densityAt μ t x * scoreAt μ t x i = firstAt μ t x i := by
  rw [scoreAt, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (density_pos μ ht x).ne']

theorem projected_noise (N : Spherical γ 1) (ht : 0 < t) :
    Projected (μ.prod γ) (MeasurableSpace.comap (noisy t) inferInstance)
      (noiseScore t) (scoreAt μ t ∘ noisy t) := by
  have D := positive_heat μ N ht
  refine projected_of_integrals (measurable_noisy t)
    (fun i => (noise_square μ N t i).integrable (by norm_num)) ?_
    (fun i => (measurable_pi_apply i).comp D.continuous_score.measurable) ?_
  · intro i
    rw [← hotLaw_prod, D.integrable_iff]
    simp_rw [density_score μ ht]
    exact first_integrable μ N ht i
  · intro i A hA
    rw [← hotLaw_prod, D.integrate_set _ hA, noise_test μ N ht i hA]
    simp_rw [density_score μ ht]

theorem score_square (N : Spherical γ 1) (ht : 0 < t) :
    ScoreL2 (hotLaw μ γ t) (scoreAt μ t) := by
  have h := (projected_noise μ N ht).l2 (noise_square μ N t)
  have hc := (positive_heat μ N ht).continuous_score
  intro i
  rw [hotLaw_prod]
  exact (memLp_map_measure_iff (continuous_pi_iff.mp hc i).aestronglyMeasurable
    (measurable_noisy t).aemeasurable).mpr (h i)

theorem noise_trace (N : Spherical γ 1) (ht : 0 < t) :
    (∫ p, noiseScore t p ⬝ᵥ noiseScore t p ∂μ.prod γ) = d / t := by
  have h := noise_square μ N t
  rw [integral_prod_symm _ (h.dot h)]
  have e (x y : Vec d) : noiseScore t (x,y) ⬝ᵥ noiseScore t (x,y) = (y ⬝ᵥ y) / t := by
    rw [noiseScore, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hh := Real.sqrt_pos.mpr ht
    field_simp
    simp [Real.sq_sqrt ht.le, mul_comm]
  simp_rw [e, integral_const, show μ.real univ = 1 by simp, one_smul]
  rw [integral_div, N.matched.trace, NNReal.coe_one, mul_one]

theorem information_bound (N : Spherical γ 1) (ht : 0 < t) :
    information (hotLaw μ γ t) (scoreAt μ t) ≤ d / t := by
  have h := (projected_noise μ N ht).variance (noise_square μ N t) 1 (transpose_one)
  simp_rw [energy_one, Function.comp_apply] at h
  rw [noise_trace μ N ht] at h
  have hc := (positive_heat μ N ht).continuous_score
  rw [information, hotLaw_prod, integral_map (measurable_noisy _).aemeasurable]
  · apply sub_nonneg.mp
    rw [← h]
    exact integral_nonneg (fun _ => quadratic_nonneg _)
  · apply Continuous.aestronglyMeasurable
    unfold dotProduct
    fun_prop

end GaussianWave

end

/-!
# Uniform logarithmic envelope from the second moment

Jensen's inequality for exp gives the lower bound on the density directly.
No regularity or density of the initial measure is required.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology

variable {d : ℕ} {μ γ : Measure (Vec d)} {a b t : ℝ}

def SecondMoment (μ : Measure (Vec d)) := Integrable (fun x => x ⬝ᵥ x) μ

def moment (μ : Measure (Vec d)) := ∫ x, x ⬝ᵥ x ∂μ

theorem moment_nonneg (μ : Measure (Vec d)) : 0 ≤ moment μ :=
  integral_nonneg quadratic_nonneg

theorem quadratic_cont (d : ℕ) : Continuous (fun x : Vec d => x ⬝ᵥ x) :=
  continuous_iff_continuousAt.mpr fun x => (quadratic_gradient d x).continuousAt

theorem quadratic_sub (x y : Vec d) :
    (x-y) ⬝ᵥ (x-y) ≤ 2 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  have h := quadratic_nonneg (x+y)
  rw [add_dotProduct, dotProduct_add, dotProduct_add] at h
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
  linarith

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]

theorem SecondMoment.heat (H : SecondMoment μ) (N : Spherical γ 1) (t : ℝ) :
    SecondMoment (hotLaw μ γ t) := by
  rw [SecondMoment, hotLaw_prod,
    integrable_map_measure (quadratic_cont _).aestronglyMeasurable (measurable_noisy t).aemeasurable]
  have hi : Integrable (fun p : Vec d × Vec d =>
      2 * (p.1 ⬝ᵥ p.1 + (Real.sqrt t)^2 * (p.2 ⬝ᵥ p.2))) (μ.prod γ) :=
    ((Integrable.comp_fst H γ).add
      ((N.matched.quadratic.comp_snd μ).const_mul _)).const_mul _
  apply hi.mono' (((quadratic_cont d).measurable.comp (measurable_noisy t)).aestronglyMeasurable)
  filter_upwards with p
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (quadratic_nonneg _)]
  have h := quadratic_sub p.1 (-(Real.sqrt t • p.2))
  rw [sub_neg_eq_add, neg_dotProduct, dotProduct_neg, neg_neg, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at h
  exact h

theorem SecondMoment.shift (H : SecondMoment μ) (x : Vec d) :
    Integrable (fun y => (x-y) ⬝ᵥ (x-y)) μ := by
  apply (((integrable_const (x ⬝ᵥ x)).add H).const_mul (2:ℝ)).mono'
    (((quadratic_cont d).comp (continuous_const.sub continuous_id')).aestronglyMeasurable)
  filter_upwards with y
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (quadratic_nonneg _)]
  exact quadratic_sub x y

theorem height_upper (μ : Measure (Vec d)) [IsProbabilityMeasure μ]
    (ht : 0 < t) (x : Vec d) : Real.log (densityAt μ t x) ≤ logHeight d t := by
  rw [← Real.exp_le_exp, Real.exp_log (density_pos μ ht _)]
  have h := integral_mono (kernel_shift μ ht x) (integrable_const (Real.exp (logHeight d t)))
    (fun y => kernel_le_height ht (x-y))
  simpa [densityAt, mix] using h

theorem log_jensen (H : SecondMoment μ) (ht : 0 < t) (x : Vec d) :
    (∫ y, logKernel t (x-y) ∂μ) ≤ Real.log (densityAt μ t x) := by
  have hp := density_pos μ ht x
  let c := Real.log (densityAt μ t x)
  have hi : Integrable (fun y => logKernel t (x-y)) μ :=
    (integrable_const _).sub ((H.shift x).div_const _)
  have hl : Integrable (fun y => logKernel t (x-y) - c) μ := hi.sub (integrable_const c)
  have h := integral_mono (hl.add (integrable_const (1:ℝ)))
    ((kernel_shift μ ht x).div_const (densityAt μ t x)) (fun y => by
      have h' := Real.add_one_le_exp (logKernel t (x-y) - c)
      rw [Real.exp_sub, show Real.exp c = densityAt μ t x from Real.exp_log hp] at h'
      exact h')
  simp only [Pi.add_apply] at h
  rw [integral_add hl (integrable_const _), integral_sub hi (integrable_const _),
    integral_const, integral_const, integral_div, show μ.real univ = 1 by simp,
    one_smul, one_smul, show (∫ y, kernel t (x-y) ∂μ) = densityAt μ t x from rfl,
    div_self hp.ne'] at h
  change _ ≤ c
  linarith

theorem height_lower (H : SecondMoment μ) (ht : 0 < t) (x : Vec d) :
    logHeight d t - (x ⬝ᵥ x + moment μ)/t ≤ Real.log (densityAt μ t x) := by
  refine le_trans ?_ (log_jensen H ht x)
  have hi : Integrable (fun y => x ⬝ᵥ x + y ⬝ᵥ y) μ := (integrable_const _).add H
  have h := integral_mono (H.shift x) (hi.const_mul 2) (quadratic_sub x)
  rw [integral_const_mul, integral_add (integrable_const _) H, integral_const,
    show μ.real univ = 1 by simp, one_smul] at h
  change _ ≤ 2 * (x ⬝ᵥ x + moment μ) at h
  unfold logKernel
  rw [integral_sub (integrable_const _) ((H.shift x).div_const _), integral_const,
    show μ.real univ = 1 by simp, one_smul, integral_div]
  apply sub_le_sub_left
  exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2*t)).trans (by field_simp; exact le_rfl)

def envelope (μ : Measure (Vec d)) (a b : ℝ) (x : Vec d) :=
  |logHeight d a| + |logHeight d b| + (x ⬝ᵥ x + moment μ) / a + 1

omit [IsProbabilityMeasure μ] in
theorem envelope_integrable {ρ : Measure (Vec d)} [IsProbabilityMeasure ρ]
    (H : SecondMoment ρ) (μ : Measure (Vec d)) (a b : ℝ) : Integrable (envelope μ a b) ρ :=
  ((integrable_const _).add ((Integrable.add H (integrable_const _)).div_const _)).add
    (integrable_const _)

theorem log_bounds (H : SecondMoment μ) (ha : 0 < a) (ht : t ∈ Icc a b) (x : Vec d) :
    |Real.log (densityAt μ t x)| + 1 ≤ envelope μ a b x := by
  have hp := ha.trans_le ht.1
  have hq := add_nonneg (quadratic_nonneg x) (moment_nonneg μ)
  have hl := height_lower H hp x
  have hu := height_upper μ hp x
  have h₁ := height_anti d ha ht.1
  have h₂ := height_anti d hp ht.2
  have h₃ := div_le_div_of_nonneg_left hq ha ht.1
  have h₄ := div_nonneg hq ha.le
  have h₅ := le_abs_self (logHeight d a)
  have h₆ := neg_le_abs (logHeight d b)
  unfold envelope
  apply add_le_add_right
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (logHeight d a), abs_nonneg (logHeight d b)]

theorem log_plus (H : SecondMoment μ) (ha : 0 < a) (ht : t ∈ Icc a b) (x : Vec d) :
    |Real.log (densityAt μ t x) + 1| ≤ envelope μ a b x := by
  have h := abs_add_le (Real.log (densityAt μ t x)) 1
  rw [abs_one] at h
  exact h.trans (log_bounds H ha ht x)

theorem heat_finite (H : SecondMoment μ) (N : Spherical γ 1) (ht : 0 < t) :
    FiniteEntropy (hotLaw μ γ t) := by
  have D := positive_heat μ N ht
  have h := envelope_integrable (H.heat N t) μ t t
  refine ⟨D.ac, ?_⟩
  have hi : Integrable (fun x => Real.log (densityAt μ t x)) (hotLaw μ γ t) := by
    apply h.mono' (D.continuous.measurable.log.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right zero_le_one).trans
      (log_bounds H ht (left_mem_Icc.mpr le_rfl) x)
  exact hi.congr (D.ac D.log_eq.symm)

theorem envelope_density (H : SecondMoment μ) (N : Spherical γ 1) (a b : ℝ) (ht : 0 < t) :
    Integrable (fun x => densityAt μ t x * envelope μ a b x) :=
  ((positive_heat μ N ht).integrable_iff _).mp (envelope_integrable (H.heat N t) μ a b)

theorem Wider.log_integrable {g : ℝ → Vec d → ℝ} (W : Wider t t g)
    (hc : ∀ u, Continuous (g u)) (H : SecondMoment μ) (N : Spherical γ 1) (ht : 0 < t) :
    Integrable (fun x => mix μ (g t) x * (Real.log (densityAt μ t x) + 1)) := by
  obtain ⟨C, hC, h⟩ := W.mixed μ ht hc
  have hi := (envelope_density H N t t (show 0 < 2*t by positivity)).const_mul C
  have h₁ := mix_cont μ (hc t) (W.bounded ht (left_mem_Icc.mpr le_rfl))
  have h₂ := (density_smooth μ ht).continuous.log (fun x => (density_pos μ ht x).ne')
  apply hi.mono' (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul (h t (left_mem_Icc.mpr le_rfl) x)
    (log_plus H ht (left_mem_Icc.mpr le_rfl) x) (abs_nonneg _)
    (mul_nonneg hC (density_pos μ (by positivity) x).le)

end GaussianWave

end

/-!
# Integration by parts without a boundary term

Differentiate the translation-invariant full integral of an integrable
flux. The derivative is continuous and integrable by the wider Gaussian
estimate and the L² score bound. This avoids a limit of smooth cutoffs.
-/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology

variable {d : ℕ} {t : ℝ} {μ γ : Measure (Vec d)}

theorem integral_derivative_zero {f g : Vec d → ℝ}
    (hf : Integrable f) (hg : Integrable g) (cg : Continuous g)
    (v : Vec d) (hd : ∀ z, ∀ t : ℝ, HasDerivAt (fun r : ℝ => f (z+r • v)) (g (z+t • v)) t) :
    (∫ x, g x) = 0 := by
  have h := shift_derivative hf cg hg v hd univ
  simp_rw [setIntegral_univ, integral_add_right_eq_self f] at h
  exact h.unique (hasDerivAt_const _ _)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]

theorem score_derivative (N : Spherical γ 1) (ht : 0 < t)
    (i : Fin d) (x : Vec d) (u : ℝ) :
    HasDerivAt (fun v : ℝ =>
      firstAt μ t (x + v • (Pi.single i 1 : Vec d)) i *
        (Real.log (densityAt μ t (x + v • (Pi.single i 1 : Vec d))) + 1))
      ((fun z => secondAt μ t i z i * (Real.log (densityAt μ t z) + 1) +
        densityAt μ t z * (scoreAt μ t z i)^2) (x + u • (Pi.single i 1 : Vec d))) u := by
  let e : Vec d := Pi.single i 1
  have h := ((first_gradient μ ht i).line x e u).mul
    (((positive_heat μ N ht).line x e u).add_const 1)
  have eq (z : Vec d) : firstAt μ t z i * scoreAt μ t z i =
      densityAt μ t z * (scoreAt μ t z i)^2 := by
    rw [← density_score μ ht, sq, mul_assoc]
  simpa only [e, dotProduct_single, mul_one, eq] using h

theorem score_by_parts (H : SecondMoment μ) (N : Spherical γ 1) (ht : 0 < t) (i : Fin d) :
    -(∫ z, secondAt μ t i z i * (Real.log (densityAt μ t z) + 1)) =
      ∫ z, (scoreAt μ t z i)^2 ∂hotLaw μ γ t := by
  let q := fun z => Real.log (densityAt μ t z) + 1
  have D := positive_heat μ N ht
  have h₁ : Integrable (fun z => firstAt μ t z i * q z) :=
    (first_wider ht le_rfl i).log_integrable
      (fun _ => continuous_pi_iff.mp (firstK_cont _) i) H N ht
  have h₂ : Integrable (fun z => secondAt μ t i z i * q z) :=
    (second_wider ht le_rfl i i).log_integrable
      (fun _ => continuous_pi_iff.mp (secondK_cont _ i) i) H N ht
  have h₃ : Integrable (fun z => densityAt μ t z * (scoreAt μ t z i)^2) :=
    (D.integrable_iff _).mp ((score_square μ N ht i).integrable_sq)
  have hc : Continuous (fun z => secondAt μ t i z i * q z +
      densityAt μ t z * (scoreAt μ t z i)^2) :=
    ((second_cont_entry μ ht i i).mul
      ((D.continuous.log fun z => (D.positive z).ne').add continuous_const)).add
        (D.continuous.mul ((continuous_pi_iff.mp D.continuous_score i).pow 2))
  have e := integral_derivative_zero h₁ (h₂.add h₃) hc (Pi.single i 1)
    (score_derivative N ht i)
  simp only [Pi.add_apply] at e
  rw [integral_add h₂ h₃] at e
  rw [D.integrate]
  exact neg_eq_of_add_eq_zero_right e

theorem time_fisher (H : SecondMoment μ) (N : Spherical γ 1) (ht : 0 < t) :
    2 * (∫ z, -(timeAt μ t z * (Real.log (densityAt μ t z) + 1))) =
      information (hotLaw μ γ t) (scoreAt μ t) := by
  have e (z : Vec d) : 2 * (-(timeAt μ t z * (Real.log (densityAt μ t z) + 1))) =
      -(∑ i, secondAt μ t i z i * (Real.log (densityAt μ t z) + 1)) := by
    rw [mul_neg, ← mul_assoc, heat_equation μ ht, Finset.sum_mul]
  have h (i : Fin d) : Integrable (fun z =>
      secondAt μ t i z i * (Real.log (densityAt μ t z) + 1)) :=
    (second_wider ht le_rfl i i).log_integrable
      (fun _ => continuous_pi_iff.mp (secondK_cont _ i) i) H N ht
  have j (i : Fin d) : Integrable (fun z => scoreAt μ t z i * scoreAt μ t z i)
      (hotLaw μ γ t) := (score_square μ N ht i).integrable_mul (score_square μ N ht i)
  rw [← integral_const_mul]
  simp_rw [e]
  rw [integral_neg, integral_finset_sum _ (fun i _ => h i), ← Finset.sum_neg_distrib]
  unfold information dotProduct
  rw [integral_finset_sum _ (fun i _ => j i)]
  exact Finset.sum_congr rfl fun i _ => by simpa only [sq] using score_by_parts H N ht i

end GaussianWave

end

/-!
# Lemma 5.2. Integrated de Bruijn identity for any finite second moment
-/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology

variable {d : ℕ} {t : ℝ} {μ γ : Measure (Vec d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]

def entropyKernel (μ : Measure (Vec d)) (t : ℝ) (x : Vec d) :=
  -(densityAt μ t x * Real.log (densityAt μ t x))

def entropyRate (μ : Measure (Vec d)) (t : ℝ) (x : Vec d) :=
  -(timeAt μ t x * (Real.log (densityAt μ t x) + 1))

theorem kernel_rate (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (ht : 0 < t)
    (x : Vec d) :
    HasDerivAt (fun u => entropyKernel μ u x) (entropyRate μ t x) t := by
  have h := density_time μ ht x
  have hp := density_pos μ ht x
  refine (h.mul (h.log hp.ne')).neg.congr_deriv ?_
  rw [entropyRate, mul_div_cancel₀ _ hp.ne']
  ring

theorem entropy_integrable (H : SecondMoment μ) (N : Spherical γ 1) (ht : 0 < t) :
    Integrable (entropyKernel μ t) := by
  have D := positive_heat μ N ht
  have hi : Integrable (fun z => Real.log (densityAt μ t z)) (hotLaw μ γ t) :=
    (heat_finite H N ht).2.congr (D.ac D.log_eq)
  exact ((D.integrable_iff _).mp hi).neg

theorem entropy_deriv (H : SecondMoment μ) (N : Spherical γ 1) (ht : 0 < t) :
    HasDerivAt (hotEntropy μ γ) (∫ x, entropyRate μ t x) t := by
  let a := t/2
  let b := 2*t
  have ha : 0 < a := half_pos ht
  have hb : 0 < b := by unfold b; positivity
  have hab : a ≤ b := by unfold a b; linarith
  obtain ⟨C, hC, h⟩ := (time_wider d ha hab).mixed μ hb timeK_cont
  let B := fun x => C * (densityAt μ (2*b) x * envelope μ a b x)
  have hi : Integrable B := (envelope_density H N a b (by positivity)).const_mul C
  have hl (x : Vec d) (u : ℝ) (hu : u ∈ Metric.ball t a) :
      ‖entropyRate μ u x‖ ≤ B x := by
    have hs := slab_ball ht hu
    rw [entropyRate, Real.norm_eq_abs, abs_neg, abs_mul]
    unfold B
    rw [← mul_assoc]
    exact mul_le_mul (h u hs x) (log_plus H ha hs x) (abs_nonneg _)
      (mul_nonneg hC (density_pos μ (by positivity) x).le)
  have hm : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (entropyKernel μ u) volume :=
    (eventually_gt_nhds ht).mono fun u hu => (entropy_integrable H N hu).aestronglyMeasurable
  have hmc : Continuous (entropyRate μ t) :=
    ((time_cont μ ht).mul (((density_smooth μ ht).continuous.log
      (fun x => (density_pos μ ht x).ne')).add continuous_const)).neg
  have D := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := entropyKernel μ) (F' := entropyRate μ) (x₀ := t) (bound := B) ha hm
    (entropy_integrable H N ht) hmc.aestronglyMeasurable (Eventually.of_forall hl) hi
    (Eventually.of_forall fun x u hu => kernel_rate μ
      (ha.trans_le (slab_ball ht hu).1) x)).2
  apply D.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with u hu
  exact (positive_heat μ N hu).entropy_integral

theorem deBruijn_point (H : SecondMoment μ) (N : Spherical γ 1) (ht : 0 < t) :
    HasDerivAt (fun u => 2 * hotEntropy μ γ u)
      (information (hotLaw μ γ t) (scoreAt μ t)) t :=
  ((entropy_deriv H N ht).const_mul 2).congr_deriv (time_fisher H N ht)

/-- The actual entropy profile is differentiable at every positive time,
and its Fisher derivative is integrable on compact positive intervals. -/
theorem deBruijn (H : SecondMoment μ) (N : Spherical γ 1) :
    DeBruijn (hotEntropy μ γ) (fun t => information (hotLaw μ γ t) (scoreAt μ t)) := by
  intro a b ha hab
  let I := fun t => information (hotLaw μ γ t) (scoreAt μ t)
  let F := fun t => 2 * hotEntropy μ γ t
  have hu (t) (ht : 0 < t) : HasDerivAt F (I t) t := deBruijn_point H N ht
  have hm : AEStronglyMeasurable I (volume.restrict (Ioc a b)) := by
    apply (measurable_deriv F).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
    exact (hu u (ha.trans h.1)).deriv
  have hi : IntegrableOn I (Ioc a b) := by
    apply Integrable.of_bound hm (d / a)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
    have hp : 0 ≤ I u := integral_nonneg fun _ => quadratic_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact (information_bound μ N (ha.trans h.1)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha h.1.le)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := I)
    (fun t ht => hu t (ha.trans_le ((uIcc_of_le hab.le) ▸ ht : t ∈ Icc a b).1))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hi)
  rw [intervalIntegral.integral_of_le hab.le] at e
  exact ⟨hi, by rw [mul_sub]; exact e.symm⟩

theorem heat_regular (H : SecondMoment μ) (N : Spherical γ 1) : HeatRegular μ γ :=
  ⟨scoreAt μ, fun _ ht => ⟨_, positive_heat μ N ht, density_log_smooth μ ht⟩,
    fun _ ht => score_square μ N ht, deBruijn H N⟩

end GaussianWave

end

/-!
# The star entropy comparison in the standardized finite-coordinate model

The theorem below has no smoothing, Fisher, regularity of the heat,
endpoint, independence, or conditional-expectation hypotheses. The wave
star laws themselves are also constructed in these coordinates.
-/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

theorem spherical_pair {d e : ℕ} {μ : Measure (Vec d)} {ν : Measure (Vec e)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : Vec d} {u v : Vec e}
    (hμ : Spherical μ 1) (hν : Spherical ν 1) (hk : edgeK a b = edgeK u v) :
    IdentDistrib (ordered a b) (ordered u v) μ ν := by
  have h (x : EdgeVec) :
      (edgeL a b)ᵀ *ᵥ x ⬝ᵥ ((edgeL a b)ᵀ *ᵥ x) =
      (edgeL u v)ᵀ *ᵥ x ⬝ᵥ ((edgeL u v)ᵀ *ᵥ x) := by
    rw [dotProduct_mulVec, dotProduct_mulVec, vecMul_transpose, vecMul_transpose,
      mulVec_mulVec, mulVec_mulVec, ← edgeK, ← edgeK, hk]
  have hl : μ.map (edgeL a b).mulVec = ν.map (edgeL u v).mulVec := by
    apply ext_labels
    intro x
    rw [Measure.map_map (continuous_label _).measurable (continuous_applyMatrix _).measurable,
      Measure.map_map (continuous_label _).measurable (continuous_applyMatrix _).measurable,
      label_applyL, label_applyL, hμ, hν]
    congr 1
    exact NNReal.eq (by rw [spread_val, spread_val, h])
  have H : IdentDistrib (edgeL a b).mulVec (edgeL u v).mulVec μ ν :=
    ⟨(continuous_applyMatrix _).measurable.aemeasurable,
      (continuous_applyMatrix _).measurable.aemeasurable, hl⟩
  exact H.comp (u := fun x => (x 0, x 1)) (by fun_prop)

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}
    {l : ℝ}

namespace StarLaws

/-- The standardized wave marginals agree across every oriented overlap. -/
def wave (G : StarSystem B) : StarLaws G where
  μ a := normal (B.deg a) 1
  prob _ := normal_prob _ zero_lt_one
  agree a i b j hi hj := by
    haveI (x : T) := normal_prob (B.deg x) zero_lt_one
    apply spherical_pair
    · simpa using normal_spherical (B.deg a) zero_lt_one
    · simpa using normal_spherical (B.deg b) zero_lt_one
    · rw [swap_covariance (G.star b).a ((G.star b).b j)]
      exact G.swapK b j a i hj hi

theorem wave_spherical (G : StarSystem B) (a : T) : Spherical ((wave G).μ a) 1 := by
  simpa using normal_spherical (B.deg a) zero_lt_one

variable (P W : StarLaws G)

theorem comparison (E : Expanding B) (R : G.Regular l)
    (M : ∀ a, Matched (P.μ a) 1) (N : ∀ a, Spherical (W.μ a) 1)
    (H : ∀ a, FiniteEntropy (P.μ a)) :
    P.delta ≤ W.delta ∧ (P.delta = W.delta ↔ ∀ a, P.μ a = W.μ a) := by
  apply P.comparison_of_heat W E R M N H (fun a => heat_regular (M a).quadratic (N a))
  intro a i
  have J := (G.star a).coisometry i
  exact heat_regular ((M a).project J).quadratic ((N a).project J)

theorem comparison_with_jacobians (E : Expanding B) (R : G.Regular l)
    (M : ∀ a, Matched (P.μ a) 1) (N : ∀ a, Spherical (W.μ a) 1)
    (H : ∀ a, FiniteEntropy (P.μ a))
    (c : T → ℝ) (k : (a : T) → Fin (B.deg a) → ℝ) :
    P.corrected c k ≤ W.corrected c k ∧
      (P.corrected c k = W.corrected c k ↔ ∀ a, P.μ a = W.μ a) := by
  rw [← sub_nonpos, ← sub_eq_zero, corrected_diff, sub_nonpos, sub_eq_zero]
  exact P.comparison W E R M N H

/-- Radius-zero comparison, including the reverse implication. This
theorem compares individual star distributions only. -/
theorem maximum (E : Expanding B) (R : G.Regular l)
    (M : ∀ a, Matched (P.μ a) 1) (H : ∀ a, FiniteEntropy (P.μ a)) :
    P.delta ≤ (wave G).delta ∧
      (P.delta = (wave G).delta ↔ ∀ a, P.μ a = (wave G).μ a) :=
  P.comparison (wave G) E R M (wave_spherical G) H

end StarLaws
end GaussianWave

end
