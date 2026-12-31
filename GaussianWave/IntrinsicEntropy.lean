import GaussianWave.DeBruijn

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology Matrix
open scoped NNReal ENNReal MatrixOrder

/-!
# Entropy under an invertible real matrix

Use the Lebesgue Jacobian and the Radon–Nikodym chain rule, including the
integrability requirements for genuine finite entropy.
-/

namespace GaussianWave

variable {d : ℕ} {M : Cov d} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]

theorem matrix_embedding (hM : IsUnit M.det) : MeasurableEmbedding M.mulVec := by
  have h₁ : Function.LeftInverse M⁻¹.mulVec M.mulVec := by
    intro x
    rw [mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  have h₂ : Function.RightInverse M⁻¹.mulVec M.mulVec := by
    intro x
    rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  exact MeasurableEmbedding.of_measurable_inverse
    (continuous_applyMatrix _).measurable (by rw [h₂.surjective.range_eq]; exact MeasurableSet.univ)
    (continuous_applyMatrix _).measurable h₁

theorem logDensity_matrix (hM : IsUnit M.det) (h : μ ≪ volume) :
    μ.map M.mulVec ≪ volume ∧
    (fun x => logDensity (μ.map M.mulVec) (M *ᵥ x)) =ᵐ[μ]
      fun x => logDensity μ x - Real.log |M.det| := by
  have E := matrix_embedding hM
  let c := ENNReal.ofReal |M.det⁻¹|
  have ec : volume.map M.mulVec = c • volume :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi hM.ne_zero
  have ha : μ.map M.mulVec ≪ volume := by
    have hm := h.map E.measurable
    rw [ec] at hm
    exact hm.trans Measure.smul_absolutelyContinuous
  refine ⟨ha, ?_⟩
  haveI := Measure.isProbabilityMeasure_map (μ := μ) E.measurable.aemeasurable
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hM.ne_zero))).ne'
  have he := E.rnDeriv_map μ volume
  rw [ec] at he
  have hs := llr_smul_right ha c hc ENNReal.ofReal_ne_top
  have hd : Real.log c.toReal = -Real.log |M.det| := by
    unfold c
    rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, Real.log_inv]
  filter_upwards [ae_of_ae_map E.measurable.aemeasurable hs, h he] with x hx hx'
  change llr (μ.map M.mulVec) volume (M *ᵥ x) = llr μ volume x - _
  have hz : llr (μ.map M.mulVec) (c • volume) (M *ᵥ x) = llr μ volume x := by
    rw [llr, hx', llr]
  change llr (μ.map M.mulVec) (c • volume) (M *ᵥ x) =
    llr (μ.map M.mulVec) volume (M *ᵥ x) - Real.log c.toReal at hx
  rw [hz, hd] at hx
  linarith

theorem FiniteEntropy.matrix (H : FiniteEntropy μ) (hM : IsUnit M.det) :
    FiniteEntropy (μ.map M.mulVec) ∧
      entropy (μ.map M.mulVec) = entropy μ + Real.log |M.det| := by
  obtain ⟨ha, he⟩ := logDensity_matrix hM H.1
  have h₁ := (continuous_applyMatrix M).measurable.aemeasurable (μ := μ)
  have h₂ : AEStronglyMeasurable (logDensity (μ.map M.mulVec)) (μ.map M.mulVec) :=
    (measurable_llr _ _).aestronglyMeasurable
  refine ⟨⟨ha, (integrable_map_measure h₂ h₁).mpr
    ((H.2.sub (integrable_const _)).congr he.symm)⟩, ?_⟩
  rw [entropy, integral_map h₁ h₂, integral_congr_ae he, integral_sub H.2 (integrable_const _),
    integral_const, show μ.real univ = 1 by simp, one_smul, entropy]
  ring

theorem matrix_finite_iff (hM : IsUnit M.det) :
    FiniteEntropy (μ.map M.mulVec) ↔ FiniteEntropy μ := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ)
    (continuous_applyMatrix M).measurable.aemeasurable
  refine ⟨fun h => ?_, fun h => (h.matrix hM).1⟩
  have hI : IsUnit M⁻¹.det := by rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact hM.inv
  have e : M⁻¹.mulVec ∘ M.mulVec = id := by
    funext x
    rw [Function.comp_apply, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec, id]
  have ht := (h.matrix hI).1
  rw [Measure.map_map (continuous_applyMatrix _).measurable
    (continuous_applyMatrix _).measurable, e, Measure.map_id] at ht
  exact ht

theorem sqrt_det_log (h : M.PosDef) :
    Real.log |(CFC.sqrt M).det| = Real.log M.det / 2 := by
  have hp := h.posDef_sqrt.det_pos
  have e := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self M h.posSemidef.nonneg)
  rw [det_mul] at e
  rw [abs_of_pos hp, ← e, Real.log_mul hp.ne' hp.ne']
  ring

end GaussianWave

end

/-!
# Intrinsic coordinates for the space of solutions on a star

The raw root is indexed by none and the neighbours by some i. We give
an explicit orthonormal frame for the single eigenvector constraint. It
is valid at zero energy as well as at nonzero energies.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped MatrixOrder

abbrev Site (d : ℕ) := Option (Fin d)
abbrev Labels (d : ℕ) := Site d → ℝ
abbrev RawCov (d : ℕ) := Matrix (Site d) (Site d) ℝ

variable {d : ℕ} {l : ℝ}

def Solution (l : ℝ) (x : Labels d) : Prop := (∑ i, x (some i)) = l * x none

structure Frame (d : ℕ) (l : ℝ) where
  U : Matrix (Site d) (Fin d) ℝ
  orthonormal : Uᵀ * U = 1
  into : ∀ z, Solution l (U *ᵥ z)
  onto : ∀ x, Solution l x → U *ᵥ (Uᵀ *ᵥ x) = x

namespace Frame

def basisMatrix (d : ℕ) (s c : ℝ) : Matrix (Site d) (Fin d) ℝ :=
  Matrix.of fun i j => match i with
    | none => s⁻¹
    | some k => (if k = j then 1 else 0) - c

theorem basis_dot (s c : ℝ) (i j : Fin d) :
    ((basisMatrix d s c)ᵀ * basisMatrix d s c) i j =
      (if i = j then 1 else 0) + (s⁻¹ ^ 2 - 2*c + d*c^2) := by
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [basisMatrix, transpose_apply, of_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases h : i = j <;> simp [h, eq_comm] <;> ring

theorem basis_root (s c : ℝ) (z : Vec d) :
    (basisMatrix d s c *ᵥ z) none = s⁻¹ * ∑ i, z i := by
  simp [mulVec, dotProduct, basisMatrix, Finset.mul_sum]

theorem basis_leaf (s c : ℝ) (z : Vec d) (i : Fin d) :
    (basisMatrix d s c *ᵥ z) (some i) = z i - c * ∑ j, z j := by
  simp [mulVec, dotProduct, basisMatrix, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem basis_transpose (s c : ℝ) (x : Labels d) (i : Fin d) :
    ((basisMatrix d s c)ᵀ *ᵥ x) i = s⁻¹ * x none + x (some i) - c * ∑ j, x (some j) := by
  rw [mulVec, dotProduct, Fintype.sum_option]
  simp [basisMatrix, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

def of_coefficients {s c : ℝ} (hs : 0 < s) (he : s^2 = (d:ℝ) + l^2)
    (h₁ : 1 - d*c = l * s⁻¹) (h₂ : c * (s+l) = s⁻¹) : Frame d l where
  U := basisMatrix d s c
  orthonormal := by
    have e : s⁻¹^2 - 2*c + d*c^2 = 0 := by
      have hz : (d:ℝ) * c = 1 - l*s⁻¹ := by linarith
      rw [sq c, ← mul_assoc (d:ℝ), hz]
      field_simp at h₂ ⊢
      linear_combination -h₂
    ext i j
    rw [basis_dot, e, add_zero, Matrix.one_apply]
  into z := by
    unfold Solution
    simp_rw [basis_root, basis_leaf, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination (∑ i, z i) * h₁
  onto x hx := by
    unfold Solution at hx
    have e : (∑ i, ((basisMatrix d s c)ᵀ *ᵥ x) i) = s * x none := by
      simp_rw [basis_transpose, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hx]
      have hd : (d:ℝ) = s^2 - l^2 := by linarith
      calc
        _ = ((d:ℝ)*s⁻¹ + (1 - d*c)*l) * x none := by ring
        _ = _ := by rw [h₁, hd]; field_simp; ring
    funext i
    cases i with
    | none => rw [basis_root, e, inv_mul_cancel_left₀ hs.ne']
    | some i =>
      rw [basis_leaf, e, basis_transpose, hx]
      linear_combination -(x none) * h₂

/-- An explicit frame for every positive degree, with no 1/λ term. -/
def standard (l : ℝ) (hd : 0 < d) : Frame d l := by
  let s := Real.sqrt ((d:ℝ) + l^2)
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have he : s^2 = (d:ℝ) + l^2 := Real.sq_sqrt (by positivity)
  refine of_coefficients (c := (1-l*s⁻¹)/d) hs he ?_ ?_
  · rw [mul_div_cancel₀ _ hp.ne']; ring
  · field_simp
    linarith

end Frame
end GaussianWave

end

/-!
# The unstandardized star Green matrix from scalar boundary values

Before choosing labels we verify positivity of the covariance and that
its columns obey the eigenvector constraint. The quadratic form is a
weighted sum of squared complex moduli.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped MatrixOrder ComplexConjugate

variable {d : ℕ} {l : ℝ}

structure LocalGreen (d : ℕ) (l : ℝ) where
  g : ℂ
  h : Fin d → ℂ
  k : Fin d → ℂ
  pos : ∀ i, 0 < (h i).im
  rev_pos : ∀ i, 0 < (k i).im
  diagonal : g * (-(l:ℂ) - ∑ i, h i) = 1
  rev_delete : ∀ i, g + k i * (-g * h i) = k i

namespace LocalGreen
variable (C : LocalGreen d l)

def τ : Site d → ℂ
  | none => 0
  | some i => C.h i

def ratio : Site d → ℂ
  | none => 1
  | some i => -C.h i

def resolvent (i j : Site d) :=
  (if i = j then C.τ i else 0) + C.g * C.ratio i * C.ratio j

def K : RawCov d := Matrix.of fun i j => (C.resolvent i j).im

theorem root : C.K none none = C.g.im := by simp [K, resolvent, τ, ratio]
theorem edge (i : Fin d) : C.K none (some i) = (-C.g * C.h i).im := by
  simp [K, resolvent, ratio]
  ring
theorem leaves (i j : Fin d) :
    C.K (some i) (some j) =
      ((if i = j then C.h i else 0) + C.g * C.h i * C.h j).im := by
  simp [K, resolvent, ratio, τ]
  ring

theorem symmetry (i j : Site d) : C.K i j = C.K j i := by
  change (C.resolvent i j).im = _
  unfold K
  rw [of_apply]
  congr 1
  by_cases h : i = j
  · rw [h]
  · rw [resolvent, resolvent, if_neg h, if_neg (Ne.symm h)]
    ring

theorem column (j : Site d) : Solution l (C.K.col j) := by
  have e : -C.g * (∑ i, C.h i) = 1 + (l:ℂ)*C.g := by linear_combination C.diagonal
  unfold Solution
  simp only [col_apply]
  cases j with
  | none =>
    simp_rw [C.root, C.symmetry (some _) none, C.edge]
    rw [← Complex.im_sum, ← Finset.mul_sum, e]
    simp
  | some j =>
    simp_rw [C.edge, C.leaves]
    rw [← Complex.im_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), ← Finset.sum_mul, ← Finset.mul_sum]
    have h : C.h j + C.g * (∑ i, C.h i) * C.h j = l * (-C.g * C.h j) := by
      linear_combination -(C.h j) * e
    rw [h]
    simp
    ring

theorem mass : C.g.im = Complex.normSq C.g * ∑ i, (C.h i).im := by
  have h : (Complex.normSq C.g : ℂ) * (-(l:ℂ) - ∑ i, C.h i) = conj C.g := by
    rw [← Complex.mul_conj, mul_comm C.g, mul_assoc, C.diagonal, mul_one]
  have e := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
    Complex.neg_im, Complex.im_sum, Complex.conj_im, neg_zero, zero_sub, mul_neg,
    zero_mul, add_zero, neg_inj] at e
  exact e.symm

def linear (x : Labels d) := ∑ i, C.ratio i * (x i : ℂ)

theorem quadratic_complex (x : Labels d) :
    (∑ i, (x i : ℂ) * ∑ j, C.resolvent i j * (x j : ℂ)) =
      (∑ i, C.h i * (x (some i) : ℂ)^2) + C.g * C.linear x * C.linear x := by
  have e (i : Site d) : (∑ j, C.resolvent i j * (x j : ℂ)) =
      C.τ i * x i + C.g * C.ratio i * C.linear x := by
    simp only [resolvent, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _), linear, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by ring)
  simp_rw [e, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_option]
    simp only [τ, zero_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ => by ring
  · conv_rhs => rw [show C.g * C.linear x * C.linear x = C.g * C.linear x *
      ∑ i, C.ratio i * (x i : ℂ) from rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem quadratic_real (x : Labels d) : x ⬝ᵥ (C.K *ᵥ x) =
    (∑ i, (C.h i).im * x (some i)^2) + (C.g * C.linear x * C.linear x).im := by
  have e := congrArg Complex.im (C.quadratic_complex x)
  simp only [Complex.im_sum, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, add_zero, zero_add, ← Complex.ofReal_pow] at e
  simpa only [dotProduct, mulVec, K, of_apply, Complex.mul_im] using e

theorem quadratic (x : Labels d) : x ⬝ᵥ (C.K *ᵥ x) =
    ∑ i, (C.h i).im * Complex.normSq ((x (some i) : ℂ) - C.g * C.linear x) := by
  let z := C.linear x
  have hz : z.im = -(∑ i, (C.h i).im * x (some i)) := by
    simp only [z, linear, Fintype.sum_option, ratio, Complex.add_im, one_mul,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_add, Complex.neg_im, neg_mul, Finset.sum_neg_distrib]
  have he : (C.g * z * z).im = 2 * (C.g*z).re * z.im + C.g.im * Complex.normSq z := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
    ring
  have hq (i : Fin d) : (C.h i).im * Complex.normSq ((x (some i) : ℂ) - C.g * z) =
      (C.h i).im * x (some i)^2 - 2 * (C.g*z).re * ((C.h i).im * x (some i)) +
      (C.h i).im * Complex.normSq (C.g*z) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [C.quadratic_real]
  change _ + (C.g * z * z).im = ∑ i, (C.h i).im * Complex.normSq ((x (some i) : ℂ) - C.g * z)
  simp_rw [hq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    he, hz, C.mass, Complex.normSq_mul]
  ring

theorem psd : C.K.PosSemidef := by
  constructor
  · ext i j
    exact C.symmetry j i
  · intro x
    rw [star_trivial, C.quadratic]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (C.pos i).le (Complex.normSq_nonneg _)

end LocalGreen
end GaussianWave

end

/-!
# Constructing the standardized star

Given only the boundary Green values we form Σ = Uᵀ K U and A = U √Σ.
The real labels are the rows of A. The cavity resolution then gives
injectivity, so positivity of Σ need not be postulated separately.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped MatrixOrder

variable {d : ℕ} {l : ℝ}

namespace LocalGreen

variable (C : LocalGreen d l) (F : Frame d l)

def sigma : Cov d := F.Uᵀ * C.K * F.U
def rootMatrix := CFC.sqrt (C.sigma F)
def A := F.U * C.rootMatrix F
def whiten := (C.rootMatrix F)⁻¹ * F.Uᵀ

theorem sigma_psd : (C.sigma F).PosSemidef := by
  simpa only [sigma, conjTranspose_eq_transpose_of_trivial] using
    C.psd.conjTranspose_mul_mul_same F.U

theorem root_symm : (C.rootMatrix F)ᵀ = C.rootMatrix F := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (CFC.sqrt_nonneg (C.sigma F)).posSemidef.isHermitian.eq

theorem root_sq : C.rootMatrix F * C.rootMatrix F = C.sigma F :=
  CFC.sqrt_mul_sqrt_self _ (C.sigma_psd F).nonneg

theorem proj_K : F.U * F.Uᵀ * C.K = C.K := by
  ext i j
  have e := F.onto _ (C.column j)
  rw [mulVec_mulVec] at e
  exact congrFun e i

theorem K_proj : C.K * (F.U * F.Uᵀ) = C.K := by
  have h := congrArg Matrix.transpose (C.proj_K F)
  have e : C.Kᵀ = C.K := by ext i j; exact C.symmetry j i
  rw [transpose_mul, transpose_mul, transpose_transpose, e] at h
  exact h

theorem gram : C.A F * (C.A F)ᵀ = C.K := by
  rw [A, transpose_mul, C.root_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (C.rootMatrix F),
    C.root_sq, sigma, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    C.proj_K, Matrix.mul_assoc, C.K_proj]

theorem gram_rows (i j : Site d) : C.A F i ⬝ᵥ C.A F j = C.K i j :=
  congrArg (fun M : RawCov d => M i j) (C.gram F)

def star : Star d where
  a := C.A F none
  b i := C.A F (some i)
  g := C.g
  h := C.h
  k := C.k
  green := ⟨C.pos, (C.gram_rows F _ _).trans C.root,
    fun i => (C.gram_rows F _ _).trans (C.edge i),
    fun i j => (C.gram_rows F _ _).trans (C.leaves i j)⟩
  rev_pos := C.rev_pos
  rev_delete := C.rev_delete

theorem star_diagonal : (C.star F).Diagonal l := C.diagonal

theorem chart_injective : Function.Injective (C.A F).mulVec := by
  intro x y he
  have h (i : Site d) : C.A F i ⬝ᵥ (x-y) = 0 := by
    rw [dotProduct_sub]
    exact sub_eq_zero.mpr (congrFun he i)
  apply sub_eq_zero.mp
  apply (C.star F).separating (h none)
  intro i
  rw [Star.r, perp_dot]
  rw [show (C.star F).a ⬝ᵥ (x-y) = 0 from h none,
    show (C.star F).b i ⬝ᵥ (x-y) = 0 from h (some i), mul_zero, sub_zero]

theorem sigma_pos : (C.sigma F).PosDef := by
  have h := PosDef.conjTranspose_mul_self _ (C.chart_injective F)
  rw [conjTranspose_eq_transpose_of_trivial, A, transpose_mul, C.root_symm,
    Matrix.mul_assoc, ← Matrix.mul_assoc F.Uᵀ, F.orthonormal, Matrix.one_mul, C.root_sq] at h
  exact h

theorem root_unit : IsUnit (C.rootMatrix F).det :=
  (isUnit_iff_isUnit_det _).mp (C.sigma_pos F).posDef_sqrt.isUnit

theorem chart_left : C.whiten F * C.A F = 1 := by
  rw [whiten, A, Matrix.mul_assoc, ← Matrix.mul_assoc F.Uᵀ, F.orthonormal,
    Matrix.one_mul, nonsing_inv_mul _ (C.root_unit F)]

theorem chart_right : C.A F * C.whiten F = F.U * F.Uᵀ := by
  rw [A, whiten, Matrix.mul_assoc, ← Matrix.mul_assoc (C.rootMatrix F),
    mul_nonsing_inv _ (C.root_unit F), Matrix.one_mul]

theorem chart_cov : C.whiten F * C.K * (C.whiten F)ᵀ = 1 := by
  rw [← C.gram F, ← Matrix.mul_assoc, C.chart_left, Matrix.one_mul, ← transpose_mul,
    C.chart_left, transpose_one]

theorem reconstruction {x : Labels d} (hx : Solution l x) :
    C.A F *ᵥ (C.whiten F *ᵥ x) = x := by
  rw [mulVec_mulVec, C.chart_right, ← mulVec_mulVec, F.onto x hx]

theorem unstandardize : C.rootMatrix F * C.whiten F = F.Uᵀ := by
  rw [whiten, ← Matrix.mul_assoc, mul_nonsing_inv _ (C.root_unit F), Matrix.one_mul]

end LocalGreen
end GaussianWave

end

/-!
# From the regular scalar cone equations to a full system of stars

The only Green inputs are positivity of the imaginary cavity parts and
the diagonal and deleted-neighbour recursions. Repeated slots keep their
multiplicities. No frame resolution or covariance rank is assumed.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {l : ℝ}

/-- h a b denotes the cavity on the b side after deleting the a side. -/
structure Boundary (B : Types T) (l : ℝ) where
  g : T → ℂ
  h : T → T → ℂ
  positive : ∀ a i, 0 < (h a (B.dst a i)).im
  diagonal : ∀ a, g a * (-(l:ℂ) - ∑ i, h a (B.dst a i)) = 1
  deleted : ∀ a i, h (B.dst a i) a *
    (-(l:ℂ) - ∑ j ∈ Finset.univ.erase i, h a (B.dst a j)) = 1

abbrev Frames (B : Types T) (l : ℝ) := ∀ a, Frame (B.deg a) l

def Expanding.frames (E : Expanding B) (l : ℝ) : Frames B l :=
  fun a => Frame.standard l (lt_of_lt_of_le (by norm_num) (E.min_degree a))

namespace Boundary
variable (C : Boundary B l)

theorem reverse_positive (a : T) (i : Fin (B.deg a)) : 0 < (C.h (B.dst a i) a).im := by
  obtain ⟨j, hj⟩ := B.opposite (show B.dst a i = B.dst a i from rfl)
  simpa [hj] using C.positive _ j

theorem deletion (a : T) (i : Fin (B.deg a)) :
    C.g a + C.h (B.dst a i) a * (-C.g a * C.h a (B.dst a i)) = C.h (B.dst a i) a := by
  have e := C.diagonal a
  rw [← Finset.add_sum_erase _ (fun j => C.h a (B.dst a j)) (Finset.mem_univ i)] at e
  linear_combination C.h (B.dst a i) a * e - C.g a * (C.deleted a i)

def data (a : T) : LocalGreen (B.deg a) l where
  g := C.g a
  h i := C.h a (B.dst a i)
  k i := C.h (B.dst a i) a
  pos := C.positive a
  rev_pos := C.reverse_positive a
  diagonal := C.diagonal a
  rev_delete := C.deletion a

variable {a b : T} {i : Fin (B.deg a)} {j : Fin (B.deg b)}

theorem across (hi : B.dst a i = b) (hj : B.dst b j = a) :
    C.g a * C.h a b = C.g b * C.h b a := by
  have h₁ := C.deletion a i
  have h₂ := C.deletion b j
  rw [hi] at h₁
  rw [hj] at h₂
  have hn : 1 - C.h a b * C.h b a ≠ 0 := by
    intro h
    have e : C.h a b = 0 := by linear_combination C.g b * h - h₂
    have hp := C.positive a i
    rw [hi, e] at hp
    exact lt_irrefl _ hp
  apply mul_left_cancel₀ hn
  linear_combination C.h a b * h₁ - C.h b a * h₂

theorem other_diagonal (hi : B.dst a i = b) (hj : B.dst b j = a) :
    C.g b = C.h a b + C.g a * C.h a b * C.h a b := by
  have h := C.deletion b j
  rw [hj] at h
  linear_combination h - C.h a b * C.across hi hj

variable (F : Frames B l)

theorem block (hi : B.dst a i = b) (hj : B.dst b j = a) :
    ((C.data a).star (F a)).K i =
      !![(C.g a).im, (-C.g a * C.h a b).im; (-C.g a * C.h a b).im, (C.g b).im] := by
  let S := (C.data a).star (F a)
  have e : (C.data a).h i = C.h a b := by simp [data, hi]
  have q : S.a ⬝ᵥ S.b i = (-C.g a * C.h a b).im := by
    rw [S.green.edge, show S.h i = C.h a b from e]; rfl
  have r : S.b i ⬝ᵥ S.b i = (C.g b).im := by
    rw [S.green.leaves, if_pos rfl, show S.h i = C.h a b from e, C.other_diagonal hi hj]; rfl
  ext x y
  fin_cases x <;> fin_cases y
  · exact S.green.root
  · exact q
  · exact (dotProduct_comm _ _).trans q
  · exact r

def system : StarSystem B where
  star a := (C.data a).star (F a)
  swapK a i b j hi hj := by
    rw [C.block F hi hj, C.block F hj hi, neg_mul, neg_mul, C.across hi hj]
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [swap, Matrix.mul_apply, Fin.sum_univ_two]
  reverse a i b j hi hj := by
    change C.h b (B.dst b j) = C.h (B.dst a i) a
    rw [hi, hj]

theorem regular : (C.system F).Regular l := fun a => C.diagonal a

end Boundary
end GaussianWave

end

/-!
# Recovering the star constraint directly from covariance

No support assumption on raw labels is needed. The eigenvector residual
has zero second moment by the Green recursion on each column of K.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

section MatrixMap

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
variable {μ : Measure (ι → ℝ)} {K : Matrix ι ι ℝ}

theorem map_matrix_product (A : Matrix κ ι ℝ) (B : Matrix ρ κ ℝ) :
    (μ.map A.mulVec).map B.mulVec = μ.map (B * A).mulVec := by
  rw [Measure.map_map (continuous_applyMatrix _).measurable (continuous_applyMatrix _).measurable]
  congr 1
  funext x
  exact mulVec_mulVec _ _ _

structure CenteredCov (μ : Measure (ι → ℝ)) (K : Matrix ι ι ℝ) : Prop where
  square : ScoreL2 μ id
  mean : ∀ i, ∫ x, x i ∂μ = 0
  pair : ∀ i j, ∫ x, x i * x j ∂μ = K i j

namespace CenteredCov

variable (H : CenteredCov μ K)
include H

theorem linear_square (v : ι → ℝ) : MemLp (fun x => v ⬝ᵥ x) 2 μ := by
  exact memLp_finset_sum Finset.univ (f := fun i (x : ι → ℝ) => v i * x i)
    (fun i _ => (H.square i).const_mul _)

theorem linear_mean [IsFiniteMeasure μ] (v : ι → ℝ) : ∫ x, v ⬝ᵥ x ∂μ = 0 := by
  rw [show (fun x => v ⬝ᵥ x) = (fun x => ∑ i, v i * x i) from rfl]
  rw [integral_finset_sum _ (f := fun i (x : ι → ℝ) => v i * x i)
    (fun i _ => ((H.square i).integrable (by norm_num)).const_mul _)]
  simp [integral_const_mul, H.mean]

theorem linear_pair (v w : ι → ℝ) :
    ∫ x, (v ⬝ᵥ x) * (w ⬝ᵥ x) ∂μ = v ⬝ᵥ K *ᵥ w := by
  have hp (i : ι) : ∫ x, x i * (w ⬝ᵥ x) ∂μ = (K *ᵥ w) i := by
    simp_rw [dotProduct, Finset.mul_sum]
    rw [integral_finset_sum _ (f := fun j (x : ι → ℝ) => x i * (w j * x j))
      (fun j _ => (H.square i).integrable_mul ((H.square j).const_mul _))]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [mul_comm (w j), ← mul_assoc, integral_mul_const, H.pair]
  change ∫ x, (∑ i, v i * x i) * (w ⬝ᵥ x) ∂μ = _
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ (f := fun i (x : ι → ℝ) => v i * x i * (w ⬝ᵥ x))
    (fun i _ => ((H.square i).const_mul _).integrable_mul (H.linear_square w))]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_assoc, integral_const_mul, hp]

theorem map [IsFiniteMeasure μ] (A : Matrix κ ι ℝ) :
    CenteredCov (μ.map A.mulVec) (A * K * Aᵀ) := by
  have h := (continuous_applyMatrix A).measurable.aemeasurable (μ := μ)
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · exact (memLp_map_measure_iff (continuous_apply i).aestronglyMeasurable h).mpr
      (H.linear_square (A i))
  · rw [integral_map h (continuous_apply i).aestronglyMeasurable]
    exact H.linear_mean _
  · rw [integral_map h ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable]
    have e := H.linear_pair (A i) (A j)
    rw [dotProduct_mulVec] at e
    exact e

theorem annihilate {v : ι → ℝ} (hv : v ᵥ* K = 0) : ∀ᵐ x ∂μ, v ⬝ᵥ x = 0 := by
  have e := H.linear_pair v v
  rw [dotProduct_mulVec, hv, zero_dotProduct] at e
  have h := (integral_eq_zero_iff_of_nonneg (f := fun x => (v ⬝ᵥ x) * (v ⬝ᵥ x))
    (fun _ => mul_self_nonneg _) ((H.linear_square v).integrable_mul (H.linear_square v))).mp e
  filter_upwards [h] with x hx
  exact mul_self_eq_zero.mp hx

end CenteredCov
end MatrixMap

variable {d : ℕ} {l : ℝ}

theorem CenteredCov.matched {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    (H : CenteredCov μ (1 : Cov d)) : Matched μ 1 := by
  refine ⟨⟨fun v => (H.linear_square v).integrable (by norm_num), H.linear_mean⟩, H.linear_square, ?_⟩
  intro v
  rw [variance_of_integral_eq_zero (continuous_label v).measurable.aemeasurable (H.linear_mean v),
    NNReal.coe_one, one_mul]
  simpa only [label, sq, one_mulVec] using H.linear_pair v v

theorem Matched.covariance {μ : Measure (Vec d)} (M : Matched μ 1) :
    CenteredCov μ (1 : Cov d) := by
  refine ⟨M.coordinates, fun i => ?_, fun i j => ?_⟩
  · simpa [label, single_dotProduct] using M.centered.mean (Pi.single i 1)
  · let e (k : Fin d) : Vec d := Pi.single k 1
    have h (v : Vec d) : ∫ x, (v ⬝ᵥ x)^2 ∂μ = v ⬝ᵥ v := by
      have hv := M.var v
      rw [variance_of_integral_eq_zero (continuous_label v).measurable.aemeasurable
        (M.centered.mean v), NNReal.coe_one, one_mul] at hv
      exact hv
    have t := h (e i + e j)
    simp only [add_dotProduct, dotProduct_add, e, single_dotProduct, one_mul,
      Pi.single_apply, if_true, Matrix.one_apply] at t ⊢
    have p (k) : Integrable (fun x => x k ^ 2) μ := (M.coordinates k).integrable_sq
    have r : Integrable (fun x => x i * x j) μ :=
      (M.coordinates i).integrable_mul (M.coordinates j)
    have s (k) : ∫ x, x k ^ 2 ∂μ = 1 := by simpa [e, single_dotProduct] using h (e k)
    simp_rw [show ∀ a b : ℝ, (a+b)^2 = a^2 + b^2 + 2*(a*b) by intros; ring] at t
    have pi : Integrable (fun x => x i ^ 2 + x j ^ 2) μ := (p i).add (p j)
    rw [integral_add pi (r.const_mul 2), integral_add (p i) (p j),
      integral_const_mul, s, s] at t
    simp only [@eq_comm _ j i] at t
    linarith

namespace LocalGreen

variable (C : LocalGreen d l) (F : Frame d l) {μ : Measure (Labels d)}

theorem supported (H : CenteredCov μ C.K) : ∀ᵐ x ∂μ, Solution l x := by
  let v : Labels d := fun i => match i with | none => -l | some _ => 1
  have hv : v ᵥ* C.K = 0 := by
    funext j
    rw [vecMul, dotProduct, Fintype.sum_option]
    have e := C.column j
    simp only [v, one_mul, Pi.zero_apply, neg_mul]
    exact neg_add_eq_zero.mpr e.symm
  filter_upwards [H.annihilate hv] with x hx
  rw [dotProduct, Fintype.sum_option] at hx
  simp only [v, one_mul, neg_mul] at hx
  exact (neg_add_eq_zero.mp hx).symm

theorem matched [IsFiniteMeasure μ] (H : CenteredCov μ C.K) :
    Matched (μ.map (C.whiten F).mulVec) 1 := by
  have e := H.map (C.whiten F)
  rw [C.chart_cov] at e
  haveI := Measure.isFiniteMeasure_map (μ := μ) (f := (C.whiten F).mulVec)
  exact e.matched

theorem recover (H : CenteredCov μ C.K) :
    (μ.map (C.whiten F).mulVec).map (C.A F).mulVec = μ := by
  rw [Measure.map_map (continuous_applyMatrix _).measurable (continuous_applyMatrix _).measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [C.supported H] with x hx
  exact C.reconstruction F hx

end LocalGreen
end GaussianWave

end

/-!
# Raw families of consistent star distributions

The coordinate changes are inverse on the solution space. The overlap
condition uses the actual ordered root and neighbour labels before
standardization and the corresponding linear forms afterwards.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal MatrixOrder

variable {d : ℕ} {l : ℝ} {T : Type*} [Fintype T] [DecidableEq T] {B : Types T}

def rawPair (i : Fin d) (x : Labels d) := (x none, x (some i))
def reversePair (i : Fin d) (x : Labels d) := (x (some i), x none)

theorem measurable_rawPair (i : Fin d) : Measurable (rawPair i) :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)

theorem measurable_reversePair (i : Fin d) : Measurable (reversePair i) :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)

structure RawFamily (B : Types T) where
  μ : (a : T) → Measure (Labels (B.deg a))
  prob : ∀ a, IsProbabilityMeasure (μ a)
  agree : ∀ a i b j, B.dst a i = b → B.dst b j = a →
    IdentDistrib (rawPair i) (reversePair j) (μ a) (μ b)

namespace RawFamily
attribute [instance] prob

variable (P : RawFamily B) (C : Boundary B l) (F : Frames B l)

def Eigen : Prop := ∀ a, CenteredCov (P.μ a) (C.data a).K

def intrinsic (a : T) := (P.μ a).map (F a).Uᵀ.mulVec
def edge (a : T) (i : Fin (B.deg a)) := (P.μ a).map (toPair ∘ rawPair i)
def FiniteStars : Prop := ∀ a, FiniteEntropy (P.intrinsic F a)
def delta := contrast B (fun a => entropy (P.intrinsic F a)) (fun a i => entropy (P.edge a i))

theorem eigenvector (M : P.Eigen C) (a : T) :
    ∀ᵐ x ∂P.μ a, Solution l x := (C.data a).supported (M a)

def standardize (M : P.Eigen C) : StarLaws (C.system F) where
  μ a := (P.μ a).map ((C.data a).whiten (F a)).mulVec
  prob _ := Measure.isProbabilityMeasure_map (continuous_applyMatrix _).measurable.aemeasurable
  agree a i b j hi hj := by
    refine ⟨((continuous_label _).prodMk (continuous_label _)).measurable.aemeasurable,
      ((continuous_label _).prodMk (continuous_label _)).measurable.aemeasurable, ?_⟩
    have e := (P.agree a i b j hi hj).map_eq
    have ea := congrArg (fun ν => Measure.map (rawPair i) ν) ((C.data a).recover (F a) (M a))
    have eb := congrArg (fun ν => Measure.map (reversePair j) ν) ((C.data b).recover (F b) (M b))
    dsimp only at ea eb
    rw [Measure.map_map (measurable_rawPair _) (continuous_applyMatrix _).measurable] at ea
    rw [Measure.map_map (measurable_reversePair _) (continuous_applyMatrix _).measurable] at eb
    exact ea.trans (e.trans eb.symm)

def realize (S : StarLaws (C.system F)) : RawFamily B where
  μ a := (S.μ a).map ((C.data a).A (F a)).mulVec
  prob _ := Measure.isProbabilityMeasure_map (continuous_applyMatrix _).measurable.aemeasurable
  agree a i b j hi hj := by
    refine ⟨(measurable_rawPair _).aemeasurable, (measurable_reversePair _).aemeasurable, ?_⟩
    rw [Measure.map_map (measurable_rawPair _) (continuous_applyMatrix _).measurable,
      Measure.map_map (measurable_reversePair _) (continuous_applyMatrix _).measurable]
    exact (S.agree a i b j hi hj).map_eq

@[ext] theorem ext {P Q : RawFamily B} (h : ∀ a, P.μ a = Q.μ a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

theorem recover (M : P.Eigen C) : realize C F (P.standardize C F M) = P :=
  ext fun a => (C.data a).recover (F a) (M a)

theorem matched (M : P.Eigen C) (a : T) : Matched ((P.standardize C F M).μ a) 1 :=
  (C.data a).matched (F a) (M a)

variable (S : StarLaws (C.system F))

theorem realize_eigen (M : ∀ a, Matched (S.μ a) 1) : (realize C F S).Eigen C := by
  intro a
  have e := (M a).covariance.map ((C.data a).A (F a))
  rw [Matrix.mul_one, LocalGreen.gram] at e
  exact e

theorem whiten_realize (a : T) :
    ((realize C F S).μ a).map ((C.data a).whiten (F a)).mulVec = S.μ a := by
  change ((S.μ a).map ((C.data a).A (F a)).mulVec).map _ = _
  rw [map_matrix_product, LocalGreen.chart_left, show (1 : Cov (B.deg a)).mulVec = id
    from funext one_mulVec, Measure.map_id]

theorem realize_intrinsic (a : T) :
    (realize C F S).intrinsic F a = (S.μ a).map ((C.data a).rootMatrix (F a)).mulVec := by
  unfold intrinsic
  change ((S.μ a).map ((C.data a).A (F a)).mulVec).map _ = _
  rw [map_matrix_product, LocalGreen.A, ← Matrix.mul_assoc, Frame.orthonormal, Matrix.one_mul]

theorem realize_edge (a : T) (i : Fin (B.deg a)) :
    (realize C F S).edge a i =
      (S.edgeLaw a i).map (CFC.sqrt (((C.system F).star a).K i)).mulVec := by
  let D := (C.system F).star a
  have e : CFC.sqrt (D.K i) * D.J i = edgeL D.a (D.b i) := by
    rw [Star.J, edgeJ, Star.K, ← Matrix.mul_assoc, mul_nonsing_inv _ (D.edge i).sqrt_unit,
      Matrix.one_mul]
  unfold edge StarLaws.edgeLaw
  change ((S.μ a).map ((C.data a).A (F a)).mulVec).map _ = _
  rw [Measure.map_map (toPair_measurable.comp (measurable_rawPair _))
    (continuous_applyMatrix _).measurable, map_matrix_product, e]
  congr 1
  exact funext (edge_observation D.a (D.b i))

def wave : RawFamily B := realize C F (StarLaws.wave (C.system F))

theorem wave_eigen : (wave C F).Eigen C :=
  realize_eigen C F _ fun a => (StarLaws.wave_spherical _ a).matched

theorem wave_gaussian (a : T) : IsGaussian ((wave C F).μ a) := by
  haveI := (StarLaws.wave_spherical (C.system F) a).gaussian
  exact isGaussian_map (μ := (StarLaws.wave (C.system F)).μ a)
    (LinearMap.toContinuousLinearMap ((C.data a).A (F a)).mulVecLin)

theorem gaussian_iff (M : P.Eigen C) (a : T) : IsGaussian (P.μ a) ↔ P.μ a = (wave C F).μ a := by
  refine ⟨fun h => ?_, fun he => he.symm ▸ wave_gaussian C F a⟩
  let S := P.standardize C F M
  haveI : IsGaussian (S.μ a) :=
    isGaussian_map (μ := P.μ a) (LinearMap.toContinuousLinearMap
      ((C.data a).whiten (F a)).mulVecLin)
  have u : Spherical (S.μ a) 1 := by
    intro v
    have he := IsGaussian.map_eq_gaussianReal (μ := S.μ a) (labelL v)
    change (S.μ a).map (label v) = gaussianReal (∫ x, label v x ∂S.μ a)
      (Var[label v; S.μ a]).toNNReal at he
    have m : Matched (S.μ a) 1 := P.matched C F M a
    rw [he, m.centered.mean, m.var]
    congr 1
    apply NNReal.eq
    rw [spread_val, Real.coe_toNNReal]
    exact mul_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have e : S.μ a = (StarLaws.wave (C.system F)).μ a :=
    u.eq_normal zero_lt_one NNReal.coe_one
  exact ((C.data a).recover (F a) (M a)).symm.trans
    (congrArg (Measure.map ((C.data a).A (F a)).mulVec) e)

theorem wave_unique (F' : Frames B l) : wave C F = wave C F' :=
  ext fun a => (gaussian_iff _ C F' (wave_eigen C F) a).mp (wave_gaussian C F a)

end RawFamily
end GaussianWave

end

/-!
# Radius-zero comparison with intrinsic star entropy and ordinary edge entropy
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal MatrixOrder

variable {d : ℕ} {l : ℝ} {T : Type*} [Fintype T] [DecidableEq T] {B : Types T}

theorem Spherical.finite_entropy {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
    (N : Spherical μ 1) : FiniteEntropy μ := by
  have he := N.eq_normal (t := 1) zero_lt_one NNReal.coe_one
  have h : μ ≪ volume := he.symm ▸ normal_ac _ _
  exact ⟨h, (N.matched.cross_integrable 1).congr (h (by
    rw [he]; exact (normal_log _ _).symm))⟩

theorem Frame.transition (F F' : Frame d l) :
    (F'.Uᵀ * F.U)ᵀ * (F'.Uᵀ * F.U) = 1 := by
  have e : F'.U * (F'.Uᵀ * F.U) = F.U := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact F'.onto _ (F.into _)
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, e, F.orthonormal]

theorem Frame.det_transition (F F' : Frame d l) : |(F'.Uᵀ * F.U).det| = 1 := by
  have e := congrArg Matrix.det (F.transition F')
  rw [det_mul, det_transpose, det_one] at e
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, sq, e, one_pow])

namespace RawFamily

variable (P : RawFamily B) (C : Boundary B l) (F : Frames B l) (S : StarLaws (C.system F))

theorem finite_iff :
    (realize C F S).FiniteStars F ↔ ∀ a, FiniteEntropy (S.μ a) := by
  unfold FiniteStars
  exact forall_congr' fun a => by
    rw [realize_intrinsic, matrix_finite_iff ((C.data a).root_unit _)]

theorem wave_finite : (wave C F).FiniteStars F :=
  (finite_iff C F _).mpr (fun a => (StarLaws.wave_spherical _ a).finite_entropy)

theorem finite_standardize (M : P.Eigen C) (H : P.FiniteStars F) :
    ∀ a, FiniteEntropy ((P.standardize C F M).μ a) :=
  (finite_iff C F _).mp (by rw [recover]; exact H)

def starCorrection (a : T) := Real.log ((C.data a).sigma (F a)).det / 2
def edgeCorrection (a : T) (i : Fin (B.deg a)) :=
  Real.log (((C.system F).star a).K i).det / 2

theorem intrinsic_entropy {a : T} (H : FiniteEntropy (S.μ a)) :
    entropy ((realize C F S).intrinsic F a) = entropy (S.μ a) + starCorrection C F a := by
  rw [realize_intrinsic, (H.matrix ((C.data a).root_unit _)).2, LocalGreen.rootMatrix,
    sqrt_det_log ((C.data a).sigma_pos _)]
  rfl

theorem edge_entropy {a : T} (i : Fin (B.deg a)) (M : Matched (S.μ a) 1)
    (H : FiniteEntropy (S.μ a)) :
    FiniteEntropy ((realize C F S).edge a i) ∧
    entropy ((realize C F S).edge a i) = entropy (S.edgeLaw a i) + edgeCorrection C F a i := by
  let D := (C.system F).star a
  have h : FiniteEntropy (S.edgeLaw a i) :=
    projected_entropy M (StarLaws.wave_spherical (C.system F) a) H (D.coisometry i)
  rw [realize_edge]
  have e := h.matrix (D.edge i).sqrt_unit
  rw [sqrt_det_log (D.edge i).edge_posDef] at e
  exact e

theorem finite_edge (M : P.Eigen C) (H : P.FiniteStars F) (a : T) (i : Fin (B.deg a)) :
    FiniteEntropy (P.edge a i) := by
  have h := (edge_entropy C F _ i (P.matched C F M a) (P.finite_standardize C F M H a)).1
  rw [recover] at h
  exact h

theorem delta_eq_corrected (M : ∀ a, Matched (S.μ a) 1) (H : ∀ a, FiniteEntropy (S.μ a)) :
    (realize C F S).delta F = S.corrected (starCorrection C F) (edgeCorrection C F) := by
  unfold delta StarLaws.corrected
  simp_rw [fun a => intrinsic_entropy C F S (H a),
    fun a i => (edge_entropy C F S i (M a) (H a)).2]

/-- Intrinsic entropy comparison for raw star laws. The only analytic
assumption is finite intrinsic entropy at each starting star. -/
theorem maximum (E : Expanding B) (M : P.Eigen C) (H : P.FiniteStars F) :
    P.delta F ≤ (wave C F).delta F ∧
      (P.delta F = (wave C F).delta F ↔ ∀ a, P.μ a = (wave C F).μ a) := by
  let S := P.standardize C F M
  let W := StarLaws.wave (C.system F)
  have m : ∀ a, Matched (S.μ a) 1 := P.matched C F M
  have n : ∀ a, Spherical (W.μ a) 1 := StarLaws.wave_spherical _
  have h : ∀ a, FiniteEntropy (S.μ a) := P.finite_standardize C F M H
  have p := S.comparison_with_jacobians W E (C.regular F) m n h
    (starCorrection C F) (edgeCorrection C F)
  rw [← delta_eq_corrected C F S m h,
    ← delta_eq_corrected C F W (fun a => (n a).matched) (fun a => (n a).finite_entropy),
    show realize C F S = P from P.recover C F M] at p
  refine ⟨p.1, fun he a => ?_, fun he => by rw [ext he]⟩
  exact ((C.data a).recover (F a) (M a)).symm.trans
    (congrArg (Measure.map ((C.data a).A (F a)).mulVec) (p.2.mp he a))

theorem equality_iff_gaussian (E : Expanding B) (M : P.Eigen C) (H : P.FiniteStars F) :
    P.delta F = (wave C F).delta F ↔ ∀ a, IsGaussian (P.μ a) :=
  (P.maximum C F E M H).2.trans (forall_congr' fun a => (P.gaussian_iff C F M a).symm)

/-- Comparison against any given centered Gaussian family of the prescribed covariance. -/
theorem comparison (W : RawFamily B) (E : Expanding B) (M : P.Eigen C)
    (N : W.Eigen C) (G : ∀ a, IsGaussian (W.μ a)) (H : P.FiniteStars F) :
    P.delta F ≤ W.delta F ∧ (P.delta F = W.delta F ↔ ∀ a, P.μ a = W.μ a) := by
  rw [show W = wave C F from ext fun a => (W.gaussian_iff C F N a).mp (G a)]
  exact P.maximum C F E M H

/-- Intrinsic entropy does not depend on the choice of orthonormal frame. -/
theorem frame_change (F' : Frames B l) (M : P.Eigen C) (H : P.FiniteStars F) :
    P.FiniteStars F' ∧ P.delta F' = P.delta F := by
  have h (a : T) : FiniteEntropy (P.intrinsic F' a) ∧
      entropy (P.intrinsic F' a) = entropy (P.intrinsic F a) := by
    have he : P.intrinsic F' a = (P.intrinsic F a).map ((F' a).Uᵀ * (F a).U).mulVec := by
      unfold intrinsic
      rw [Measure.map_map (continuous_applyMatrix _).measurable
        (continuous_applyMatrix _).measurable]
      apply Measure.map_congr
      filter_upwards [P.eigenvector C M a] with x hx
      rw [Function.comp_apply, ← mulVec_mulVec, (F a).onto _ hx]
    have hdet := (F a).det_transition (F' a)
    have hu : IsUnit ((F' a).Uᵀ * (F a).U).det :=
      isUnit_iff_ne_zero.mpr (abs_pos.mp (by rw [hdet]; exact zero_lt_one))
    haveI : IsProbabilityMeasure (P.intrinsic F a) :=
      Measure.isProbabilityMeasure_map (continuous_applyMatrix _).measurable.aemeasurable
    rw [he, ((H a).matrix hu).2, hdet, Real.log_one, add_zero]
    exact ⟨((H a).matrix hu).1, rfl⟩
  refine ⟨fun a => (h a).1, ?_⟩
  unfold delta
  simp_rw [fun a => (h a).2]

end RawFamily
end GaussianWave

end
