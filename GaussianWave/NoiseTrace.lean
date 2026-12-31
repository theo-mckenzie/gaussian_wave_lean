import GaussianWave.NoiseComparison
import GaussianWave.SpectralAverages

/-!
# Resolvent covariance on a finite graph and its Gaussian entropy

The positive height η is fixed. The scalar s below denotes the variance
of the additional scaling, so the random vector is multiplied by √s.
-/

noncomputable section
namespace GaussianWave
open Fintype Matrix MeasureTheory Counting Config
open scoped Classical

def window (l η x : ℝ) := η^2 / ((x-l)^2 + η^2)
def logWindow (l η x : ℝ) := Real.log (window l η x)
def finiteNoise {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (l η : ℝ) :=
  η^2 • ((M - l • (1 : Matrix ι ι ℝ))^2 + η^2 • (1 : Matrix ι ι ℝ))⁻¹

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (h : M.IsHermitian)
    (l : ℝ) {η s : ℝ}

theorem window_pos (a : 0 < η) (x : ℝ) : 0 < window l η x := by
  unfold window
  positivity

theorem window_le (a : 0 < η) (x : ℝ) : window l η x ≤ 1 := by
  apply (div_le_one (by positivity : 0 < (x-l)^2 + η^2)).mpr
  linarith [sq_nonneg (x-l)]

theorem continuous_logWindow (a : 0 < η) : Continuous (logWindow l η) := by
  exact Continuous.log (continuous_const.div (by fun_prop) (fun x => (show 0 < (x-l)^2+η^2 by positivity).ne'))
    (fun x => (window_pos l a x).ne')

include h in
theorem finiteNoise_eq (a : 0 < η) :
    finiteNoise M l η = Eigenbasis.apply h (window l η) := by
  have q : (M - l • (1 : Matrix ι ι ℝ))^2 + η^2 • (1 : Matrix ι ι ℝ) =
      Eigenbasis.apply h (fun x => (x-l)^2 + η^2) := by
    have g : M - l • (1 : Matrix ι ι ℝ) = Eigenbasis.apply h (fun x => x-l) := by
      rw [← Eigenbasis.minus h (fun x => x) (fun _ => l),
        Eigenbasis.variable_eq,Eigenbasis.constant]
    rw [g,pow_two,← Eigenbasis.constant h (η^2),Eigenbasis.times,Eigenbasis.plus]
    simp only [pow_two]
  rw [finiteNoise,q,Eigenbasis.inverse _ _ (fun i => by positivity),Eigenbasis.scale]
  unfold window
  simp only [div_eq_mul_inv]

include h in
theorem finiteNoise_positive (a : 0 < η) : (finiteNoise M l η).PosDef := by
  rw [finiteNoise_eq h l a]
  exact Eigenbasis.pos _ _ (fun _ => window_pos _ a _)

include h in
theorem finiteNoise_logdet (a : 0 < η) :
    Real.log (finiteNoise M l η).det = ∑ i, logWindow l η (h.eigenvalues i) := by
  rw [finiteNoise_eq h l a,Eigenbasis.det,Real.log_prod _ _ (fun i _ => (window_pos _ a _).ne')]
  rfl

namespace Ambient

def gaussianLaw (M : Matrix ι ι ℝ) (s : ℝ) :=
  (normal (card ι) s).map (raw M).mulVec

theorem gaussian_entropy (p : M.PosDef) (b : 0 < s) :
    FiniteEntropy (gaussianLaw M s) ∧
    entropy (gaussianLaw M s) = normalH (card ι) s + Real.log M.det / 2 := by
  haveI := normal_prob (card ι) b
  obtain ⟨f,e⟩ := ((normal_entropy _ b).1.matrix (raw_unit M p))
  have u := congrArg Matrix.det (raw_cov M p)
  rw [det_mul,det_transpose,det_submatrix_equiv_self,← sq] at u
  refine ⟨f,?_⟩
  rw [gaussianLaw,e,(normal_entropy _ b).2,← u,Real.log_pow,Real.log_abs]
  push_cast
  ring

end Ambient
end GaussianWave

end

/-!
# Finite-graph side of the noise entropy identity

The entropy here is conditional on the sampled graph. Averaging over
uniform shuffles includes all parallel-edge and loop multiplicities.
-/

noncomputable section
namespace GaussianWave.Types.Parts
open Fintype Counting Config Config.Numbering Filter Topology
open scoped Classical
attribute [local instance 2000] shFinite

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (P : B.Parts) (D : TypedTree B V) (E : Expanding B)
    (l : ℝ) {η s : ℝ}

def noiseEntropy (l η s : ℝ) (g : Shuffle P.color) :=
  entropy (Ambient.gaussianLaw (finiteNoise (P.matrix (P.draw g)) l η) s) / (P.N : ℝ)

theorem per_site (a : 0 < η) (b : 0 < s) (g : Shuffle P.color) :
    P.noiseEntropy l η s g =
      normalH 1 s + P.spectralAverage g (logWindow l η) / 2 := by
  have h := P.hermitian (P.draw g)
  have u := (Ambient.gaussian_entropy (finiteNoise_positive h l a) b).2
  rw [noiseEntropy,u,finiteNoise_logdet h l a,spectralAverage,roots,Law.mean_uniform,P.sites]
  unfold normalH eigen
  have e : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  push_cast
  field_simp

def conditionalNoise (l η s : ℝ) := (draws P.color).mean (P.noiseEntropy l η s)

theorem average_noise (a : 0 < η) (b : 0 < s) :
    P.conditionalNoise l η s = normalH 1 s +
    (2:ℝ)⁻¹ * (draws P.color).mean (fun g => P.spectralAverage g (logWindow l η)) := by
  have f : P.noiseEntropy l η s = (fun _ => normalH 1 s) +
      (2:ℝ)⁻¹ • (fun g => P.spectralAverage g (logWindow l η)) := by
    funext g
    rw [P.per_site l a b,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [conditionalNoise,f,map_add,map_smul,Law.avg_const,smul_eq_mul]

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
include grow

theorem finite_noise_limit (a : 0 < η) (b : 0 < s) :
    Tendsto (fun n => (Z n).conditionalNoise l η s) atTop
      (𝓝 (normalH 1 s + D.spectralValue E (logWindow l η) / 2)) := by
  simp_rw [average_noise _ l a b,div_eq_inv_mul]
  exact ((spectral_expectation D E Z grow _ (continuous_logWindow l a)).const_mul _).const_add _

end GaussianWave.Types.Parts

end

/-!
# Spectral window and the imaginary part of the resolvent

The convention is G(z) = (A-z)⁻¹. We first identify the full operator
by a left inverse calculation and then take the diagonal.
-/

noncomputable section
namespace GaussianWave.TypedTree
open Set
open scoped Classical ComplexConjugate InnerProductSpace

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (E : Expanding B) (l : ℝ) {η : ℝ}

def rad (l η x : ℝ) := ((x-l)^2+η^2)⁻¹
def disp (l η x : ℝ) := (x-l) * rad l η x

theorem rad_cont (a : 0 < η) : Continuous (rad l η) :=
  Continuous.inv₀ (by fun_prop) (fun x => (show 0 < (x-l)^2+η^2 by positivity).ne')

theorem disp_cont (a : 0 < η) : Continuous (disp l η) :=
  (continuous_id.sub continuous_const).mul (rad_cont l a)

theorem cfc_center :
    cfc (fun x : ℝ => x - l) D.A = D.A - l • (1 : Waves V →L[ℂ] Waves V) := by
  rw [cfc_sub (fun x : ℝ => x) (fun _ => l) D.A continuous_id.continuousOn continuous_const.continuousOn,cfc_id' ℝ D.A (D.self_adjoint _),cfc_const l _ (D.self_adjoint _),
    Algebra.algebraMap_eq_smul_one]

theorem cfc_disp (a : 0 < η) :
    (D.A - l • (1 : Waves V →L[ℂ] Waves V)) * cfc (rad l η) D.A = cfc (disp l η) D.A := by
  rw [← D.cfc_center,← cfc_mul _ _ _ (by fun_prop) (rad_cont l a).continuousOn]
  rfl

theorem cfc_identity (a : 0 < η) :
    (D.A - l • (1 : Waves V →L[ℂ] Waves V)) * cfc (disp l η) D.A +
      η^2 • cfc (rad l η) D.A = 1 := by
  rw [← D.cfc_center,← cfc_mul _ _ _ (by fun_prop) (disp_cont l a).continuousOn,
    ← cfc_const_mul _ _ _ (rad_cont l a).continuousOn,
    ← cfc_add D.A (fun x => (x-l) * disp l η x) (fun x => η^2 * rad l η x)
      ((continuous_id.sub continuous_const).mul (disp_cont l a)).continuousOn
      ((continuous_const.mul (rad_cont l a)).continuousOn)]
  have h : (fun x => (x-l) * disp l η x + η^2 * rad l η x) = fun _ => 1 := by
    funext x
    rw [disp,← mul_assoc,← sq,← add_mul,rad,mul_inv_cancel₀ (by positivity)]
  rw [h]
  exact cfc_one ℝ D.A (D.self_adjoint _)

theorem resolvent_expansion (a : 0 < η) :
    -resolvent D.A (spectralPoint l η) =
      cfc (disp l η) D.A + ((η:ℂ)*Complex.I) • cfc (rad l η) D.A := by
  let U := Waves V →L[ℂ] Waves V
  let L : U := algebraMap ℂ U (spectralPoint l η) - D.A
  let s := (η:ℂ) * Complex.I
  have u : IsUnit L := spectrum.notMem_iff.mp
    (D.outside_spectrum univ (w := spectralPoint l η) (by simpa [spectralPoint] using a))
  have g : L = -(D.A - l • (1 : Waves V →L[ℂ] Waves V)) + s • (1 : U) := by
    unfold L spectralPoint
    rw [Algebra.algebraMap_eq_smul_one,add_smul,Complex.coe_smul]
    abel
  have r : s * s = -(↑(η^2 : ℝ) : ℂ) := by
    unfold s
    rw [mul_mul_mul_comm,Complex.I_mul_I,Complex.ofReal_pow]
    ring
  have h : L * (cfc (disp l η) D.A + s • cfc (rad l η) D.A) = -(1 : U) := by
    rw [g,add_mul,mul_add,mul_add,neg_mul,neg_mul,mul_smul_comm,D.cfc_disp l a,
      smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,smul_smul,r,neg_smul,Complex.coe_smul]
    have e := D.cfc_identity l a
    conv_rhs => rw [← e]
    abel
  have w := congrArg (fun T : U => Ring.inverse L * T) h
  dsimp only at w
  rw [← mul_assoc,Ring.inverse_mul_cancel _ u,one_mul,mul_neg,mul_one] at w
  exact w.symm

end GaussianWave.TypedTree

end

/-!
# Diagonal identification at positive heights
-/

noncomputable section
namespace GaussianWave.TypedTree
open Set
open scoped Classical ComplexConjugate InnerProductSpace

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (E : Expanding B) (l : ℝ) {η : ℝ}

theorem diagonal_real (f : ℝ → ℝ) (x : V) :
    ((cfc f D.A (unitVector x)) x).im = 0 := by
  let U := cfc f D.A
  have a : IsSelfAdjoint U := cfc_predicate f D.A
  have r : (⟪unitVector x,U (unitVector x)⟫_ℂ).im = 0 :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp a).im_inner_self_apply _
  change (⟪lp.single 2 x (1:ℂ),U (unitVector x)⟫_ℂ).im = 0 at r
  rw [lp.inner_single_left] at r
  change ((U (unitVector x)) x * conj 1).im = 0 at r
  rwa [map_one,mul_one] at r

theorem window_entry (a : 0 < η) (x : V) :
    sourceForm x (cfc (window l η) D.A) = η * (D.column univ (spectralPoint l η) x x).im := by
  have q : D.column univ (spectralPoint l η) x =
      cfc (disp l η) D.A (unitVector x) +
      ((η:ℂ)*Complex.I) • cfc (rad l η) D.A (unitVector x) := by
    have e := congrArg (fun T : Waves V →L[ℂ] Waves V => T (unitVector x))
      (D.resolvent_expansion l a)
    exact e
  have r : window l η = fun x => η^2 * rad l η x := by
    funext y
    exact div_eq_mul_inv _ _
  rw [q,r,cfc_const_mul _ _ _ (rad_cont l a).continuousOn,map_smul,smul_eq_mul]
  change η^2 * ((cfc (rad l η) D.A (unitVector x)) x).re =
    η * (((cfc (disp l η) D.A (unitVector x)) x) +
      ((η:ℂ)*Complex.I) * ((cfc (rad l η) D.A (unitVector x)) x)).im
  rw [Complex.add_im,D.diagonal_real,Complex.mul_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

def fullG (l η : ℝ) (x : V) := D.column univ (spectralPoint l η) x x

theorem window_value (a : 0 < η) :
    D.spectralValue E (window l η) =
      ∑ i, B.w i * (η * (D.fullG l η (D.root E i)).im) := by
  unfold spectralValue
  simp_rw [D.window_entry l a]
  rfl

end GaussianWave.TypedTree

end
