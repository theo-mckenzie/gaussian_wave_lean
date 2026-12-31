import GaussianWave.IntrinsicEntropy

/-!
# Centering and covariance without moment matching

The positive-time part of Lemma 5.3 also applies to uncentered inputs
and singular initial laws of finite second moment.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped MatrixOrder NNReal

variable {d m : ℕ} {μ γ : Measure (Vec d)} {K : Cov d} {t : ℝ}

theorem SecondMoment.coordinates (H : SecondMoment μ) : ScoreL2 μ id := by
  intro i
  apply (memLp_two_iff_integrable_sq (continuous_apply i).aestronglyMeasurable).mpr
  apply Integrable.mono' H (Continuous.aestronglyMeasurable (by simp only [id]; fun_prop))
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem SecondMoment.matrix (H : SecondMoment μ) (A : Matrix (Fin m) (Fin d) ℝ) :
    SecondMoment (μ.map A.mulVec) := by
  rw [SecondMoment, integrable_map_measure (quadratic_cont _).aestronglyMeasurable
    (continuous_applyMatrix A).measurable.aemeasurable]
  exact (H.coordinates.matrix A).dot (H.coordinates.matrix A)

theorem CenteredCov.psd (H : CenteredCov μ K) : K.PosSemidef := by
  constructor
  · ext i j
    change K j i = K i j
    rw [← H.pair, ← H.pair]
    simp_rw [mul_comm]
  · intro v
    rw [star_trivial, ← H.linear_pair]
    exact integral_nonneg fun _ => mul_self_nonneg _

def translateLaw (μ : Measure (Vec d)) (v : Vec d) := μ.map (fun x => x-v)
def means (μ : Measure (Vec d)) : Vec d := fun i => ∫ x, x i ∂μ
def centeredLaw (μ : Measure (Vec d)) := translateLaw μ (means μ)
def covarianceMatrix (μ : Measure (Vec d)) : Cov d :=
  Matrix.of fun i j => ∫ x, (x i - means μ i) * (x j - means μ j) ∂μ

instance translate_prob [IsProbabilityMeasure μ] (v : Vec d) :
    IsProbabilityMeasure (translateLaw μ v) := Measure.isProbabilityMeasure_map (by fun_prop)

instance centered_prob [IsProbabilityMeasure μ] : IsProbabilityMeasure (centeredLaw μ) :=
  translate_prob _

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]

theorem SecondMoment.center (H : SecondMoment μ) : CenteredCov (centeredLaw μ) (covarianceMatrix μ) := by
  have h : Measurable (fun x : Vec d => x-means μ) := by fun_prop
  unfold centeredLaw translateLaw
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · exact (memLp_map_measure_iff (continuous_apply i).aestronglyMeasurable
      h.aemeasurable).mpr ((H.coordinates i).sub (memLp_const _))
  · rw [integral_map h.aemeasurable (continuous_apply i).aestronglyMeasurable]
    simp only [Pi.sub_apply]
    have hi : Integrable (fun x => x i) μ := (H.coordinates i).integrable (by norm_num)
    rw [integral_sub hi (integrable_const _),
      integral_const, show μ.real univ = 1 by simp, one_smul]
    exact sub_self _
  · rw [integral_map h.aemeasurable
      ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable]
    rfl

theorem FiniteEntropy.translate (H : FiniteEntropy μ) (v : Vec d) :
    FiniteEntropy (translateLaw μ v) ∧ entropy (translateLaw μ v) = entropy μ := by
  have E : MeasurableEmbedding (fun x => x-v) := (MeasurableEquiv.subRight v).measurableEmbedding
  have e := (measurePreserving_sub_right volume v).map_eq
  have h := H.1.map E.measurable
  rw [e] at h
  have hd := E.rnDeriv_map μ volume
  rw [e] at hd
  have he : (fun x => logDensity (translateLaw μ v) (x-v)) =ᵐ[μ] logDensity μ := by
    filter_upwards [H.1 hd] with x hx
    rw [logDensity, translateLaw, hx, logDensity]
  have hm : AEStronglyMeasurable (logDensity (translateLaw μ v)) (translateLaw μ v) :=
    (measurable_llr _ _).aestronglyMeasurable
  refine ⟨⟨h, (integrable_map_measure hm E.measurable.aemeasurable).mpr
    (H.2.congr he.symm)⟩, ?_⟩
  unfold translateLaw at he hm
  rw [entropy, translateLaw, integral_map E.measurable.aemeasurable hm, integral_congr_ae he, entropy]

theorem translate_heat (μ γ : Measure (Vec d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (v : Vec d) (t : ℝ) : translateLaw (hotLaw μ γ t) v = hotLaw (translateLaw μ v) γ t := by
  have h : Measurable (fun x => x-v) := by fun_prop
  haveI := Measure.isProbabilityMeasure_map (μ := μ) h.aemeasurable
  unfold translateLaw
  have e := Measure.map_prod_map μ γ h measurable_id
  rw [Measure.map_id] at e
  rw [hotLaw_prod, hotLaw_prod, e, Measure.map_map h (measurable_noisy _),
    Measure.map_map (measurable_noisy _) (by fun_prop)]
  congr 1
  funext x
  simp [noisy, sub_add_eq_add_sub]

namespace CenteredCov
variable (M : CenteredCov μ K)
include M

omit [IsProbabilityMeasure μ] in
theorem second : SecondMoment μ := M.square.dot M.square

theorem shifted_pair (i j : Fin d) (z : Vec d) :
    (∫ x, (x i + z i) * (x j + z j) ∂μ) = K i j + z i * z j := by
  have hp : Integrable (fun x => x i * x j) μ := (M.square i).integrable_mul (M.square j)
  have hi : Integrable (fun x => x i) μ := (M.square i).integrable (by norm_num)
  have hj : Integrable (fun x => x j) μ := (M.square j).integrable (by norm_num)
  have h₁ : Integrable (fun x => x i * x j + z i * x j) μ := hp.add (hj.const_mul _)
  have h₂ : Integrable (fun x => x i * z j + z i * z j) μ :=
    (hi.mul_const _).add (integrable_const _)
  simp_rw [mul_add, add_mul]
  rw [integral_add h₁ h₂, integral_add hp (hj.const_mul _),
    integral_add (hi.mul_const _) (integrable_const _), integral_const_mul, integral_mul_const,
    M.pair, M.mean, M.mean, integral_const]
  simp

theorem hot (N : Spherical γ 1) (ht : 0 < t) :
    CenteredCov (hotLaw μ γ t) (K + t • (1 : Cov d)) := by
  have L := (M.second.heat N t).coordinates
  have m := N.matched.covariance
  refine ⟨L, fun i => ?_, fun i j => ?_⟩
  · have hi : Integrable (fun x => x i) (hotLaw μ γ t) := (L i).integrable (by norm_num)
    have hi₀ : Integrable (fun x => x i) μ := (M.square i).integrable (by norm_num)
    rw [integral_heat hi]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      integral_add hi₀ (integrable_const _), M.mean, integral_const, show μ.real univ = 1 by simp,
      one_mul, zero_add, integral_const_mul, m.mean, mul_zero]
  · have hi : Integrable (fun x => x i * x j) (hotLaw μ γ t) := (L i).integrable_mul (L j)
    have hγ : Integrable (fun x => x i * x j) γ := (m.square i).integrable_mul (m.square j)
    rw [integral_heat hi]
    simp only [Pi.add_apply, M.shifted_pair]
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [show ∀ a b : ℝ, Real.sqrt t * a * (Real.sqrt t * b) = t * (a*b) by
      intro a b; rw [mul_mul_mul_comm, Real.mul_self_sqrt ht.le]]
    rw [integral_add (integrable_const _) (hγ.const_mul _), integral_const_mul, m.pair,
      integral_const, show γ.real univ = 1 by simp, one_smul]
    rfl

end CenteredCov

end GaussianWave

end

/-!
# The Gaussian entropy bound and both sides of the high-noise squeeze

The covariance in this module may be singular before heating. The proof
uses the exact determinant of C+tI, including when the mean is nonzero.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped MatrixOrder NNReal

variable {d : ℕ} {μ γ : Measure (Vec d)} {K : Cov d} {t : ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]

theorem CenteredCov.whiten (M : CenteredCov μ K) (hp : K.PosDef) :
    Matched (μ.map (CFC.sqrt K)⁻¹.mulVec) 1 := by
  have hu := (isUnit_iff_isUnit_det _).mp hp.posDef_sqrt.isUnit
  have hs : ((CFC.sqrt K)⁻¹)ᵀ = (CFC.sqrt K)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hp.posDef_sqrt.inv.isHermitian.eq
  have h : (CFC.sqrt K)⁻¹ * K * ((CFC.sqrt K)⁻¹)ᵀ = 1 := by
    rw [hs]
    conv_lhs => arg 1; arg 2; rw [← CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg]
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul, mul_nonsing_inv _ hu]
  have e := M.map (CFC.sqrt K)⁻¹
  rw [h] at e
  exact e.matched

theorem CenteredCov.entropy_bound (M : CenteredCov μ K) (hp : K.PosDef)
    (H : FiniteEntropy μ) :
    entropy μ ≤ normalH d 1 + Real.log K.det / 2 := by
  have hu := (isUnit_iff_isUnit_det _).mp hp.posDef_sqrt.inv.isUnit
  haveI := Measure.isProbabilityMeasure_map (μ := μ)
    (continuous_applyMatrix (CFC.sqrt K)⁻¹).measurable.aemeasurable
  haveI := normal_prob d zero_lt_one
  have N : Spherical (normal d 1) 1 := by simpa using normal_spherical d zero_lt_one
  have h := initial_cost (M.whiten hp) N (H.matrix hu).1
  have b := h.1.nonneg
  rw [h.2, (H.matrix hu).2, (normal_entropy d zero_lt_one).2,
    det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, Real.log_inv, sqrt_det_log hp] at b
  linarith

theorem SecondMoment.entropy_bound (M : SecondMoment μ) (hp : (covarianceMatrix μ).PosDef)
    (H : FiniteEntropy μ) :
    entropy μ ≤ normalH d 1 + Real.log (covarianceMatrix μ).det / 2 := by
  have h := H.translate (means μ)
  rw [← h.2]
  exact M.center.entropy_bound hp h.1

theorem heat_cov_pos (M : SecondMoment μ) (ht : 0 < t) :
    (covarianceMatrix μ + t • (1 : Cov d)).PosDef :=
  Matrix.PosDef.posSemidef_add M.center.psd (Matrix.PosDef.one.smul ht)

theorem hot_logdet_eq (M : SecondMoment μ) (ht : 0 < t) :
    Real.log (hotCov (covarianceMatrix μ) t).det / 2 =
      normalH d 1 + Real.log (covarianceMatrix μ + t • (1 : Cov d)).det / 2 - d * reference t := by
  have hp := (heat_cov_pos M ht).det_pos
  rw [hotCov_formula, det_smul, Fintype.card_fin, Real.log_mul (by positivity) hp.ne',
    Real.log_pow, Real.log_inv, ← normalH_ref d ht.le, normalH, normalH, mul_one,
    Real.log_mul (x := 2 * Real.pi) (y := 1+t) (by positivity) (by positivity)]
  ring

theorem SecondMoment.hot_bounds (M : SecondMoment μ) (N : Spherical γ 1) :
    HotBounds d (hotEntropy μ γ) (covarianceMatrix μ) := by
  constructor
  · intro t ht
    haveI := normal_prob d ht
    have D := positive_heat μ N ht
    have H := heat_finite M N ht
    rw [N.hot_eq ht] at H D
    have h := entropy_conv_lower (normal_entropy d ht).1 H D
    rw [(normal_entropy d ht).2] at h
    rw [← normal_difference d ht, relativeH, hotEntropy, N.hot_eq ht]
    exact sub_le_sub_right h _
  · intro t ht
    have h := (heat_finite M N ht).translate (means μ)
    rw [translate_heat] at h
    rw [hot_logdet_eq M ht, relativeH, hotEntropy, ← h.2]
    exact sub_le_sub_right ((M.center.hot N ht).entropy_bound (heat_cov_pos M ht) h.1) _

theorem SecondMoment.high (M : SecondMoment μ) (N : Spherical γ 1) :
    Tendsto (relativeH d (hotEntropy μ γ)) atTop (𝓝 0) := (M.hot_bounds N).limit

end GaussianWave

end

/-!
# Entropy continuity down to time zero without covariance matching

We keep the second-moment term in the Gaussian cross entropy. This also
gives the finite edge entropies needed to compare arbitrary inputs with
finite star entropies.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

variable {d m : ℕ} {μ γ : Measure (Vec d)} {t : ℝ} {r : ℝ≥0}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]

theorem Matched.shift_moment (N : Matched γ r) (x : Vec d) :
    (∫ y, (x+y) ⬝ᵥ (x+y) ∂γ) = x ⬝ᵥ x + (d:ℝ)*r := by
  have hi : Integrable (fun y => 2 * (x ⬝ᵥ y)) γ :=
    ((N.square x).integrable (by norm_num)).const_mul _
  have h : Integrable (fun y => x ⬝ᵥ x + 2 * (x ⬝ᵥ y)) γ := (integrable_const _).add hi
  have e (y : Vec d) : (x+y) ⬝ᵥ (x+y) = x ⬝ᵥ x + 2*(x ⬝ᵥ y) + y ⬝ᵥ y := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]; ring
  simp_rw [e]
  have hz : (∫ y, x ⬝ᵥ y ∂γ) = 0 := N.centered.mean x
  rw [integral_add h N.quadratic, integral_add (integrable_const _) hi, integral_const_mul,
    hz, N.trace, integral_const, show γ.real univ = 1 by simp, one_smul, mul_zero, add_zero]

theorem SecondMoment.heat_moment (H : SecondMoment μ) (N : Spherical γ 1) (ht : 0 < t) :
    moment (hotLaw μ γ t) = moment μ + d*t := by
  haveI := normal_prob d ht
  have hi := H.heat N t
  rw [N.hot_eq ht] at hi
  rw [moment, N.hot_eq ht, integral_conv hi]
  simp_rw [(normal_spherical d ht).matched.shift_moment, Real.coe_toNNReal _ ht.le]
  rw [integral_add H (integrable_const _), integral_const, show μ.real univ = 1 by simp, one_smul]
  rfl

namespace SecondMoment
variable (H : SecondMoment μ)
include H

theorem gaussian_integrable (t : ℝ) : Integrable (logKernel t) μ :=
  (integrable_const _).sub (Integrable.div_const H _)

theorem cost_iff (N : Spherical γ r) (hr : 0 < r) : FiniteCost μ γ ↔ FiniteEntropy μ := by
  have e := N.eq_normal (t := r) hr rfl
  have hn : γ ≪ volume := e.symm ▸ normal_ac d r
  have hn' : volume ≪ γ := e.symm ▸ normal_reverse d r
  have hl : logDensity γ =ᵐ[volume] logKernel r := by rw [e]; exact normal_log _ _
  constructor
  · intro h
    have ha := h.ac.trans hn
    have hi := (H.gaussian_integrable r).congr (ha hl.symm)
    exact ⟨ha, (h.finite.add hi).congr (llr_chain h.ac hn)⟩
  · rintro ⟨ha, hi⟩
    have h := ha.trans hn'
    have hq := (H.gaussian_integrable r).congr (ha hl.symm)
    refine ⟨h, (hi.sub hq).congr ?_⟩
    filter_upwards [llr_chain h hn] with x hx
    exact sub_eq_of_eq_add hx.symm

theorem cost_eq (N : Spherical γ r) (hr : 0 < r) (h : FiniteCost μ γ) :
    cost μ γ = normalH d r - entropy μ + (moment μ - d*r)/(2*r) := by
  have e := N.eq_normal (t := r) hr rfl
  have hn : γ ≪ volume := e.symm ▸ normal_ac d r
  have hl : logDensity γ =ᵐ[volume] logKernel r := by rw [e]; exact normal_log _ _
  have eq : logDensity γ =ᵐ[μ] logKernel r := (h.ac.trans hn) hl
  have hi := (H.gaussian_integrable r).congr eq.symm
  have hz := integral_congr_ae (llr_chain h.ac hn)
  rw [integral_add h.finite hi, integral_congr_ae eq] at hz
  unfold logKernel at hz
  rw [integral_sub (integrable_const _) (Integrable.div_const H _), integral_const,
    show μ.real univ = 1 by simp, one_smul, integral_div] at hz
  have hp : 0 < (r:ℝ) := hr
  unfold cost entropy normalH moment
  field_simp
  field_simp at hz
  linarith

theorem finite_project (N : Spherical γ 1) (h : FiniteEntropy μ)
    {J : Matrix (Fin m) (Fin d) ℝ} (hj : J * Jᵀ = 1) :
    FiniteEntropy (μ.map J.mulVec) := by
  have hm := (continuous_applyMatrix J).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := γ) hm.aemeasurable
  exact ((H.matrix J).cost_iff (N.project hj) zero_lt_one).mp
    ((((H.cost_iff N zero_lt_one).mpr h).map hm).1)

theorem low (N : Spherical γ 1) (h : FiniteEntropy μ) :
    Tendsto (relativeH d (hotEntropy μ γ)) (𝓝[>] 0) (𝓝 (entropy μ - entropy γ)) := by
  have K := (H.cost_iff N zero_lt_one).mpr h
  have ac : γ ≪ volume := N.finite_entropy.1
  have hl := K.heat_tendsto ac γ
  have hc : ContinuousAt (fun t : ℝ => (moment μ - d)/(2*(1+t))) 0 := by
    fun_prop (disch := norm_num)
  have e := hc.continuousWithinAt.tendsto.sub hl
  have h₀ : (moment μ - d)/(2*(1+(0:ℝ))) - cost μ γ = entropy μ - entropy γ := by
    rw [H.cost_eq N zero_lt_one K, N.entropy_eq zero_lt_one, NNReal.coe_one]
    ring
  rw [h₀] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < hotScale t := by unfold hotScale; positivity
  have ht' : 0 < t := ht
  rw [(H.heat N t).cost_eq (hot_wave N t) hp (K.heat γ t).1,
    hotScale_val ht'.le, H.heat_moment N ht', normalH_ref d ht'.le, relativeH, hotEntropy]
  ring

end SecondMoment
end GaussianWave

end

/-!
# Actual heat and equality in the absence of moment matching

Every density and score in the profile is the one calculated by Gaussian
convolution. No regularity, endpoint or projection statements are inputs.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

variable {d : ℕ} {μ γ : Measure (Vec d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
  {t : ℝ}

def heatDensityScore (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (N : Spherical γ 1)
    (ht : 0 < t) {ν : Measure (Vec d)} (e : ν = hotLaw μ γ t) : DensityScore ν where
  f := densityAt μ t
  s := scoreAt μ t
  density := by rw [e]; exact positive_heat μ N ht
  l2 := by rw [e]; exact score_square μ N ht

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}

namespace StarLaws
variable (P : StarLaws G)

def FiniteSecond : Prop := ∀ a, SecondMoment (P.μ a)

theorem wave_edge (G : StarSystem B) (a : T) (i : Fin (B.deg a)) :
    Spherical ((wave G).edgeLaw a i) 1 := (wave_spherical G a).project ((G.star a).coisometry i)

def atPositive (t : ℝ) (ht : 0 < t) : Snapshot G :=
  (P.heat (wave G) t).snapshot
    (fun a => heatDensityScore (P.μ a) (wave_spherical G a) ht rfl)
    (fun a i => heatDensityScore (P.edgeLaw a i) (wave_edge G a i) ht (P.heat_edge _ a i t))

def heated (t : ℝ) := if ht : 0 < t then P.atPositive t ht else P.atPositive 1 zero_lt_one

theorem heated_pos (ht : 0 < t) : P.heated t = P.atPositive t ht := dif_pos ht

def densities (t : ℝ) (ht : 0 < t) : Densities (P.heated t) where
  star a := densityAt (P.μ a) t
  edge a i := densityAt (P.edgeLaw a i) t
  star_spec a := by
    rw [P.heated_pos ht]
    exact positive_heat (P.μ a) (wave_spherical G a) ht
  edge_spec a i := by
    rw [P.heated_pos ht]
    exact (heatDensityScore (P.edgeLaw a i) (wave_edge G a i) ht
      (P.heat_edge _ a i t)).density

theorem heated_edge_info (ht : 0 < t) (a : T) (i : Fin (B.deg a)) :
    information (hotLaw (P.edgeLaw a i) ((wave G).edgeLaw a i) t) (scoreAt (P.edgeLaw a i) t) =
      ((P.heated t).f a).edgeInfo i := by
  have hc := (positive_heat (P.edgeLaw a i) (wave_edge G a i) ht).continuous_score
  rw [P.heated_pos ht, ← P.heat_edge, edgeLaw, information, integral_map
    (continuous_applyMatrix _).measurable.aemeasurable]
  · rfl
  · apply Continuous.aestronglyMeasurable
    unfold dotProduct
    fun_prop

variable (H : P.FiniteSecond)

theorem edge_second (H : P.FiniteSecond) (a : T) (i : Fin (B.deg a)) :
    SecondMoment (P.edgeLaw a i) := (H a).matrix _

def profile (H : P.FiniteSecond) : Heat G where
  atTime := P.heated
  starH a := hotEntropy (P.μ a) ((wave G).μ a)
  edgeH a i := hotEntropy (P.edgeLaw a i) ((wave G).edgeLaw a i)
  star_db a := (deBruijn (H a) (wave_spherical G a)).congr_pos
    (fun t ht => by rw [P.heated_pos ht]; rfl)
  edge_db a i := (deBruijn (P.edge_second H a i) (wave_edge G a i)).congr_pos
    (fun _ ht => P.heated_edge_info ht a i)

theorem gap_eq (t : ℝ) : (P.profile H).gap t = (P.heat (wave G) t).delta := by
  unfold Heat.gap delta
  simp_rw [heat_edge]
  rfl

theorem high : Tendsto (P.profile H).gap atTop (𝓝 0) :=
  (P.profile H).at_infinity
    (fun a => ⟨_, (H a).hot_bounds (wave_spherical G a)⟩)
    (fun a i => ⟨_, (P.edge_second H a i).hot_bounds (wave_edge G a i)⟩)

theorem low (F : ∀ a, FiniteEntropy (P.μ a)) :
    Tendsto (P.profile H).gap (𝓝[>] 0) (𝓝 (P.delta - (wave G).delta)) := by
  unfold delta
  rw [← contrast_sub]
  exact (P.profile H).limit_contrast
    (fun a => (H a).low (wave_spherical G a) (F a))
    (fun a i => (P.edge_second H a i).low (wave_edge G a i)
      ((H a).finite_project (wave_spherical G a) (F a) ((G.star a).coisometry i)))

include H in
theorem unrestricted_upper (F : ∀ a, FiniteEntropy (P.μ a)) :
    P.delta ≤ (wave G).delta :=
  sub_nonpos.mp ((P.profile H).upper_bound (P.high H) (P.low H F))

theorem wave_delta (G : StarSystem B) : (wave G).delta = 0 := by
  unfold delta contrast
  apply Finset.sum_eq_zero
  intro a _
  simp_rw [(wave_spherical G a).entropy_eq zero_lt_one,
    fun i => (wave_edge G a i).entropy_eq zero_lt_one, normalH]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem heating {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 * ((P.profile H).gap b - (P.profile H).gap a) =
      (∫ t in Ioc a b, (P.heated t).fisher) ∧
    (∫ t in Ioc a b, (P.heated t).fisher) = (∫ t in Ioc a b, (P.heated t).defect) ∧
    0 ≤ (∫ t in Ioc a b, (P.heated t).defect) :=
  (P.profile H).heating ha hab

theorem common_factors (heq : (P.profile H).gap 1 = (P.profile H).gap 2) :
    ∃ t ∈ Ioc (1 : ℝ) 2, ∀ a i, Factors ((G.star a).J i)
      (rescale (Real.sqrt (1+t)) (densityAt (P.μ a) t))
      (rescale (Real.sqrt (1+t)) (densityAt (P.edgeLaw a i) t)) := by
  obtain ⟨t, ht, _, hf⟩ := (P.profile H).common_planes P.densities heq
  exact ⟨t, ht, hf⟩

end StarLaws
end GaussianWave

end

/-!
# Scaling, normalized heat and its true density
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {d m : ℕ} {μ : Measure (Vec d)} {c t : ℝ}

def scaleLaw {E : Type*} [MeasurableSpace E] [SMul ℝ E] (μ : Measure E) (c : ℝ) :=
  μ.map (fun x => c • x)

instance scale_prob {E : Type*} [MeasurableSpace E] [SMul ℝ E] [MeasurableConstSMul ℝ E]
    {ρ : Measure E} [IsProbabilityMeasure ρ] (c : ℝ) : IsProbabilityMeasure (scaleLaw ρ c) :=
  Measure.isProbabilityMeasure_map (measurable_const_smul c).aemeasurable

theorem scale_matrix (μ : Measure (Vec d)) (c : ℝ) :
    scaleLaw μ c = μ.map (c • (1 : Cov d)).mulVec := by
  unfold scaleLaw
  congr 1
  funext x
  rw [Matrix.smul_mulVec, one_mulVec]

theorem scale_project {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : Measure (ι → ℝ)) (A : Matrix κ ι ℝ) (c : ℝ) :
    (scaleLaw μ c).map A.mulVec = scaleLaw (μ.map A.mulVec) c := by
  unfold scaleLaw
  rw [Measure.map_map (continuous_applyMatrix A).measurable (by fun_prop),
    Measure.map_map (by fun_prop) (continuous_applyMatrix A).measurable]
  simp only [Function.comp_def, mulVec_smul]

theorem scale_det (hc : c ≠ 0) : IsUnit (c • (1 : Cov d)).det := by
  rw [det_smul, det_one, mul_one, isUnit_iff_ne_zero]
  exact pow_ne_zero _ hc

theorem FiniteEntropy.scale [IsProbabilityMeasure μ] (H : FiniteEntropy μ) (hc : c ≠ 0) :
    FiniteEntropy (scaleLaw μ c) ∧ entropy (scaleLaw μ c) = entropy μ + d * Real.log |c| := by
  have h := H.matrix (scale_det hc)
  rw [det_smul, det_one, mul_one, Fintype.card_fin, abs_pow, Real.log_pow] at h
  rw [scale_matrix]
  exact h

theorem SecondMoment.scale (H : SecondMoment μ) (c : ℝ) : SecondMoment (scaleLaw μ c) := by
  rw [scale_matrix]
  exact H.matrix _

theorem scale_volume (d : ℕ) (hc : 0 < c) :
    scaleLaw (volume : Measure (Vec d)) c⁻¹ =
      ENNReal.ofReal (c^d) • (volume : Measure (Vec d)) := by
  have h : volume.map (c⁻¹ • (1 : Cov d)).mulVec =
      ENNReal.ofReal |(c⁻¹ • (1 : Cov d)).det⁻¹| • volume :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi (scale_det (inv_ne_zero hc.ne')).ne_zero
  rw [scale_matrix, h, det_smul, det_one, mul_one, Fintype.card_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos hc d)]

theorem PositiveDensity.scale_law {f : Vec d → ℝ} {s : Vec d → Vec d}
    (D : PositiveDensity μ f s) (hc : 0 < c) :
    scaleLaw μ c⁻¹ = volume.withDensity (fun z => ENNReal.ofReal (rescale c f z)) := by
  let g : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (f (c • z))
  have hg : Measurable g := (D.continuous.comp (continuous_const.smul continuous_id')).measurable.ennreal_ofReal
  have e : (fun z => ENNReal.ofReal (rescale c f z)) = ENNReal.ofReal (c^d) • g := by
    funext z
    exact ENNReal.ofReal_mul (pow_nonneg hc.le d)
  rw [e, withDensity_smul _ hg, ← withDensity_smul_measure, ← scale_volume d hc, D.law]
  ext A hA
  have hm : Measurable (fun x : Vec d => c⁻¹ • x) := by fun_prop
  rw [scaleLaw, Measure.map_apply hm hA, withDensity_apply _ (hA.preimage hm),
    withDensity_apply _ hA, scaleLaw, setLIntegral_map hA hg hm]
  simp only [g, smul_inv_smul₀ hc.ne']

theorem PositiveDensity.scale {f : Vec d → ℝ} {s : Vec d → Vec d}
    (D : PositiveDensity μ f s) (hc : 0 < c) :
    PositiveDensity (scaleLaw μ c⁻¹) (rescale c f) (fun x => c • s (c • x)) := by
  have cf := D.continuous
  have cs := D.continuous_score
  refine ⟨D.scale_law hc, fun z => mul_pos (pow_pos hc _) (D.positive _), ?_, by fun_prop, ?_⟩
  · unfold rescale
    fun_prop
  · intro x v u
    have he (r : ℝ) : c • (x + r • v) = c • x + r • c • v := by
      rw [smul_add, smul_comm c r]
    have hl := (D.line (c • x) (c • v) u).const_add (Real.log (c^d))
    simp only [rescale, he, Real.log_mul (pow_pos hc d).ne' (D.positive _).ne',
      smul_dotProduct]
    rw [dotProduct_smul] at hl
    exact hl

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}

namespace StarLaws
variable (P : StarLaws G)

def scale (c : ℝ) : StarLaws G where
  μ a := scaleLaw (P.μ a) c
  prob _ := inferInstance
  agree a i b j hi hj := by
    let L := pairL (G.star a).a ((G.star a).b i)
    let M := pairL ((G.star b).b j) (G.star b).a
    refine ⟨L.measurable.aemeasurable, M.measurable.aemeasurable, ?_⟩
    change (scaleLaw _ _).map L = (scaleLaw _ _).map M
    unfold scaleLaw
    rw [Measure.map_map L.measurable (by fun_prop), Measure.map_map M.measurable (by fun_prop)]
    simp only [Function.comp_def, map_smul]
    exact ((P.agree a i b j hi hj).comp (measurable_const_smul c)).map_eq

theorem scale_edge (c : ℝ) (a : T) (i : Fin (B.deg a)) :
    (P.scale c).edgeLaw a i = scaleLaw (P.edgeLaw a i) c := scale_project _ _ _

theorem scale_delta (H : P.FiniteSecond) (F : ∀ a, FiniteEntropy (P.μ a)) (hc : c ≠ 0) :
    (P.scale c).delta = P.delta := by
  have s (a : T) : entropy ((P.scale c).μ a) = entropy (P.μ a) + B.deg a * Real.log |c| :=
    ((F a).scale hc).2
  have e (a : T) (i : Fin (B.deg a)) :
      entropy ((P.scale c).edgeLaw a i) = entropy (P.edgeLaw a i) + 2 * Real.log |c| := by
    rw [P.scale_edge]
    have h : FiniteEntropy (P.edgeLaw a i) := (H a).finite_project (wave_spherical G a) (F a) ((G.star a).coisometry i)
    simpa only [Nat.cast_ofNat] using (h.scale hc).2
  unfold delta
  simp_rw [s, e]
  simpa only [mul_neg, sub_neg_eq_add] using contrast_shift (B := B)
    (fun a => entropy (P.μ a)) (fun a i => entropy (P.edgeLaw a i)) (-Real.log |c|)

def normalized (t : ℝ) := (P.heat (wave G) t).scale (Real.sqrt (1+t))⁻¹

theorem normalized_delta (H : P.FiniteSecond) (ht : 0 < t) :
    (P.normalized t).delta - (wave G).delta = (P.profile H).gap t := by
  rw [normalized, scale_delta, wave_delta, sub_zero, P.gap_eq]
  · exact fun a => (H a).heat (wave_spherical G a) _
  · exact fun a => heat_finite (H a) (wave_spherical G a) ht
  · positivity

theorem normalized_second (H : P.FiniteSecond) (t : ℝ) : (P.normalized t).FiniteSecond :=
  fun a => ((H a).heat (wave_spherical G a) _).scale _

theorem normalized_finite (H : P.FiniteSecond) (ht : 0 < t) (a : T) :
    FiniteEntropy ((P.normalized t).μ a) :=
  ((heat_finite (H a) (wave_spherical G a) ht).scale (by positivity)).1

def PlaneProducts : Prop := ∀ a i, ∃ f g s r,
  PositiveDensity (P.μ a) f s ∧ PositiveDensity (P.edgeLaw a i) g r ∧
    Factors ((G.star a).J i) f g

/-- One positive time works simultaneously for all normalized star and edge densities. -/
theorem plane_factorization (H : P.FiniteSecond)
    (he : (P.normalized 1).delta = (P.normalized 2).delta) :
    ∃ t ∈ Ioc (1:ℝ) 2, (P.normalized t).PlaneProducts := by
  have h : (P.profile H).gap 1 = (P.profile H).gap 2 := by
    rw [← P.normalized_delta H (show (0:ℝ) < 1 by norm_num),
      ← P.normalized_delta H (show (0:ℝ) < 2 by norm_num), he]
  obtain ⟨t, ht, hf⟩ := P.common_factors H h
  have ht' : 0 < t := zero_lt_one.trans ht.1
  have hc : 0 < Real.sqrt (1+t) := by positivity
  refine ⟨t, ht, fun a i => ⟨_, _, _, fun z => Real.sqrt (1+t) •
    scoreAt (P.edgeLaw a i) t (Real.sqrt (1+t) • z),
    (positive_heat (P.μ a) (wave_spherical G a) ht').scale hc, ?_, hf a i⟩⟩
  rw [normalized, scale_edge, heat_edge]
  exact (positive_heat (P.edgeLaw a i) (wave_edge G a i) ht').scale hc

end StarLaws
end GaussianWave

end

/-!
# A plane and its full perpendicular complement are independent

Take two independent stars. Swapping just their perpendicular components
is a linear involution, so its Jacobian has absolute value one. A product
density is invariant under this swap. The new first star therefore has
the original law, and its two components come from independent copies.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

section Involution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem involution_density (ν : Measure E) [ν.IsAddHaarMeasure] (L : E →ₗ[ℝ] E)
    (h : Function.Involutive L) {f : E → ℝ≥0∞} (hf : Measurable f)
    (he : ∀ x, f (L x) = f x) : (ν.withDensity f).map L = ν.withDensity f := by
  have hl := L.continuous_of_finiteDimensional.measurable
  have ee : L.comp L = LinearMap.id := LinearMap.ext h
  have hd := congrArg LinearMap.det ee
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  have hu : |LinearMap.det L| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, sq, hd, one_pow])
  have hv := Measure.map_linearMap_addHaar_eq_smul_addHaar ν
    (f := L) (abs_pos.mp (by rw [hu]; exact zero_lt_one))
  rw [abs_inv, hu, inv_one, ENNReal.ofReal_one, one_smul] at hv
  ext A hA
  have t := setLIntegral_map (μ := ν) hA hf hl
  simp_rw [he, hv] at t
  rw [Measure.map_apply hl hA, withDensity_apply _ (hA.preimage hl), withDensity_apply _ hA]
  exact t.symm

end Involution

variable {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
  {J : Matrix (Fin 2) (Fin d) ℝ} {f : Vec d → ℝ} {s : Vec d → Vec d} {g : EdgeVec → ℝ}

def planePart (J : Matrix (Fin 2) (Fin d) ℝ) := (applyL Jᵀ).comp (applyL J)
def residualPart (J : Matrix (Fin 2) (Fin d) ℝ) := ContinuousLinearMap.id ℝ (Vec d) - planePart J
def spliced (J : Matrix (Fin 2) (Fin d) ℝ) (x y : Vec d) := residualPart J y + planePart J x

theorem splice_label (h : J * Jᵀ = 1) (x y : Vec d) :
    J *ᵥ spliced J x y = J *ᵥ x := by
  change J *ᵥ ((y - Jᵀ *ᵥ (J *ᵥ y)) + Jᵀ *ᵥ (J *ᵥ x)) = _
  rw [mulVec_add, mulVec_sub, mulVec_mulVec _ J Jᵀ, mulVec_mulVec _ J Jᵀ,
    h, one_mulVec, one_mulVec, sub_self, zero_add]

theorem splice_plane (h : J * Jᵀ = 1) (x y : Vec d) :
    planePart J (spliced J x y) = planePart J x := by
  change Jᵀ *ᵥ (J *ᵥ spliced J x y) = _
  rw [splice_label h]
  rfl

theorem splice_residual (h : J * Jᵀ = 1) (x y : Vec d) :
    residualPart J (spliced J x y) = residualPart J y := by
  change spliced J x y - planePart J (spliced J x y) = _
  rw [splice_plane h, spliced, add_sub_cancel_right]

theorem splice_self (J : Matrix (Fin 2) (Fin d) ℝ) (x : Vec d) : spliced J x x = x :=
  sub_add_cancel _ _

def exchange (J : Matrix (Fin 2) (Fin d) ℝ) :
    (Vec d × Vec d) →ₗ[ℝ] (Vec d × Vec d) where
  toFun p := (spliced J p.1 p.2, spliced J p.2 p.1)
  map_add' p q := by
    apply Prod.ext <;> simp only [spliced, Prod.fst_add, Prod.snd_add, map_add] <;> abel
  map_smul' a p := by
    apply Prod.ext <;> simp [spliced, smul_add]

theorem exchange_twice (h : J * Jᵀ = 1) : Function.Involutive (exchange J) := by
  intro p
  change (spliced J (spliced J p.1 p.2) (spliced J p.2 p.1),
    spliced J (spliced J p.2 p.1) (spliced J p.1 p.2)) = p
  change (residualPart J (spliced J p.2 p.1) + planePart J (spliced J p.1 p.2),
    residualPart J (spliced J p.1 p.2) + planePart J (spliced J p.2 p.1)) = p
  rw [splice_residual h, splice_plane h, splice_residual h, splice_plane h]
  exact Prod.ext (splice_self _ _) (splice_self _ _)

omit [IsProbabilityMeasure μ] in
theorem Factors.exchange_law (H : Factors J f g) (h : J * Jᵀ = 1) (D : PositiveDensity μ f s) :
    (μ.prod μ).map (exchange J) = μ.prod μ := by
  have hm := D.continuous.measurable.ennreal_ofReal
  rw [D.law, prod_withDensity hm hm]
  haveI := Measure.prod.instIsAddHaarMeasure (volume : Measure (Vec d)) (volume : Measure (Vec d))
  apply involution_density _ _ (exchange_twice h) ((hm.comp measurable_fst).mul
    (hm.comp measurable_snd))
  obtain ⟨p, hp⟩ := H
  have hf (x y : Vec d) : f (spliced J x y) = g (J *ᵥ x) * p (residualPart J y) := by
    apply hp
    change J *ᵥ (y - Jᵀ *ᵥ (J *ᵥ y)) = _
    rw [mulVec_sub, mulVec_mulVec _ J Jᵀ, h, one_mulVec, sub_self]
  have he (x : Vec d) : f x = g (J *ᵥ x) * p (residualPart J x) := by
    simpa only [splice_self] using hf x x
  intro z
  change ENNReal.ofReal (f (spliced J z.1 z.2)) * ENNReal.ofReal (f (spliced J z.2 z.1)) =
    ENNReal.ofReal (f z.1) * ENNReal.ofReal (f z.2)
  rw [← ENNReal.ofReal_mul (D.positive _).le, ← ENNReal.ofReal_mul (D.positive _).le,
    hf, hf, he z.1, he z.2]
  congr 1
  ring

theorem Factors.independent (H : Factors J f g) (h : J * Jᵀ = 1) (D : PositiveDensity μ f s) :
    IndepFun (planePart J) (residualPart J) μ := by
  have hp := (planePart J).measurable
  have hr := (residualPart J).measurable
  have e : (μ.prod μ).map (fun p => spliced J p.1 p.2) = μ := by
    rw [show (fun p : Vec d × Vec d => spliced J p.1 p.2) = Prod.fst ∘ exchange J from rfl,
      ← Measure.map_map measurable_fst (exchange J).continuous_of_finiteDimensional.measurable,
      H.exchange_law h D, measurePreserving_fst.map_eq]
  rw [indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hr.aemeasurable,
    Measure.map_prod_map μ μ hp hr]
  conv_lhs => arg 2; rw [← e]
  have hm : Measurable (fun p : Vec d × Vec d => spliced J p.1 p.2) :=
    measurable_fst.comp (exchange J).continuous_of_finiteDimensional.measurable
  rw [Measure.map_map (hp.prodMk hr) hm]
  congr 1
  funext p
  exact Prod.ext (splice_plane h _ _) (splice_residual h _ _)

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}

theorem StarLaws.PlaneProducts.independent {P : StarLaws G} (H : P.PlaneProducts)
    (a : T) (i : Fin (B.deg a)) :
    IndepFun (planePart ((G.star a).J i)) (residualPart ((G.star a).J i)) (P.μ a) := by
  obtain ⟨_, _, _, _, D, _, hf⟩ := H a i
  exact hf.independent ((G.star a).coisometry i) D

theorem StarLaws.common_independence (P : StarLaws G) (H : P.FiniteSecond)
    (he : (P.normalized 1).delta = (P.normalized 2).delta) :
    ∃ t ∈ Ioc (1:ℝ) 2, ∀ a i,
      IndepFun (planePart ((G.star a).J i)) (residualPart ((G.star a).J i))
        ((P.normalized t).μ a) := by
  obtain ⟨t, ht, h⟩ := P.plane_factorization H he
  exact ⟨t, ht, h.independent⟩

end GaussianWave

end

/-!
# Heating an arbitrary family supported on the eigenvector subspace

In the original coordinates the heat is independent addition of wave
labels followed by scalar division. There is no moment matching here.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped MatrixOrder NNReal

variable {d : ℕ} {l : ℝ} {T : Type*} [Fintype T] [DecidableEq T] {B : Types T}

theorem LocalGreen.recover_solution (C : LocalGreen d l) (F : Frame d l)
    {μ : Measure (Labels d)} (H : ∀ᵐ x ∂μ, Solution l x) :
    (μ.map (C.whiten F).mulVec).map (C.A F).mulVec = μ := by
  rw [Measure.map_map (continuous_applyMatrix _).measurable (continuous_applyMatrix _).measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [H] with x hx
  exact C.reconstruction F hx

namespace RawFamily

variable (P : RawFamily B) (C : Boundary B l) (F : Frames B l)

def Solves (l : ℝ) : Prop := ∀ a, ∀ᵐ x ∂P.μ a, Solution l x
def FiniteSecond : Prop := ∀ a, ScoreL2 (P.μ a) id

def coordinates (M : P.Solves l) : StarLaws (C.system F) where
  μ a := (P.μ a).map ((C.data a).whiten (F a)).mulVec
  prob _ := Measure.isProbabilityMeasure_map (continuous_applyMatrix _).measurable.aemeasurable
  agree a i b j hi hj := by
    refine ⟨((continuous_label _).prodMk (continuous_label _)).measurable.aemeasurable,
      ((continuous_label _).prodMk (continuous_label _)).measurable.aemeasurable, ?_⟩
    have e := (P.agree a i b j hi hj).map_eq
    have ea := congrArg (fun ν => Measure.map (rawPair i) ν) ((C.data a).recover_solution (F a) (M a))
    have eb := congrArg (fun ν => Measure.map (reversePair j) ν) ((C.data b).recover_solution (F b) (M b))
    dsimp only at ea eb
    rw [Measure.map_map (measurable_rawPair _) (continuous_applyMatrix _).measurable] at ea
    rw [Measure.map_map (measurable_reversePair _) (continuous_applyMatrix _).measurable] at eb
    exact ea.trans (e.trans eb.symm)

theorem coordinates_recover (M : P.Solves l) : realize C F (P.coordinates C F M) = P :=
  ext fun a => (C.data a).recover_solution (F a) (M a)

theorem coordinates_second (M : P.Solves l) (H : P.FiniteSecond) :
    (P.coordinates C F M).FiniteSecond := by
  intro a
  let A := (C.data a).whiten (F a)
  change SecondMoment ((P.μ a).map A.mulVec)
  rw [SecondMoment, integrable_map_measure (quadratic_cont _).aestronglyMeasurable
    (continuous_applyMatrix A).measurable.aemeasurable]
  exact ((H a).matrix A).dot ((H a).matrix A)

theorem coordinates_finite (M : P.Solves l) (H : P.FiniteStars F) :
    ∀ a, FiniteEntropy ((P.coordinates C F M).μ a) :=
  (finite_iff C F _).mp (by rw [coordinates_recover]; exact H)

variable (S : StarLaws (C.system F))

theorem edge_entropy_general {a : T} (i : Fin (B.deg a)) (M : SecondMoment (S.μ a))
    (H : FiniteEntropy (S.μ a)) :
    FiniteEntropy ((realize C F S).edge a i) ∧
    entropy ((realize C F S).edge a i) = entropy (S.edgeLaw a i) + edgeCorrection C F a i := by
  let D := (C.system F).star a
  have h : FiniteEntropy (S.edgeLaw a i) :=
    M.finite_project (StarLaws.wave_spherical (C.system F) a) H (D.coisometry i)
  rw [realize_edge]
  have e := h.matrix (D.edge i).sqrt_unit
  rw [sqrt_det_log (D.edge i).edge_posDef] at e
  exact e

theorem realize_delta (M : S.FiniteSecond) (H : ∀ a, FiniteEntropy (S.μ a)) :
    (realize C F S).delta F = S.corrected (starCorrection C F) (edgeCorrection C F) := by
  unfold delta StarLaws.corrected
  simp_rw [fun a => intrinsic_entropy C F S (H a),
    fun a i => (edge_entropy_general C F S i (M a) (H a)).2]

theorem realize_gap (M : S.FiniteSecond) (H : ∀ a, FiniteEntropy (S.μ a)) :
    (realize C F S).delta F - (wave C F).delta F = S.delta - (StarLaws.wave (C.system F)).delta := by
  rw [realize_delta C F S M H, wave, delta_eq_corrected C F (StarLaws.wave (C.system F))
    (fun a => (StarLaws.wave_spherical _ a).matched)
    (fun a => (StarLaws.wave_spherical _ a).finite_entropy), StarLaws.corrected_diff]

variable (M : P.Solves l) (H : P.FiniteSecond)

theorem start_gap (M : P.Solves l) (H : P.FiniteSecond) (h : P.FiniteStars F) :
    P.delta F - (wave C F).delta F =
      (P.coordinates C F M).delta - (StarLaws.wave (C.system F)).delta := by
  have e := realize_gap C F _ (P.coordinates_second C F M H) (P.coordinates_finite C F M h)
  rw [coordinates_recover] at e
  exact e

def normalized (M : P.Solves l) (t : ℝ) : RawFamily B :=
  realize C F ((P.coordinates C F M).normalized t)

theorem normalized_law (t : ℝ) (a : T) :
    (P.normalized C F M t).μ a =
      scaleLaw (hotLaw (P.μ a) ((wave C F).μ a) t) (Real.sqrt (1+t))⁻¹ := by
  let A := (C.data a).A (F a)
  let S := P.coordinates C F M
  let W := StarLaws.wave (C.system F)
  change (scaleLaw (hotLaw (S.μ a) (W.μ a) t) _).map A.mulVec = _
  rw [scale_project]
  have e : (hotLaw (S.μ a) (W.μ a) t).map A.mulVec =
      hotLaw ((S.μ a).map A.mulVec) ((W.μ a).map A.mulVec) t :=
    hotLaw_map (LinearMap.toContinuousLinearMap A.mulVecLin) t
  rw [e, show (S.μ a).map A.mulVec = P.μ a from
    (C.data a).recover_solution (F a) (M a)]
  rfl

def D₀ (M : P.Solves l) (t : ℝ) := (P.normalized C F M t).delta F - (wave C F).delta F

def profile (M : P.Solves l) (H : P.FiniteSecond) :=
  (P.coordinates C F M).profile (P.coordinates_second C F M H)

theorem D₀_eq {t : ℝ} (ht : 0 < t) : P.D₀ C F M t = (P.profile C F M H).gap t := by
  have m := P.coordinates_second C F M H
  rw [D₀, normalized, realize_gap C F _ (StarLaws.normalized_second _ m t)
    (StarLaws.normalized_finite _ m ht), StarLaws.normalized_delta _ m ht]
  rfl

theorem normalized_finite (H : P.FiniteSecond) {t : ℝ} (ht : 0 < t) :
    (P.normalized C F M t).FiniteStars F :=
  (finite_iff C F _).mpr (StarLaws.normalized_finite _ (P.coordinates_second C F M H) ht)

/-- Equation (5.2) with the intrinsic entropy difference of normalized labels. -/
theorem heating {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 * (P.D₀ C F M b - P.D₀ C F M a) =
      (∫ t in Ioc a b, ((P.profile C F M H).atTime t).fisher) ∧
    (∫ t in Ioc a b, ((P.profile C F M H).atTime t).fisher) =
      (∫ t in Ioc a b, ((P.profile C F M H).atTime t).defect) ∧
    0 ≤ (∫ t in Ioc a b, ((P.profile C F M H).atTime t).defect) := by
  rw [P.D₀_eq C F M H (ha.trans hab), P.D₀_eq C F M H ha]
  exact (P.profile C F M H).heating ha hab

include H in
theorem high : Tendsto (P.D₀ C F M) atTop (𝓝 0) := by
  have h := StarLaws.high _ (P.coordinates_second C F M H)
  exact h.congr' ((eventually_gt_atTop 0).mono fun _ ht => (P.D₀_eq C F M H ht).symm)

include H in
theorem nonpos {t : ℝ} (ht : 0 < t) : P.D₀ C F M t ≤ 0 := by
  rw [P.D₀_eq C F M H ht]
  exact (P.profile C F M H).nonpos (StarLaws.high _ (P.coordinates_second C F M H)) ht

include H in
theorem low (h : P.FiniteStars F) :
    Tendsto (P.D₀ C F M) (𝓝[>] 0) (𝓝 (P.delta F - (wave C F).delta F)) := by
  rw [P.start_gap C F M H h]
  have e := StarLaws.low _ (P.coordinates_second C F M H) (P.coordinates_finite C F M h)
  exact e.congr' (Eventually.mono self_mem_nhdsWithin fun _ ht => (P.D₀_eq C F M H ht).symm)

include M H in
theorem unrestricted_upper (h : P.FiniteStars F) : P.delta F ≤ (wave C F).delta F := by
  rw [← sub_nonpos, P.start_gap C F M H h, sub_nonpos]
  exact StarLaws.unrestricted_upper _ (P.coordinates_second C F M H) (P.coordinates_finite C F M h)

include H in
theorem equality_case (he : P.D₀ C F M 1 = P.D₀ C F M 2) :
    ∃ t ∈ Ioc (1:ℝ) 2, ((P.coordinates C F M).normalized t).PlaneProducts := by
  apply StarLaws.plane_factorization _ (P.coordinates_second C F M H)
  rw [← sub_left_inj (a := (StarLaws.wave (C.system F)).delta)]
  rw [StarLaws.normalized_delta _ (P.coordinates_second C F M H) (show (0:ℝ) < 1 by norm_num),
    StarLaws.normalized_delta _ (P.coordinates_second C F M H) (show (0:ℝ) < 2 by norm_num)]
  exact (P.D₀_eq C F M H zero_lt_one).symm.trans
    (he.trans (P.D₀_eq C F M H (by norm_num)))

end RawFamily
end GaussianWave

end
