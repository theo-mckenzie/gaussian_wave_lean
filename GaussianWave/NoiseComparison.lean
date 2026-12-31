import GaussianWave.RegionEntropy

/-!
# The cancellation of perpendicular noise

A full-dimensional signal is an isometric copy of a lower-dimensional
one. Its Gaussian convolution has likelihood ratio against pure noise
depending only on the orthogonal projection. This avoids picking a
basis for the orthogonal complement.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Topology

variable {d r : ℕ} {t : ℝ} {μ : Measure (Vec r)} {γ : Measure (Vec d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]

namespace IsometricHeat
variable (Q : Matrix (Fin d) (Fin r) ℝ) (q : Qᵀ * Q = 1)

include q in
theorem log_split (z : Vec d) (x : Vec r) (t : ℝ) :
    logKernel t (z - Q *ᵥ x) = logKernel t (Qᵀ *ᵥ z - x) +
      (logKernel t z - logKernel t (Qᵀ *ᵥ z)) := by
  have a : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,q,one_mulVec]
  have b : z ⬝ᵥ (Q *ᵥ x) = (Qᵀ *ᵥ z) ⬝ᵥ x := by
    rw [dotProduct_mulVec,← mulVec_transpose]
  simp only [logKernel,sub_dotProduct,dotProduct_sub,dotProduct_comm (Q *ᵥ x) z,
    dotProduct_comm x (Qᵀ *ᵥ z),a,b]
  ring

include q in
theorem density_split (μ : Measure (Vec r)) [IsProbabilityMeasure μ] (z : Vec d) (ht : 0 < t) :
    Real.log (densityAt (μ.map Q.mulVec) t z) - logKernel t z =
      Real.log (densityAt μ t (Qᵀ *ᵥ z)) - logKernel t (Qᵀ *ᵥ z) := by
  have e : densityAt (μ.map Q.mulVec) t z =
      densityAt μ t (Qᵀ *ᵥ z) * Real.exp (logKernel t z - logKernel t (Qᵀ *ᵥ z)) := by
    unfold densityAt mix
    rw [integral_map (continuous_applyMatrix Q).measurable.aemeasurable
      (show Continuous (fun y : Vec d => kernel t (z - y)) from (kernel_cont _).comp (continuous_const.sub continuous_id)).aestronglyMeasurable,
      ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    rw [kernel,kernel,log_split Q q,Real.exp_add]
  rw [e,Real.log_mul (density_pos μ ht _).ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

include q in
theorem project (μ : Measure (Vec r)) [IsProbabilityMeasure μ] (γ : Measure (Vec d))
    [IsProbabilityMeasure γ] (t : ℝ) :
    (hotLaw (μ.map Q.mulVec) γ t).map Qᵀ.mulVec = hotLaw μ (γ.map Qᵀ.mulVec) t := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (continuous_applyMatrix Q).measurable.aemeasurable
  rw [hot_map_matrix,Measure.map_map (continuous_applyMatrix _).measurable
    (continuous_applyMatrix _).measurable]
  simp [Function.comp_def,mulVec_mulVec,q,show (fun x : Vec r => x) = id from rfl]

include q in
theorem same_moment (μ : Measure (Vec r)) : moment (μ.map Q.mulVec) = moment μ := by
  unfold moment
  rw [integral_map (continuous_applyMatrix Q).measurable.aemeasurable
    (show Measurable (fun x : Vec d => x ⬝ᵥ x) by unfold dotProduct; fun_prop).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,q,one_mulVec]

def likelihood (μ : Measure (Vec r)) (t : ℝ) (y : Vec r) :=
  Real.log (densityAt μ t y) - logKernel t y

theorem average (M : SecondMoment μ) {ρ : Measure (Vec r)} [IsProbabilityMeasure ρ]
    (N : Spherical ρ 1) (ht : 0 < t) :
    (∫ z, likelihood μ t z ∂(hotLaw μ ρ t)) =
    normalH r t - hotEntropy μ ρ t + moment μ / (2*t) := by
  have D := positive_heat μ N ht
  have hi : Integrable (fun z => Real.log (densityAt μ t z)) (hotLaw μ ρ t) :=
    (heat_finite M N ht).2.congr (D.ac D.log_eq)
  have w := M.heat N t
  unfold likelihood hotEntropy entropy
  rw [integral_sub hi (w.gaussian_integrable _),integral_congr_ae (D.ac D.log_eq)]
  unfold logKernel normalH
  rw [integral_sub (integrable_const _) (Integrable.div_const w _),integral_const,
    show (hotLaw μ ρ t).real Set.univ = 1 by simp,one_smul,integral_div,
    ← moment,M.heat_moment N ht]
  field_simp
  ring

include q in
theorem cancel (M : SecondMoment μ) (N : Spherical γ 1) (ht : 0 < t) :
    hotEntropy (μ.map Q.mulVec) γ t - normalH d t =
    hotEntropy μ (γ.map Qᵀ.mulVec) t - normalH r t := by
  have m := (continuous_applyMatrix Q).measurable
  have n := (continuous_applyMatrix Qᵀ).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := γ) n.aemeasurable
  have a := average (M.matrix Q) N ht
  have b := average M (N.project (J := Qᵀ) (by rwa [transpose_transpose])) ht
  have c : Measurable (likelihood μ t) := by
    apply Measurable.sub
    · exact (positive_heat μ (N.project (J := Qᵀ) (by rwa [transpose_transpose])) ht).continuous.measurable.log
    · unfold logKernel dotProduct
      fun_prop
  rw [same_moment Q q] at a
  rw [← project Q q,integral_map n.aemeasurable c.aestronglyMeasurable] at b
  have e (z : Vec d) : likelihood (μ.map Q.mulVec) t z = likelihood μ t (Qᵀ *ᵥ z) :=
    density_split Q q μ z ht
  simp_rw [e] at a
  linarith

theorem cold (M : SecondMoment μ) {ρ : Measure (Vec r)} [IsProbabilityMeasure ρ]
    (N : Spherical ρ 1) (H : FiniteEntropy μ) :
    Tendsto (hotEntropy μ ρ) (𝓝[>] 0) (𝓝 (entropy μ)) := by
  have a : ContinuousAt (fun t => r * reference t) 0 := by
    unfold reference
    fun_prop (disch := positivity)
  have b := (M.low N H).add (a.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have g : entropy ρ = r * reference 0 := by
    rw [N.entropy_eq zero_lt_one,NNReal.coe_one,← normalH_ref _ le_rfl,add_zero]
  simpa only [relativeH,sub_add_cancel,g] using b

include q in
theorem limit (M : SecondMoment μ) (N : Spherical γ 1) (H : FiniteEntropy μ) :
    Tendsto (fun t => hotEntropy (μ.map Q.mulVec) γ t - normalH d t + normalH r t)
      (𝓝[>] 0) (𝓝 (entropy μ)) := by
  haveI := Measure.isProbabilityMeasure_map (μ := γ)
    (continuous_applyMatrix Qᵀ).measurable.aemeasurable
  apply (cold M (N.project (J := Qᵀ) (by rwa [transpose_transpose])) H).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [cancel Q q M N ht,sub_add_cancel]

end IsometricHeat
end GaussianWave

end

/-!
# Full-dimensional entropy of labels with added resolvent noise

Use the actual whitened labels in all ambient coordinates. A single
finite covariance matrix produces the required noise by its square root.
The input signal may have singular covariance.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Region Filter Topology
open scoped MatrixOrder

def standard (n : ℕ) := noise.map (initialNoise n)

instance standard_prob (n : ℕ) : IsProbabilityMeasure (standard n) :=
  Measure.isProbabilityMeasure_map (initialNoise_measurable n).aemeasurable

theorem standard_spherical (n : ℕ) : Spherical (standard n) 1 := initialNoise_spherical n

namespace Ambient
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    {r : ℕ} {K : Matrix ι ι ℝ} (R : Reduced K r)

def expand (M : Matrix ι ι ℝ) :=
  (CFC.sqrt M).submatrix id (Fintype.equivFin ι).symm

def whiten (M : Matrix ι ι ℝ) :=
  ((CFC.sqrt M)⁻¹).submatrix (Fintype.equivFin ι).symm id

theorem expand_cov (p : M.PosDef) : expand M * (expand M)ᵀ = M := by
  have a : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using p.posDef_sqrt.isHermitian.eq
  rw [expand,transpose_submatrix,a,submatrix_mul_equiv,
    CFC.sqrt_mul_sqrt_self _ p.posSemidef.nonneg,submatrix_id_id]

theorem whiten_expand (p : M.PosDef) : whiten M * expand M = 1 := by
  let e := (Fintype.equivFin ι).symm
  have u : IsUnit (CFC.sqrt M).det := (isUnit_iff_isUnit_det _).mp p.posDef_sqrt.isUnit
  rw [whiten,expand,← submatrix_mul _ _ _ _ _ Function.bijective_id,nonsing_inv_mul _ u]
  exact submatrix_one_equiv e

def frame := (R.orthogonal M).submatrix (Fintype.equivFin ι).symm id

theorem isometry (p : M.PosDef) : (frame M R)ᵀ * frame M R = 1 := by
  rw [frame,transpose_submatrix,submatrix_mul_equiv,R.orthonormal M p,submatrix_id_id]

def gain (μ : Measure (ι → ℝ)) (s : ℝ) :=
  hotEntropy (μ.map (whiten M).mulVec) (standard (Fintype.card ι)) s -
    normalH (Fintype.card ι) s

variable {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

def ordered (μ : Measure (ι → ℝ)) := μ.map (fun x => x ∘ (Fintype.equivFin ι).symm)

def raw := (expand M).submatrix (Fintype.equivFin ι).symm id

theorem raw_cov (p : M.PosDef) :
    raw M * (raw M)ᵀ = M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm := by
  rw [raw,transpose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,expand_cov M p]

theorem raw_unit (p : M.PosDef) : IsUnit (raw M).det := by
  apply (isUnit_iff_isUnit_det _).mp
  apply isUnit_of_left_inverse (B := (whiten M).submatrix id (Fintype.equivFin ι).symm)
  rw [raw,submatrix_mul_equiv,whiten_expand M p,submatrix_id_id]

theorem expand_whiten (p : M.PosDef) : expand M * whiten M = 1 := by
  have u : IsUnit (CFC.sqrt M).det := (isUnit_iff_isUnit_det _).mp p.posDef_sqrt.isUnit
  rw [expand,whiten,submatrix_mul_equiv,mul_nonsing_inv _ u,submatrix_id_id]

omit [IsProbabilityMeasure μ] in
theorem raw_signal (p : M.PosDef) : (μ.map (whiten M).mulVec).map (raw M).mulVec = ordered μ := by
  rw [Measure.map_map (continuous_applyMatrix _).measurable (continuous_applyMatrix _).measurable]
  apply Measure.map_congr
  filter_upwards with x
  funext j
  have a : expand M *ᵥ whiten M *ᵥ x = x := by
    rw [mulVec_mulVec,expand_whiten M p,one_mulVec]
  exact congrFun a ((Fintype.equivFin ι).symm j)

theorem raw_difference (p : M.PosDef) (m : ScoreL2 μ id) {s : ℝ} (hs : 0 < s) :
    gain M μ s =
      entropy (hotLaw (ordered μ) ((standard _).map (raw M).mulVec) s) -
      entropy ((normal _ s).map (raw M).mulVec) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ)
    (continuous_applyMatrix (whiten M)).measurable.aemeasurable
  haveI := normal_prob (Fintype.card ι) hs
  have a : SecondMoment (μ.map (whiten M).mulVec) := by
    rw [SecondMoment,integrable_map_measure (quadratic_cont _).aestronglyMeasurable
      (continuous_applyMatrix _).measurable.aemeasurable]
    exact (m.matrix (whiten M)).dot (m.matrix (whiten M))
  have b := ((heat_finite a (standard_spherical _) hs).matrix (raw_unit M p)).2
  rw [hot_map_matrix,raw_signal M p] at b
  rw [b,((normal_entropy _ hs).1.matrix (raw_unit M p)).2,(normal_entropy _ hs).2,
    add_sub_add_right_eq_sub]
  rfl

omit [IsProbabilityMeasure μ] in
theorem copy (p : M.PosDef) (a : R.Supported μ) :
    ((μ.map R.P.mulVec).map (R.chartRoot M).mulVec).map (frame M R).mulVec =
      μ.map (whiten M).mulVec := by
  rw [Measure.map_map (continuous_applyMatrix _).measurable (continuous_applyMatrix _).measurable,
    Measure.map_map ((continuous_applyMatrix _).comp (continuous_applyMatrix _)).measurable
      (continuous_applyMatrix _).measurable]
  apply Measure.map_congr
  filter_upwards [a] with x hx
  funext j
  exact congrFun (R.decode M p hx) ((Fintype.equivFin ι).symm j)

theorem small_noise (p : M.PosDef) (a : R.Supported μ) (m : ScoreL2 μ id)
    (f : FiniteEntropy (μ.map R.P.mulVec)) :
    Tendsto (fun s => gain M μ s + normalH r s) (𝓝[>] 0)
      (𝓝 (entropy ((μ.map R.P.mulVec).map (R.chartRoot M).mulVec))) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ)
    (continuous_applyMatrix R.P).measurable.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ.map R.P.mulVec)
    (continuous_applyMatrix (R.chartRoot M)).measurable.aemeasurable
  have b := IsometricHeat.limit _ (isometry M R p)
    ((R.projected_second m).matrix (R.chartRoot M)) (standard_spherical _)
    (R.volume_change M p f).1
  rw [copy M R p a] at b
  exact b

end Ambient
end GaussianWave

end

/-!
# From a full-dimensional noise estimate to the process comparisons

Here s is the variance of the added noise, t the variance used when
warming by an independent boundary wave, and η the resolvent height.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Region Filter Topology
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l : ℝ}

namespace TypedTree.IsRegular
variable (h : D.IsRegular l) (μ : Measure (V → ℝ))

def noiseGain (η s : ℝ) : Statistic V := by
  classical
  intro S
  letI := S.property.fintype
  exact Ambient.gain (h.2.data.noise S.val η) (law μ S.val) s

end TypedTree.IsRegular

namespace Process
variable (X Y : Process D) (E : Expanding B) (h : D.IsRegular l)
  (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)

include N G in
theorem noise_tendsto (M : X.SolutionL2 l) (H : X.LocalFinite Y)
    {η : ℝ} (u : 0 < η) (k : ℕ) :
    Tendsto (fun s => D.L E k (h.noiseGain X.μ η s)) (𝓝[>] 0) (𝓝 (h.deltaEta E X.μ k η)) := by
  classical
  let F := fun s => h.noiseGain X.μ η s + normalH 1 s • h.ranks E
  have a (S : Set V) (f : S.Finite) :
      Tendsto (fun s => F s ⟨S,f⟩) (𝓝[>] 0) (𝓝 (h.etaEntropy E X.μ η ⟨S,f⟩)) := by
    letI := f.fintype
    let R := h.chart E S f
    have v : FiniteCost (law X.μ S) (law Y.μ S) := X.finite_restriction Y H f
    have e := Ambient.small_noise _ R (h.noise_positive u S)
      (v.ac.ae_le (R.supported (Y.region_moments E h N S)))
      (region_second M.square S) (X.finite_regions Y E h N G M H S f)
    have g (s : ℝ) : normalH (h.dim E S f) s = normalH 1 s * (h.dim E S f : ℝ) := by
      simp only [normalH,Nat.cast_one]
      ring
    simp_rw [g] at e
    exact e
  have b := D.L_tendsto E (f := F) (g := h.etaEntropy E X.μ η) k
    (fun x => a _ (D.ball_finite x _)) (fun x y _ => a _ (D.lens_finite x y _))
  simpa only [F,map_add,map_smul,Y.rank_balance E h N G,smul_zero,add_zero] using b

def NoiseBound : Prop :=
  ∀ k, ∀ η : ℝ, 0 < η → ∀ s : ℝ, 0 < s → 0 ≤ D.L E k (h.noiseGain X.μ η s)

include N G in
theorem typical_entropy_of_noise (M : X.SolutionL2 l) (H : X.LocalFinite Y)
    (A : X.NoiseBound E h) (k : ℕ) {η : ℝ} (u : 0 < η) :
    0 ≤ h.deltaEta E X.μ k η :=
  ge_of_tendsto (X.noise_tendsto Y E h N G M H u k)
    (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono (fun _ s => A k η u _ s))

include N G in
theorem lower_of_noise (M : X.SolutionL2 l) {t : ℝ} (ht : 0 < t)
    (A : (X.warm Y t).NoiseBound E h) : X.LowerAfterWarming Y E h := by
  have a := X.warm_finite_solution Y E h N G M ht
  refine ⟨t,ht,fun k => ⟨k,le_rfl,fun ε b => ⟨_,half_pos b,half_lt_self b,?_⟩⟩⟩
  exact (neg_nonpos.mpr b.le).trans ((X.warm Y t).typical_entropy_of_noise Y E h N G
    (X.heat_solution Y M (N.solution E h) t) a A k (half_pos b))

end Process

theorem comparison_of_counting (D : TypedTree B V) (E : Expanding B) (h : D.IsRegular l) :
    ∃ Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧ (Y.unitWave E).rootSecond E = 1 ∧
      ∀ X : Process D, (∃ t : ℝ, 0 < t ∧ (X.warm Y t).NoiseBound E h) →
        (X.Eigen (D.covariance l) → X.μ = Y.μ) ∧
        (l ∉ E.excluded → X.CenteredSolution l →
          X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ) := by
  obtain ⟨Y,G,N,_⟩ := section_five_of_regular E h
  refine ⟨Y,G,N,Y.unit_second E h N,?_⟩
  rintro X ⟨t,ht,A⟩
  exact ⟨fun m => X.matched_at_heights Y E h N G m
      (X.lower_of_noise Y E h N G (m.solution E h) ht A),
    fun ne m => X.centered_at_heights Y E h N G m ne
      (X.lower_of_noise Y E h N G m.toL2 ht A)⟩

end GaussianWave

end
