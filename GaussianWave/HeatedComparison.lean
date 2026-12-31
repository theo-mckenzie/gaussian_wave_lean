import GaussianWave.LevelBounds

/-!
# Finite covariance support, including singular matrices

A chart simultaneously whitens every law with the specified moments.
Its dimension is forced by the matrix rank.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ} {r : ℕ}

structure Reduced (K : Matrix ι ι ℝ) (r : ℕ) where
  A : Matrix ι (Fin r) ℝ
  P : Matrix (Fin r) ι ℝ
  gram : A * Aᵀ = K
  left : P * A = 1

namespace Reduced

theorem diagonal_exists [DecidableEq ι] (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∃ r, Nonempty (Reduced (diagonal v) r) := by
  classical
  let S := {i // 0 < v i}
  let r := Fintype.card S
  let e : Fin r ≃ S := (Fintype.equivFin S).symm
  let f := fun j => (e j).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let A := Matrix.of fun i j => if i = f j then Real.sqrt (v i) else 0
  let P := Matrix.of fun j i => if i = f j then (Real.sqrt (v i))⁻¹ else 0
  refine ⟨r,⟨A,P,?_,?_⟩⟩
  · ext i j
    rw [Matrix.mul_apply]
    by_cases h : 0 < v i
    · let k := e.symm ⟨i,h⟩
      have z : f k = i := by simp [f,k]
      rw [Finset.sum_eq_single k]
      · by_cases hij : i = j
        · subst j
          simp [A,z,← sq,Real.sq_sqrt (hv i)]
        · simp [A,z,Ne.symm hij,Matrix.diagonal_apply_ne _ hij]
      · intro b _ hb
        have a : i ≠ f b := fun h' => hb (inj (h'.symm.trans z.symm))
        simp [A,a]
      · simp
    · have z : v i = 0 := le_antisymm (not_lt.mp h) (hv i)
      simp [A,z,Matrix.diagonal_apply]
  · ext i j
    have s : 0 < v (f i) := (e i).property
    have h := (Real.sqrt_pos.mpr s).ne'
    simp [Matrix.mul_apply,P,A,ite_mul,Finset.sum_ite_eq',inj.eq_iff,one_apply]
    by_cases w : i = j
    · subst j; simp [h]
    · simp [w,Ne.symm w]

theorem exists_chart (h : K.PosSemidef) : ∃ r, Nonempty (Reduced K r) := by
  classical
  let U : Matrix ι ι ℝ := h.isHermitian.eigenvectorUnitary
  have q : Uᵀ * U = 1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using h.isHermitian.eigenvectorUnitary.property.1
  obtain ⟨r,⟨D⟩⟩ := diagonal_exists _ h.eigenvalues_nonneg
  refine ⟨r,⟨U * D.A,D.P * Uᵀ,?_,?_⟩⟩
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U,D.gram]
    simpa [U,Matrix.star_eq_conjTranspose] using h.isHermitian.spectral_theorem.symm
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,q,Matrix.one_mul,D.left]

variable (R : Reduced K r) {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

include R in
theorem rank : K.rank = r := by
  rw [← R.gram,Matrix.rank_self_mul_transpose]
  have p := rank_mul_le_right R.P R.A
  rw [R.left,rank_one,Fintype.card_fin] at p
  exact le_antisymm (by simpa using R.A.rank_le_card_width) p

theorem whiten : R.P * K * R.Pᵀ = 1 := by
  simp only [← R.gram]
  rw [← Matrix.mul_assoc,R.left,Matrix.one_mul,← transpose_mul,R.left,transpose_one]

theorem matched (H : CenteredCov μ K) : Matched (μ.map R.P.mulVec) 1 := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (continuous_applyMatrix R.P).measurable.aemeasurable
  have h := H.map R.P
  rw [R.whiten] at h
  exact h.matched

omit [IsProbabilityMeasure μ] in
theorem recover (H : CenteredCov μ K) :
    (μ.map R.P.mulVec).map R.A.mulVec = μ := by
  classical
  have e : (R.A * R.P - 1) * K = 0 := by
    simp only [Matrix.sub_mul,Matrix.one_mul,← R.gram]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc R.A R.P,
      R.left,Matrix.mul_one,sub_self]
  have z (i) := H.annihilate (v := (R.A * R.P - 1 : Matrix ι ι ℝ) i)
    (show _ = 0 from congrArg (fun M : Matrix ι ι ℝ => M i) e)
  rw [map_matrix_product]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_all_iff.mpr z] with x hx
  have t : (R.A * R.P - 1) *ᵥ x = 0 := funext hx
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at t
  exact t

theorem spherical [IsGaussian ν] (H : CenteredCov ν K) : Spherical (ν.map R.P.mulVec) 1 := by
  let L : (ι → ℝ) →ₗ[ℝ] Vec r := Matrix.mulVecLin R.P
  haveI : IsGaussian (ν.map R.P.mulVec) := isGaussian_map (μ := ν) L.toContinuousLinearMap
  have h := H.map R.P
  rw [R.whiten] at h
  intro v
  rw [h.gaussian_projection,one_mulVec]
  congr 1
  apply NNReal.eq
  simp [spread_val]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

end Reduced
end GaussianWave

end

/-!
# Finiteness of the regional relative entropy under one wave heating

The reference and competitor have the same covariance K. On its actual
support, heating is nondegenerate even if no density existed initially.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ} {r : ℕ}
  {μ ν ρ : Measure (ι → ℝ)} {t : ℝ}

theorem CenteredCov.positive (H : CenteredCov μ K) : K.PosSemidef := by
  constructor
  · ext i j
    change K j i = K i j
    rw [← H.pair,← H.pair]
    simp_rw [mul_comm]
  · intro v
    rw [star_trivial,← H.linear_pair]
    exact integral_nonneg fun _ => mul_self_nonneg _

namespace Reduced
variable (R : Reduced K r) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]

theorem mix_map (t : ℝ) : ((μ.prod ν).map (mixFields t)).map R.P.mulVec =
    scaleLaw (hotLaw (μ.map R.P.mulVec) (ν.map R.P.mulVec) t) (Real.sqrt (1+t))⁻¹ := by
  have m := (continuous_applyMatrix R.P).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) m.aemeasurable
  rw [← heat_mix,Measure.map_prod_map _ _ m m,
    Measure.map_map m (measurable_mixFields _),
    Measure.map_map (measurable_mixFields _) (m.prodMap m)]
  congr 1
  funext z
  simp only [Function.comp_apply,mixFields,Prod.map_fst,Prod.map_snd,mulVec_smul,mulVec_add]

theorem mix_finite [IsGaussian ν] (M : CenteredCov μ K) (N : CenteredCov ν K) (ht : 0 < t) :
    FiniteEntropy (((μ.prod ν).map (mixFields t)).map R.P.mulVec) := by
  have m := (continuous_applyMatrix R.P).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) m.aemeasurable
  rw [R.mix_map]
  exact ((heat_finite (R.matched M).quadratic (R.spherical N) ht).scale (by positivity)).1

theorem cost_iff [IsGaussian ν] (M : CenteredCov μ K) (N : CenteredCov ν K) :
    FiniteCost μ ν ↔ FiniteEntropy (μ.map R.P.mulVec) := by
  have m := (continuous_applyMatrix R.P).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) m.aemeasurable
  rw [← (R.matched M).cost_iff (R.spherical N) zero_lt_one]
  refine ⟨fun h => (h.map m).1,fun h => ?_⟩
  have q := (h.map (continuous_applyMatrix R.A).measurable).1
  rwa [R.recover M,R.recover N] at q

theorem cost_formula [IsGaussian ν] (M : CenteredCov μ K) (N : CenteredCov ν K)
    (H : FiniteCost μ ν) : cost μ ν =
    entropy (ν.map R.P.mulVec) - entropy (μ.map R.P.mulVec) := by
  have m := (continuous_applyMatrix R.P).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) m.aemeasurable
  rw [← H.recover m (continuous_applyMatrix _).measurable (R.recover M) (R.recover N)]
  exact (initial_cost (R.matched M) (R.spherical N) ((R.cost_iff M N).mp H)).2

theorem heated_cost [IsGaussian ν] (M : CenteredCov μ K) (N : CenteredCov ν K)
    (Q : CenteredCov ρ K) (ht : 0 < t) (e : ρ = (μ.prod ν).map (mixFields t)) : FiniteCost ρ ν := by
  obtain ⟨_,⟨L⟩⟩ := exists_chart M.positive
  rw [L.cost_iff Q N,e]
  exact L.mix_finite M N ht

end Reduced
end GaussianWave

end

/-!
# A sufficient bound at one smoothing time for the matched theorem

The cost and the reference are actual process quantities. Finiteness of
the cost is a conclusion. The only bound still needed from typicality is
a cofinal sign condition at one strictly positive smoothing time.
-/

noncomputable section
namespace GaussianWave.Process
open Region MeasureTheory
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l c : ℝ} {C : Boundary B l} (X Y : Process D) (E : Expanding B)

variable (h : D.IsRegular l) (M : X.Eigen (D.covariance l))
    (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian) {t : ℝ}

include E h M in
theorem region_moments (S : Set V) [Fintype S] :
    CenteredCov (law X.μ S) (Matrix.of fun i j : S => D.covariance l i j) := by
  have hm := (measurable_restrictLabels (fun i : S => i.val)).aemeasurable (μ := X.μ)
  unfold law
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hm).mpr
      (X.square E (h.star_kernel E) M _)
  · rw [integral_map hm (measurable_pi_apply i).aestronglyMeasurable]
    exact M.centered _
  · rw [integral_map hm ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
    exact M.kernel _ _

include E h M N G in
theorem warm_finite_region (ht : 0 < t) {S : Set V} (f : S.Finite) :
    Region.Finite (X.warm Y t).μ Y.μ S := by
  letI := f.fintype
  haveI : ProbabilityTheory.IsGaussian (law Y.μ S) := Y.gaussian_restriction G _
  exact Reduced.heated_cost (X.region_moments E h M S) (Y.region_moments E h N S)
    ((X.warm Y t).region_moments E h (warm_eigen E h M N ht.le) S) ht (X.restrict_mix Y _ _)

include E h M N G in
theorem warm_finite (ht : 0 < t) : (X.warm Y t).LocalFinite Y :=
  fun x k => X.warm_finite_region Y E h M N G ht (D.ball_finite x (k+1))

include h M N G in
theorem identify_smoothed (ht : 0 < t)
    (A : ∀ n, ∃ k ≥ n, ((X.warm Y t).levels Y E).value k ≤ 0) : X.μ = Y.μ :=
  X.identify_after_heating Y E h M N G ht.le (X.warm_finite Y E h M N G ht) A

include h M N G in
theorem strict_at_large_radii (ht : 0 < t) (d : X.μ ≠ Y.μ) :
    ∃ k, ∃ ε : ℝ, 0 < ε ∧ ∀ j ≥ k, ε ≤ ((X.warm Y t).levels Y E).value j := by
  have m := (X.warm Y t).levels_increasing Y E (Y.regular_ref E h N G)
    (X.warm_finite Y E h M N G ht)
  have q := mt (X.identify_smoothed Y E h M N G ht) d
  push_neg at q
  obtain ⟨k,r⟩ := q
  exact ⟨k,_,r k le_rfl,fun _ a => m a⟩

end GaussianWave.Process

end
