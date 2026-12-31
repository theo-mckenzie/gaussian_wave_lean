import GaussianWave.LabelProfiles

/-!
# A uniform event bound from the entropy variational principle
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical

namespace FiniteCost
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set Ω} {t : ℝ}

theorem event_one (h : FiniteCost μ ν) (p : MeasurableSet A) (a : 0 < t) :
    μ.real A - ν.real A ≤ t + cost μ ν * (1+t) / t := by
  let φ := A.indicator (fun _ => log (1+t))
  have q : Test φ := by
    refine ⟨measurable_const.indicator p,|log (1+t)|,fun x => ?_⟩
    by_cases e : x ∈ A
    · rw [show φ x = _ from indicator_of_mem e _]
    · rw [show φ x = _ from indicator_of_notMem e _,abs_zero]; exact abs_nonneg _
  have b := h.bound q
  have v : (fun x => exp (φ x)) = fun x => A.indicator (fun _ => t) x + 1 := by
    funext x
    by_cases e : x ∈ A
    · simp [φ,e,exp_log (by positivity : 0 < t+1),add_comm]
    · simp [φ,e]
  unfold gain φ at b
  change (∫ x, A.indicator (fun _ => log (1+t)) x ∂μ) -
    (∫ x, exp (φ x) ∂ν) + 1 ≤ cost μ ν at b
  rw [integral_indicator_const _ p,v,integral_add ((integrable_const _).indicator p)
    (integrable_const _),integral_indicator_const _ p,integral_const,
    show ν.real univ = 1 by simp,one_smul,smul_eq_mul,smul_eq_mul] at b
  have s : t / (1+t) ≤ log (1+t) := by
    have z := log_le_sub_one_of_pos (by positivity : 0 < (1+t)⁻¹)
    rw [log_inv] at z
    have u : t / (1+t) = 1 - (1+t)⁻¹ := by field_simp; ring
    linarith
  have u := mul_le_mul_of_nonneg_left s (measureReal_nonneg (μ := μ) (s := A))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 1+t)] at u
  rw [← sub_le_iff_le_add',le_div_iff₀ a]
  have w : ν.real A ≤ 1 := measureReal_le_one
  nlinarith [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 1+t),
    mul_le_mul_of_nonneg_right w (sq_nonneg t)]

theorem event (h : FiniteCost μ ν) (p : MeasurableSet A) (a : 0 < t) :
    |μ.real A - ν.real A| ≤ t + cost μ ν * (1+t) / t := by
  have r := h.event_one p.compl a
  rw [measureReal_compl p,measureReal_compl p,show μ.real univ = 1 by simp,show ν.real univ = 1 by simp] at r
  exact abs_le.mpr ⟨by linarith,h.event_one p a⟩

end FiniteCost
end GaussianWave

end

/-!
# Relative entropy of a centered Gaussian against the standard law
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical MatrixOrder

theorem gaussian_matrix {ι κ : Type} [Fintype ι] [Fintype κ]
    {μ : Measure (ι → ℝ)} [IsGaussian μ] (M : Matrix κ ι ℝ) :
    IsGaussian (μ.map M.mulVec) :=
  isGaussian_map (μ := μ) (Matrix.mulVecLin M).toContinuousLinearMap

namespace CenteredCov
variable {d : ℕ} {μ : Measure (Vec d)} {K : Cov d}

theorem moment_eq (u : CenteredCov μ K) : moment μ = K.trace := by
  rw [moment]
  change (∫ x, ∑ i, x i * x i ∂μ) = _
  rw [integral_finset_sum _ (f := fun i (x : Vec d) => x i * x i) (fun i _ => (u.square i).integrable_mul (u.square i))]
  exact Finset.sum_congr rfl (fun i _ => u.pair i i)

variable [IsGaussian μ]

theorem standard_eq (u : CenteredCov μ 1) : μ = normal d 1 := by
  have g : Spherical μ 1 := by
    intro v
    rw [u.gaussian_projection,one_mulVec]
    congr 1
    apply NNReal.eq
    simp [spread_val]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  exact g.eq_normal zero_lt_one (by simp)

theorem gaussian_entropy (u : CenteredCov μ K) (p : K.PosDef) :
    FiniteEntropy μ ∧ entropy μ = normalH d 1 + log K.det / 2 := by
  let A := CFC.sqrt K
  have b : IsUnit A.det := (isUnit_iff_isUnit_det _).mp p.posDef_sqrt.isUnit
  haveI := gaussian_matrix (μ := μ) A⁻¹
  have e : μ.map A⁻¹.mulVec = normal d 1 := (u.whiten p).covariance.standard_eq
  have g : (normal d 1).map A.mulVec = μ := by
    rw [← e,map_matrix_product,mul_nonsing_inv _ b]
    rw [show (1 : Cov d).mulVec = id by ext x; simp,Measure.map_id]
  haveI := normal_prob d zero_lt_one
  have q := ((normal_entropy d zero_lt_one).1.matrix b)
  rw [g,(normal_entropy d zero_lt_one).2,sqrt_det_log p] at q
  exact q

theorem gaussian_cost (u : CenteredCov μ K) (p : K.PosDef) :
    FiniteCost μ (normal d 1) ∧
    cost μ (normal d 1) = (K.trace - d - log K.det) / 2 := by
  haveI := normal_prob d zero_lt_one
  have N : Spherical (normal d 1) 1 := by simpa using normal_spherical d zero_lt_one
  have z := (u.second.cost_iff N zero_lt_one).mpr (u.gaussian_entropy p).1
  refine ⟨z,?_⟩
  rw [u.second.cost_eq N zero_lt_one z,u.moment_eq,(u.gaussian_entropy p).2,NNReal.coe_one]
  ring

end CenteredCov
end GaussianWave

end

/-!
# Uniform convergence over events at a nonsingular Gaussian law
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical
open scoped MatrixOrder
namespace CenteredCov

variable {d : ℕ} {K : Cov d} {μ : Measure (Vec d)} [IsGaussian μ]

theorem white_congr (p : K.PosDef) :
    (CFC.sqrt K)⁻¹ * K * ((CFC.sqrt K)⁻¹)ᵀ = 1 := by
  have u := (isUnit_iff_isUnit_det _).mp p.posDef_sqrt.isUnit
  have e : ((CFC.sqrt K)⁻¹)ᵀ = (CFC.sqrt K)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using p.posDef_sqrt.inv.isHermitian.eq
  rw [e]
  conv_lhs => arg 1; arg 2; rw [← CFC.sqrt_mul_sqrt_self _ p.posSemidef.nonneg]
  rw [← Matrix.mul_assoc,nonsing_inv_mul _ u,Matrix.one_mul,mul_nonsing_inv _ u]

theorem events (u : CenteredCov μ K) (p : K.PosDef) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ M in 𝓝 K, ∀ (ν : Measure (Vec d)), IsGaussian ν → CenteredCov ν M →
      ∀ A : Set (Vec d), MeasurableSet A → |ν.real A - μ.real A| ≤ ε := by
  let T := (CFC.sqrt K)⁻¹
  let R (M : Cov d) := T * M * Tᵀ
  have c : Continuous R := by unfold R; fun_prop
  have t : R K = 1 := white_congr p
  have w := c.matrix_det.tendsto K
  rw [t,det_one] at w
  have v := c.matrix_trace.tendsto K
  rw [t,trace_one,Fintype.card_fin] at v
  let a := ε/2
  have b : 0 < a := half_pos h
  have q := ((((v.sub_const (d:ℝ)).sub (w.log one_ne_zero)).div_const 2).mul_const
    (1+a)).div_const a
  rw [log_one,sub_self,sub_zero,zero_div,zero_mul,zero_div] at q
  filter_upwards [q.eventually (ge_mem_nhds b),w.eventually (lt_mem_nhds zero_lt_one)]
    with M r z
  intro ν g y A m
  haveI := g
  haveI := gaussian_matrix (μ := ν) T
  haveI := gaussian_matrix (μ := μ) T
  haveI := normal_prob d zero_lt_one
  have x : CenteredCov (ν.map T.mulVec) (R M) := y.map T
  have s : (R M).PosDef := x.psd.posDef_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr z.ne'))
  have f : μ.map T.mulVec = normal d 1 := (u.whiten p).covariance.standard_eq
  obtain ⟨j,l⟩ := x.gaussian_cost s
  let B := (CFC.sqrt K).mulVec ⁻¹' A
  have m' : MeasurableSet B := (continuous_applyMatrix _).measurable m
  have e : T.mulVec ⁻¹' B = A := by
    ext z
    change CFC.sqrt K *ᵥ (CFC.sqrt K)⁻¹ *ᵥ z ∈ A ↔ z ∈ A
    rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp p.posDef_sqrt.isUnit),
      one_mulVec]
  have d := j.event m' b
  rw [l,← f,map_measureReal_apply (continuous_applyMatrix _).measurable m',
    map_measureReal_apply (continuous_applyMatrix _).measurable m',e] at d
  exact d.trans ((add_le_add le_rfl r).trans (add_halves ε).le)

end CenteredCov
end GaussianWave

end

/-!
# Gaussian restrictions and uniform event control in arbitrary finite coordinates
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {K : Matrix ι ι ℝ}
    {μ : Measure (ι → ℝ)}

def takeCoords (f : κ → ι) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (f i))

theorem gaussian_coords [IsGaussian μ] (f : κ → ι) :
    IsGaussian (μ.map (restrictLabels f)) := isGaussian_map (μ := μ) (takeCoords f)

omit [Fintype ι] [Fintype κ] in
theorem CenteredCov.coords (u : CenteredCov μ K) (f : κ → ι) :
    CenteredCov (μ.map (restrictLabels f)) (K.submatrix f f) := by
  have m := (measurable_restrictLabels f).aemeasurable (μ := μ)
  refine ⟨fun i => ?_,fun i => ?_,fun i j => ?_⟩
  · exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable m).mpr (u.square _)
  · rw [integral_map m (measurable_pi_apply i).aestronglyMeasurable]
    exact u.mean _
  · rw [integral_map m ((measurable_pi_apply i).mul
      (measurable_pi_apply j)).aestronglyMeasurable]
    exact u.pair _ _

theorem CenteredCov.events_any [IsGaussian μ] (u : CenteredCov μ K) (p : K.PosDef)
    {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ M in 𝓝 K, ∀ (ν : Measure (ι → ℝ)), IsGaussian ν → CenteredCov ν M →
      ∀ A : Set (ι → ℝ), MeasurableSet A → |ν.real A - μ.real A| ≤ ε := by
  let e := (Fintype.equivFin ι).symm
  haveI := gaussian_coords (μ := μ) e
  have s : (K.submatrix e e).PosDef := by
    rw [(p.posSemidef.submatrix _).posDef_iff_isUnit,isUnit_iff_isUnit_det,
      det_submatrix_equiv_self]
    exact isUnit_iff_ne_zero.mpr p.det_pos.ne'
  have q := (u.coords e).events s h
  have c : Continuous (fun M : Matrix ι ι ℝ => M.submatrix e e) := by
    exact continuous_matrix (fun i j => continuous_apply_apply (e i) (e j))
  filter_upwards [(c.tendsto K).eventually q] with M b
  intro ν g v A m
  haveI := g
  have s := (measurable_restrictLabels e.symm) m
  have r := b _ (gaussian_coords e) (v.coords e) _ s
  have a : restrictLabels e ⁻¹' (restrictLabels e.symm ⁻¹' A) = A := by
    ext z
    simp [restrictLabels,Function.comp_def]
  rw [map_measureReal_apply (measurable_restrictLabels _) s,
    map_measureReal_apply (measurable_restrictLabels _) s,a] at r
  exact r

end GaussianWave

end

/-!
# Independent pairs as the reference law for two sampled neighborhoods
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical

namespace Sampling
variable {ι : Type} [Fintype ι] {K : Matrix ι ι ℝ} {μ : Measure (ι → ℝ)}

def paste (ι : Type) [Fintype ι] :
    ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ((ι ⊕ ι) → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)))

def double (μ : Measure (ι → ℝ)) := (μ.prod μ).map (paste ι)

instance [IsGaussian μ] : IsGaussian (double μ) := isGaussian_map (paste ι)

theorem double_cov [IsProbabilityMeasure μ] (u : CenteredCov μ K) :
    CenteredCov (double μ) (fromBlocks K 0 0 K) := by
  have m := (paste ι).continuous.measurable.aemeasurable (μ := μ.prod μ)
  refine ⟨fun i => ?_,fun i => ?_,fun i j => ?_⟩
  · apply (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable m).mpr
    cases i with
    | inl i => exact (u.square i).comp_fst μ
    | inr i => exact (u.square i).comp_snd μ
  · rw [double,integral_map m (measurable_pi_apply i).aestronglyMeasurable]
    cases i with
    | inl i =>
      change (∫ x, x.1 i ∂μ.prod μ) = _
      rw [integral_fun_fst (fun x : ι → ℝ => x i),u.mean]; simp
    | inr i =>
      change (∫ x, x.2 i ∂μ.prod μ) = _
      rw [integral_fun_snd (fun x : ι → ℝ => x i),u.mean]; simp
  · rw [double,integral_map m ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
    cases i <;> cases j
    · rename_i i j
      change (∫ x, x.1 i * x.1 j ∂μ.prod μ) = K i j
      rw [integral_fun_fst (fun x : ι → ℝ => x i * x j),u.pair]; simp
    · rename_i i j
      change (∫ x, x.1 i * x.2 j ∂μ.prod μ) = 0
      rw [integral_prod_mul (fun x : ι → ℝ => x i) (fun y : ι → ℝ => y j),u.mean,zero_mul]
    · rename_i i j
      change (∫ x, x.2 i * x.1 j ∂μ.prod μ) = 0
      simp_rw [mul_comm]
      rw [integral_prod_mul (fun x : ι → ℝ => x j) (fun y : ι → ℝ => y i),u.mean,zero_mul]
    · rename_i i j
      change (∫ x, x.2 i * x.2 j ∂μ.prod μ) = K i j
      rw [integral_fun_snd (fun x : ι → ℝ => x i * x j),u.pair]; simp

theorem double_pos [IsProbabilityMeasure μ] (u : CenteredCov μ K) (p : K.PosDef) :
    (fromBlocks K 0 0 K).PosDef := by
  rw [(double_cov u).positive.posDef_iff_isUnit,isUnit_iff_isUnit_det,det_fromBlocks_zero₁₂]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero p.det_pos.ne' p.det_pos.ne')

def both (A B : Set (ι → ℝ)) : Set ((ι ⊕ ι) → ℝ) :=
  restrictLabels Sum.inl ⁻¹' A ∩ restrictLabels Sum.inr ⁻¹' B

omit [Fintype ι] in
theorem meas_both {A B : Set (ι → ℝ)} (a : MeasurableSet A) (b : MeasurableSet B) :
    MeasurableSet (both A B) :=
  ((measurable_restrictLabels _) a).inter ((measurable_restrictLabels _) b)

theorem double_both [IsProbabilityMeasure μ] {A B : Set (ι → ℝ)} (a : MeasurableSet A) (b : MeasurableSet B) :
    (double μ).real (both A B) = μ.real A * μ.real B := by
  rw [double,map_measureReal_apply (paste ι).continuous.measurable (meas_both a b)]
  change (μ.prod μ).real (A ×ˢ B) = _
  rw [Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

theorem double_close [IsGaussian μ] (u : CenteredCov μ K) (p : K.PosDef)
    {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ M in 𝓝 (fromBlocks K 0 0 K), ∀ (ν : Measure ((ι ⊕ ι) → ℝ)), IsGaussian ν →
      CenteredCov ν M → ∀ A B : Set (ι → ℝ), MeasurableSet A → MeasurableSet B →
        |ν.real (both A B) - μ.real A * μ.real B| ≤ ε := by
  filter_upwards [(double_cov u).events_any (double_pos u p) h] with M hm
  intro ν g v A B a b
  rw [← double_both a b]
  exact hm ν g v _ (meas_both a b)

end Sampling
end GaussianWave

end

/-!
# First and second moments with two roots sampled independently
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical
open Counting

namespace Counting.Law
variable {R Y : Type} [Fintype R] [Fintype Y] (U : Law R) (P : R → Law Y)

def joint : Law (R × Y) where
  p z := U.p z.1 * (P z.1).p z.2
  nonneg _ := mul_nonneg (U.nonneg _) ((P _).nonneg _)
  mass := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum,mass]

theorem joint_mean (f : R × Y → ℝ) :
    (U.joint P).mean f = U.mean (fun x => (P x).mean (fun y => f (x,y))) := by
  simp only [mean,joint,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,
    Finset.mul_sum,mul_assoc]

def two := U.joint (fun _ => U)

theorem two_mean (f : R × R → ℝ) :
    U.two.mean f = U.mean (fun x => U.mean (fun y => f (x,y))) := U.joint_mean _ _

theorem mean_add (f g : R → ℝ) :
    U.mean (fun x => f x + g x) = U.mean f + U.mean g := map_add _ f g

theorem mean_sub (f g : R → ℝ) :
    U.mean (fun x => f x - g x) = U.mean f - U.mean g := map_sub _ f g

theorem mean_const_mul (c : ℝ) (f : R → ℝ) :
    U.mean (fun x => c * f x) = c * U.mean f := map_smul _ c f

theorem mean_mul_const (c : ℝ) (f : R → ℝ) :
    U.mean (fun x => f x * c) = U.mean f * c := by
  simp_rw [mul_comm _ c,U.mean_const_mul]

theorem mean_product (f g : R → ℝ) :
    U.mean f * U.mean g = U.two.mean (fun p => f p.1 * g p.2) := by
  rw [two_mean]
  simp only [mean_const_mul,mean_mul_const]

theorem avg_defect (Q : Law Y) (f : Y → R → ℝ) (v : R → ℝ) :
    Q.mean (fun y => (U.mean (f y) - U.mean v)^2) =
    U.two.mean (fun z => Q.mean (fun y => (f y z.1 - v z.1) * (f y z.2 - v z.2))) := by
  have r (y : Y) : (U.mean (f y) - U.mean v)^2 =
      U.two.mean (fun z => (f y z.1 - v z.1) * (f y z.2 - v z.2)) := by
    rw [← U.mean_sub,sq,U.mean_product]
  simp_rw [r]
  exact Q.swap U.two (fun z y => (f y z.1 - v z.1) * (f y z.2 - v z.2))

theorem upper {f : R → ℝ} {δ B : ℝ} (h : 0 ≤ δ) (p : R → Prop)
    (s : ∀ i, ¬ p i → f i ≤ δ) (a : ∀ i, f i ≤ B) :
    U.mean f ≤ δ + B * U.prob p := by
  have w : U.mean ((fun _ => δ) + B • (fun i => if p i then (1:ℝ) else 0)) =
      δ + B * U.prob p := by rw [map_add,map_smul,U.avg_const]; rfl
  rw [← w]
  refine U.mono (fun i => ?_)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  · rw [mul_one]
    exact (a i).trans (le_add_of_nonneg_left h)
  · rw [mul_zero,add_zero]
    exact s i (by assumption)

end Counting.Law

namespace Sampling
variable {R Y : Type} [Fintype R] [Fintype Y]

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_mul (p q : Prop) : bit p * bit q = bit (p ∧ q) := by
  by_cases h : p <;> simp [bit,h]

theorem defect_eq (Q : Law Y) (f g : Y → Prop) (a b : ℝ) :
    Q.mean (fun y => (bit (f y) - a) * (bit (g y) - b)) =
    (Q.prob (fun y => f y ∧ g y) - a*b) -
      b*(Q.prob f - a) - a*(Q.prob g - b) := by
  simp only [sub_mul,mul_sub,bit_mul,Q.mean_sub,Q.mean_mul_const,Q.mean_const_mul,
    Q.avg_const]
  change Q.prob (fun y => f y ∧ g y) - a * Q.prob g - (Q.prob f * b - a*b) = _
  ring

end Sampling
end GaussianWave

end

/-!
# Conditional variance for arbitrary shifted bin events
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical
open Counting
namespace Sampling
variable {I J Y R : Type} [Fintype I] [Fintype J] [Fintype Y] [Fintype R]
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {ν : Measure (J → ℝ)} [IsGaussian ν]
    {M : Matrix J J ℝ} {δ : ℝ}

def ClosePair (μ : Measure (I → ℝ)) (δ : ℝ) (K : Matrix (I ⊕ I) (I ⊕ I) ℝ) :=
  ∀ ρ : Measure ((I ⊕ I) → ℝ), IsGaussian ρ → CenteredCov ρ K →
    ∀ A B : Set (I → ℝ), MeasurableSet A → MeasurableSet B →
      |ρ.real (both A B) - μ.real A * μ.real B| ≤ δ

def pick2 (v : R → I → J) (z : R × R) := Sum.elim (v z.1) (v z.2)

def twoCov (M : Matrix J J ℝ) (v : R → I → J) (z : R × R) :=
  M.submatrix (pick2 v z) (pick2 v z)

variable (Q : Law Y) (f : R → Y → Prop) (v : R → I → J) (A : R → Set (I → ℝ))

structure Realizes (ν : Measure (J → ℝ)) : Prop where
  meas : ∀ r, MeasurableSet (A r)
  one : ∀ r, Q.prob (f r) = ν.real (restrictLabels (v r) ⁻¹' A r)
  two : ∀ r s, Q.prob (fun y => f r y ∧ f s y) =
    ν.real ((restrictLabels (v r) ⁻¹' A r) ∩ (restrictLabels (v s) ⁻¹' A s))

omit [Fintype R] in
theorem pair_estimate (u : CenteredCov ν M) (w : Realizes Q f v A ν) (z : R × R)
    (c : ClosePair μ δ (twoCov M v z)) :
    Q.mean (fun y => (bit (f z.1 y) - μ.real (A z.1)) *
      (bit (f z.2 y) - μ.real (A z.2))) ≤ 3 * δ := by
  have h := c _ (gaussian_coords (pick2 v z)) (u.coords (pick2 v z))
  have d (B C : Set (I → ℝ)) (b : MeasurableSet B) (e : MeasurableSet C) :
      |ν.real ((restrictLabels (v z.1) ⁻¹' B) ∩ (restrictLabels (v z.2) ⁻¹' C)) -
      μ.real B * μ.real C| ≤ δ := by
    have t := h B C b e
    rw [map_measureReal_apply (measurable_restrictLabels _) (meas_both b e)] at t
    exact t
  have r := d _ _ (w.meas z.1) (w.meas z.2)
  have a := d _ _ (w.meas z.1) .univ
  have b := d _ _ .univ (w.meas z.2)
  simp only [preimage_univ,inter_univ,univ_inter,show μ.real univ = 1 by simp,mul_one,one_mul] at a b
  rw [defect_eq,w.one,w.one,w.two]
  have k (x : ℝ) (p : |x| ≤ δ) (S : Set (I → ℝ)) : -(μ.real S * x) ≤ δ := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs x) measureReal_nonneg).trans
      ((mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one).trans p)
  linarith [(abs_le.mp r).2,k _ a (A z.2),k _ b (A z.1)]

omit [Fintype I] in
theorem bounded_residual (p : Prop) (S : Set (I → ℝ)) : |bit p - μ.real S| ≤ 1 := by
  have a : μ.real S ≤ 1 := measureReal_le_one
  have b : 0 ≤ μ.real S := measureReal_nonneg
  unfold bit
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem conditional_variance (U : Law R) (u : CenteredCov ν M)
    (w : Realizes Q f v A ν) (d : 0 < δ) :
    Q.mean (fun y => (U.mean (fun r => bit (f r y)) - U.mean (fun r => μ.real (A r)))^2) ≤
    3*δ + U.two.prob (fun z => ¬ClosePair μ δ (twoCov M v z)) := by
  rw [U.avg_defect Q (fun y r => bit (f r y))]
  nth_rw 1 [← one_mul (U.two.prob _)]
  apply U.two.upper (by positivity)
  · exact fun z c => pair_estimate Q f v A u w z (not_not.mp c)
  · intro z
    refine le_trans (Q.mono ?_) (Q.avg_const 1).le
    intro y
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_one₀ (bounded_residual _ _) (abs_nonneg _) (bounded_residual _ _))

end Sampling
end GaussianWave

end

/-!
# Spatial concentration under a common Gaussian vector

The underlying finite law can vary with n. Two rows are sampled
independently, conditional on the same graph. The signal offsets
can be arbitrary measurable events in each row.
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical
open Counting
namespace Sampling

theorem prob_joint {Ω Y : Type} [Fintype Ω] [Fintype Y] (P : Law Ω) (Q : Ω → Law Y)
    (p : Ω × Y → Prop) :
    (P.joint Q).prob p = P.mean (fun x => (Q x).prob (fun y => p (x,y))) :=
  P.joint_mean Q (fun z => bit (p z))

section Limit
variable {Ω Y : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, Fintype (Y n)]
    {P : ∀ n, Law (Ω n)} {Q : ∀ n, Ω n → Law (Y n)}

theorem inProb_of_sq {X : ∀ n, Ω n → ℝ} {x : ℝ}
    (h : Tendsto (fun n => (P n).mean (fun i => (X n i-x)^2)) atTop (𝓝 0)) :
    InProb P X x := by
  intro W w
  obtain ⟨ε,a,r⟩ := Metric.mem_nhds_iff.mp w
  have b : 0 < ε^2 := by positivity
  have q := h.div_const (ε^2)
  rw [zero_div] at q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q
  · intro n; exact (P n).prob_nonneg _
  intro n
  rw [le_div_iff₀ b,mul_comm]
  apply (P n).markov (fun _ => sq_nonneg _)
  intro i e
  have u : ε ≤ |X n i - x| := le_of_not_gt fun c => e (r (by
    rw [Metric.mem_ball,Real.dist_eq]; exact c))
  simpa only [sq_abs] using pow_le_pow_left₀ a.le u 2

theorem combine_sq {X : ∀ n, Ω n → Y n → ℝ} {Z : ∀ n, Ω n → ℝ} {x : ℝ}
    (h : Tendsto (fun n => (P n).mean (fun i => (Q n i).mean
      (fun j => (X n i j-Z n i)^2))) atTop (𝓝 0))
    (z : InProb P Z x) (w : ∀ n i, Z n i ∈ Icc (0:ℝ) 1) :
    InProb (fun n => (P n).joint (Q n)) (fun n y => X n y.1 y.2) x := by
  have u := z.average (fun a => (a-x)^2) (by fun_prop) isCompact_Icc (by fun_prop) w
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0)] at u
  have t := (h.add u).const_mul 2
  rw [add_zero,mul_zero] at t
  apply inProb_of_sq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
  · exact fun n => Law.mean_nonneg _ (fun _ => sq_nonneg _)
  intro n
  dsimp only
  rw [Law.joint_mean,← Law.mean_add,← Law.mean_const_mul]
  apply Law.mono
  intro i
  rw [← (Q n i).avg_const ((Z n i-x)^2),← Law.mean_add,← Law.mean_const_mul]
  apply Law.mono
  intro j
  nlinarith [sq_nonneg (X n i j - 2*Z n i + x)]

variable {I : Type} [Fintype I] {J R : ℕ → Type}
    [∀ n, Fintype (J n)] [∀ n, Fintype (R n)]
    {μ : Measure (I → ℝ)} [IsGaussian μ] {K : Matrix I I ℝ}
    (U : ∀ n, Law (R n))
    (ν : ∀ n, Ω n → Measure (J n → ℝ))
    [∀ n i, IsGaussian (ν n i)]
    {M : ∀ n, Ω n → Matrix (J n) (J n) ℝ}
    (f : ∀ n, Ω n → R n → Y n → Prop)
    (v : ∀ n, Ω n → R n → I → J n)
    (A : ∀ n, Ω n → R n → Set (I → ℝ))

theorem gaussian_samples (u : CenteredCov μ K) (p : K.PosDef)
    (m : ∀ n i, CenteredCov (ν n i) (M n i))
    (w : ∀ n i, Realizes (Q n i) (f n i) (v n i) (A n i) (ν n i))
    (pairs : InProb (fun n => (P n).joint (fun _ => (U n).two))
      (fun n z => twoCov (M n z.1) (v n z.1) z.2) (fromBlocks K 0 0 K))
    {x : ℝ}
    (z : InProb P (fun n i => (U n).mean (fun j => μ.real (A n i j))) x) :
    InProb (fun n => (P n).joint (Q n))
      (fun n y => (U n).mean (fun j => bit (f n y.1 j y.2))) x := by
  refine combine_sq (Q := Q) (X := fun n i y => (U n).mean (fun j => bit (f n i j y))) ?_ z ?_
  swap
  · intro n i
    exact ⟨Law.mean_nonneg _ (fun _ => measureReal_nonneg),
      ((U n).mono (fun _ => measureReal_le_one)).trans ((U n).avg_const 1).le⟩
  apply Metric.tendsto_nhds.mpr
  intro ε e
  have a : 0 < ε/6 := by positivity
  have b := pairs {W | ClosePair μ (ε/6) W} (double_close u p a)
  filter_upwards [b.eventually (gt_mem_nhds (half_pos e))] with n r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Law.mean_nonneg _
    (fun _ => Law.mean_nonneg _ (fun _ => sq_nonneg _)))]
  apply ((P n).mono (fun i => conditional_variance _ _ _ _ _ (m n i) (w n i) a)).trans_lt
  rw [Law.mean_add,Law.avg_const]
  rw [prob_joint] at r
  exact lt_of_lt_of_eq (add_lt_add_left r (3*(ε/6))) (by ring)

end Limit
end Sampling
end GaussianWave

end

/-!
# Averaging a translated event against an absolutely continuous law

The translated events need not be continuity sets for the signal.
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical
open Counting
namespace Sampling
variable {d : ℕ} {μ ν : Measure (Vec d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set (Vec d)}

def shifted (A : Set (Vec d)) (x : Vec d) := (fun y => x+y) ⁻¹' A

theorem shifted_meas (m : MeasurableSet A) (x : Vec d) : MeasurableSet (shifted A x) :=
  (measurable_const.add measurable_id) m

def response (ν : Measure (Vec d)) (A : Set (Vec d)) (x : Vec d) := ν.real (shifted A x)

theorem response_test (m : MeasurableSet A) (ν : Measure (Vec d)) (x : Vec d) :
    response ν A x = ∫ y, A.indicator (1 : Vec d → ℝ) (x+y) ∂ν := by
  rw [response,← integral_indicator_one (shifted_meas m _)]
  rfl

theorem response_cont (m : MeasurableSet A) (a : ν ≪ volume) :
    Continuous (response ν A) := by
  let ψ := A.indicator (1 : Vec d → ℝ)
  have h : Test ψ := by
    refine ⟨measurable_const.indicator m,1,fun x => ?_⟩
    by_cases e : x ∈ A <;> simp [ψ,e]
  let τ : C(Vec d,C(Vec d,Vec d)) :=
    (⟨fun p => -p.1+p.2,by fun_prop⟩ : C(Vec d × Vec d,Vec d)).curry
  have hp (t : Vec d) : MeasurePreserving (τ t) volume volume :=
    measurePreserving_add_left volume (-t)
  let f := fun x => (ν.rnDeriv volume x).toReal
  have hf : Integrable f := Measure.integrable_toReal_rnDeriv
  have hc := (continuous_const (y := hf.toL1 f)).compMeasurePreservingLp
    τ.continuous hp ENNReal.one_ne_top
  refine ((h.continuous_pair volume).comp hc).congr ?_
  intro t
  rw [response_test m,← integral_rnDeriv_smul a,
    ← integral_add_left_eq_self (fun x => (ν.rnDeriv volume x).toReal • ψ (t+x)) (-t)]
  apply integral_congr_ae
  filter_upwards [((Lp.coeFn_compMeasurePreserving (hf.toL1 f) (hp t)).trans
    ((hp t).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toL1))] with x hx
  rw [hx,add_neg_cancel_left,smul_eq_mul,mul_comm]
  rfl

theorem response_mean (m : MeasurableSet A) :
    (∫ x, response ν A x ∂μ) = (μ ∗ ν).real A := by
  rw [← integral_indicator_one m,integral_conv ((integrable_const _).indicator m)]
  simp_rw [response_test m]

def WeakRows {Ω R : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, Fintype (R n)]
    (P : ∀ n, Law (Ω n)) (U : ∀ n, Law (R n))
    (X : ∀ n, Ω n → R n → Vec d) (μ : Measure (Vec d)) : Prop :=
  ∀ F : Vec d → ℝ, Continuous F → (∀ x, F x ∈ Icc (0:ℝ) 1) →
    InProb P (fun n i => (U n).mean (fun r => F (X n i r))) (∫ x, F x ∂μ)

theorem WeakRows.event {Ω R : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, Fintype (R n)]
    {P : ∀ n, Law (Ω n)} {U : ∀ n, Law (R n)} {X : ∀ n, Ω n → R n → Vec d}
    (w : WeakRows P U X μ) (m : MeasurableSet A) (a : ν ≪ volume) :
    InProb P (fun n i => (U n).mean (fun r => ν.real (shifted A (X n i r)))) ((μ ∗ ν).real A) := by
  rw [← response_mean m]
  exact w _ (response_cont m a) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)

end Sampling

namespace Counting.Law
variable {A B : Type} [Fintype A] [Fintype B]

theorem recode_mean (P : Law A) (f : A → B) (v : B → ℝ) :
    (P.recode f).mean v = P.mean (fun x => v (f x)) := by
  simp only [mean,recode,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem observed_probability {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Q : Ω → A} (q : Measurable Q) (f : A → B) (p : B → Prop) :
    ((Quant.distribution P q).recode f).prob p = P.real {x | p (f (Q x))} := by
  have r : MeasurableSet {x | p (f (Q x))} :=
    q (Set.toFinite {j | p (f j)}).measurableSet
  rw [prob,recode_mean,← integral_indicator_one r]
  have t := (Quant.by_cells (P := P) q (fun j => if p (f j) then 1 else 0)).2
  exact t.symm

end Counting.Law
end GaussianWave

end

/-!
# Finite-coordinate convergence in probability
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical
namespace Counting
variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {P : ∀ n, Law (Ω n)}
    {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {X : ∀ n, Ω n → E} {x : E}

theorem Law.prob_mono {A : Type} [Fintype A] (P : Law A) {p q : A → Prop}
    (h : ∀ x, p x → q x) : P.prob p ≤ P.prob q := by
  apply P.mono
  intro i
  by_cases a : p i
  · simp [a,h i a]
  · simp only [if_neg a]
    split <;> simp

theorem InProb.pull {Y : ∀ n, Ω n → F} {y : F}
    (b : ∀ A ∈ 𝓝 y, ∃ B ∈ 𝓝 x, ∀ n i, X n i ∈ B → Y n i ∈ A)
    (h : InProb P X x) : InProb P Y y := by
  intro A a
  obtain ⟨B,m,t⟩ := b A a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h B m)
    (fun n => (P n).prob_nonneg _) (fun n => (P n).prob_mono fun i g u => g (t n i u))

theorem InProb.comp (h : InProb P X x) {f : E → F} (q : ContinuousAt f x) :
    InProb P (fun n i => f (X n i)) (f x) :=
  h.pull fun _ m => ⟨_,q.preimage_mem_nhds m,fun _ _ e => e⟩

theorem Law.union_bound {A J : Type} [Fintype A] [Fintype J] (P : Law A) (p : A → Prop)
    (q : J → A → Prop) (h : ∀ x, p x → ∃ j, q j x) :
    P.prob p ≤ ∑ j, P.prob (q j) := by
  simp only [Law.prob,← map_sum]
  apply P.mono
  intro x
  simp only [Finset.sum_apply]
  have a (j : J) (_ : j ∈ Finset.univ) : (0:ℝ) ≤ if q j x then 1 else 0 := by split <;> simp
  split
  next e =>
    obtain ⟨j,w⟩ := h x e
    exact (if_pos w).symm.le.trans (Finset.single_le_sum a (Finset.mem_univ j))
  exact Finset.sum_nonneg a

theorem InProb.of_finite {J G : Type} [Fintype J] [NormedAddCommGroup G]
    {Z : ∀ n, Ω n → J → G} {z : J → G}
    (h : ∀ j, InProb P (fun n i => Z n i j) (z j)) : InProb P Z z := by
  intro A m
  obtain ⟨ε,p,b⟩ := Metric.mem_nhds_iff.mp m
  have t := tendsto_finset_sum Finset.univ (fun j _ => h j _ (Metric.ball_mem_nhds _ p))
  rw [Finset.sum_const_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
  · exact fun n => (P n).prob_nonneg _
  intro n
  apply Law.union_bound
  intro i r
  by_contra! w
  apply r
  apply b
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff p]
  intro j
  have r : dist (Z n i j) (z j) < ε := w j
  rw [dist_eq_norm] at r
  exact r

theorem InProb.matrix {ι κ : Type} [Fintype ι] [Fintype κ]
    {Z : ∀ n, Ω n → Matrix ι κ ℝ} {z : Matrix ι κ ℝ}
    (h : ∀ j k, InProb P (fun n i => Z n i j k) (z j k)) : InProb P Z z :=
  InProb.of_finite (Z := fun n i j k => Z n i j k) (fun j => InProb.of_finite (h j))

end Counting
end GaussianWave

end
