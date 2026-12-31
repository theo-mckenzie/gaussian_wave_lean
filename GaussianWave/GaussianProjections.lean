import GaussianWave.SpectralProjections

/-! # Positive kernel and the fixed-window reference process -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace TypedTree
open IntervalApprox
variable (D : TypedTree B V) (E : Expanding B)
    {a b : ℝ} (ha : D.traceMass E {a} = 0) (hb : D.traceMass E {b} = 0)

theorem form_finite_pos {f : ℝ → ℝ} (h : Continuous f) (p : ∀ t, 0 ≤ f t)
    {J : Type} [Fintype J] (v : J → V) (c : J → ℝ) :
    0 ≤ ∑ i, c i * ∑ j, (D.entry f (v i) (v j)).re * c j := by
  let w := ∑ i, (c i : ℂ) • unitVector (v i)
  have q : 0 ≤ ∫ t, f t ∂D.spectralMeasure w := integral_nonneg p
  rw [D.spectral_eval _ h] at q
  simp only [w,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    D.entry_inner, Complex.conj_ofReal,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at q
  convert q using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg (c i * ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D.real_symm,mul_comm]

include ha hb

theorem projection_symm (x y : V) : D.projection a b x y = D.projection a b y x :=
  tendsto_nhds_unique_of_eventuallyEq (D.projection_limit E x y ha hb 0)
    (D.projection_limit E y x ha hb 0) (.of_forall fun _ => D.real_symm _ _ _)

theorem projection_psd {J : Type} [Fintype J] (v : J → V) (c : J → ℝ) :
    0 ≤ ∑ i, c i * ∑ j, D.projection a b (v i) (v j) * c j := by
  have t := tendsto_finset_sum Finset.univ (fun i _ =>
    (tendsto_finset_sum Finset.univ (fun j _ =>
      (D.projection_limit E (v i) (v j) ha hb 0).mul_const (c j))).const_mul (c i))
  exact ge_of_tendsto t (.of_forall (fun n => D.form_finite_pos (box_continuous a b 0 n)
    (fun x => (bounded a b 0 n x).1) v c))

theorem ray_map (e : a ≤ b) (σ : D.graph ≃g D.graph) (x y : V) (s : ℝ) :
    (D.spectralMeasure (ray (σ x) (σ y) s)).real (Icc a b) =
      (D.spectralMeasure (ray x y s)).real (Icc a b) := by
  apply mul_left_cancel₀ Real.pi_ne_zero
  have t (u v : V) := inversion e _ (D.ray_atom E u v s ha) (D.ray_atom E u v s hb)
  refine tendsto_nhds_unique_of_eventuallyEq (t (σ x) (σ y)) (t x y) ?_
  filter_upwards [self_mem_nhdsWithin] with η (p : 0 < η)
  refine integral_congr_ae (.of_forall fun u => ?_)
  have m (x y : V) : (D.column univ (spectralPoint u η) (σ x) (σ y)).im =
      (D.column univ (spectralPoint u η) x y).im :=
    mul_left_cancel₀ p.ne' (D.noise_map u p σ x y)
  have q : spectralPoint u η ∈ CavitySystem.upper := by
    simpa [spectralPoint,CavitySystem.upper] using p
  have z := D.poisson_ray (σ x) (σ y) s _ q
  rw [m,m,m,← D.poisson_ray x y s _ q] at z
  simpa only [spectralPoint,Complex.add_im,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_I_im,Complex.mul_I_re,neg_zero,zero_add,add_zero] using z

theorem projection_map (e : a ≤ b) (σ : D.graph ≃g D.graph) (x y : V) :
    D.projection a b (σ x) (σ y) = D.projection a b x y := by
  rw [projection,projection,D.ray_map E ha hb e,D.ray_map E ha hb e]

end TypedTree

open Types.Parts Region

structure WindowSpec (D : TypedTree B V) (E : Expanding B) where
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi
  left : D.traceMass E {lo} = 0
  right : D.traceMass E {hi} = 0
  mass : 0 < D.traceMass E (Icc lo hi)

namespace WindowSpec
variable {D : TypedTree B V} {E : Expanding B} (W : WindowSpec D E)

def weight := D.traceMass E (Icc W.lo W.hi)

def K (x y : V) := D.projection W.lo W.hi x y / W.weight

def kernel : PositiveKernel V where
  val := W.K
  symm x y := by rw [K,K,D.projection_symm E W.left W.right]
  positive v c := by
    have b := div_nonneg (D.projection_psd E W.left W.right v c) W.mass.le
    simp only [K,weight,div_mul_eq_mul_div,← Finset.sum_div,← mul_div_assoc]
    exact b

def factor : W.kernel.Factor := by
  haveI := D.countable
  haveI := D.tree.isConnected.nonempty
  exact W.kernel.factor

def process : Process D where
  μ := W.factor.law
  prob := inferInstance
  invariant σ _ := W.factor.invariant σ fun x y => by
    change W.K _ _ = W.K _ _
    rw [K,K,D.projection_map E W.left W.right W.ordered]

theorem gaussian : W.process.Gaussian :=
  fun {_} _ u => W.factor.finite_gaussian u

theorem cov {J : Type} [Fintype J] (v : J → V) :
    CenteredCov (W.process.μ.map (restrictLabels v)) (Matrix.of fun i j => W.K (v i) (v j)) :=
  W.factor.finite_cov v

def reference : Profiles D E := profile D E W.process

theorem reference_cov (k : ℕ) (i : I) :
    let v := orderOfSet (region D E k i)
    CenteredCov (W.reference k i : Measure (Vec (card (region D E k i)))) (Matrix.of fun j m => W.K (v j) (v m)) ∧
    IsGaussian (W.reference k i : Measure (Vec (card (region D E k i)))) := by
  let v := orderOfSet (region D E k i)
  change CenteredCov (regionLaw W.process (region D E k i)) (Matrix.of fun j m => W.K (v j) (v m)) ∧ IsGaussian (regionLaw W.process (region D E k i))
  rw [reg_eq]
  exact ⟨W.cov v,W.gaussian v⟩

end WindowSpec
end GaussianWave

end

/-! # The common vertex Gaussian and exact conditional laws -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open IntervalApprox
namespace Superposition

variable (J : Type) [Fintype J]

def iid : Measure (J → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)

instance iid_prob : IsProbabilityMeasure (iid J) := by unfold iid; infer_instance

theorem iid_reindex :
    iid J = (standard (card J)).map (restrictLabels (equivFin J)) := by
  rw [standard,initialNoise_pi]
  have e := (measurePreserving_piCongrLeft (fun _ : J => gaussianReal 0 1)
    (equivFin J).symm).map_eq
  have q : ⇑(MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) (equivFin J).symm) =
      restrictLabels (equivFin J) := by
    funext x j
    obtain ⟨k,rfl⟩ := (equivFin J).symm.surjective j
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [restrictLabels]
  rw [q] at e
  exact e.symm

instance iid_gaussian : IsGaussian (iid J) := by
  rw [iid_reindex]
  haveI := (standard_spherical (card J)).gaussian
  exact gaussian_coords _

theorem iid_cov [DecidableEq J] : CenteredCov (iid J) (1 : Matrix J J ℝ) := by
  rw [iid_reindex]
  have h := (standard_spherical (card J)).matched.covariance.coords (equivFin J)
  simpa only [Matrix.submatrix_one_equiv] using h

variable {J} [DecidableEq J] {M K : Matrix J J ℝ}

omit [DecidableEq J] in
theorem gaussian_unique {μ ν : Measure (J → ℝ)} [IsGaussian μ] [IsGaussian ν]
    (u : CenteredCov μ K) (v : CenteredCov ν K) : μ = ν := by
  apply law_ext
  intro n z
  haveI := gaussian_coords (μ := μ) z
  haveI := gaussian_coords (μ := ν) z
  apply ext_labels
  intro c
  rw [(u.coords z).gaussian_projection, (v.coords z).gaussian_projection]

theorem iid_orthogonal (U : Matrix J J ℝ) (u : U * Uᵀ = 1) :
    (iid J).map U.mulVec = iid J := by
  haveI := gaussian_matrix (μ := iid J) U
  have t := (iid_cov J).map U
  rw [mul_one,u] at t
  exact gaussian_unique t (iid_cov J)

variable (h : M.IsHermitian) (a b : ℝ)
open Eigenbasis

theorem band_rank :
    (band h a b).rank = (Finset.univ.filter (fun i => h.eigenvalues i ∈ Icc a b)).card := by
  have u : h.eigenvectorUnitary.val.det * (star h.eigenvectorUnitary.val).det = 1 := by
    rw [← Matrix.det_mul]
    exact (congrArg Matrix.det (unitary.coe_mul_star_self h.eigenvectorUnitary)).trans Matrix.det_one
  have w : IsUnit (h.eigenvectorUnitary.val.det) :=
    isUnit_of_mul_eq_one _ _ u
  have r : IsUnit (star h.eigenvectorUnitary.val).det :=
    isUnit_of_mul_eq_one _ h.eigenvectorUnitary.val.det (by rw [mul_comm]; exact u)
  rw [band,Eigenbasis.apply,rank_mul_eq_left_of_isUnit_det _ _ r,
    rank_mul_eq_right_of_isUnit_det _ _ w,rank_diagonal,Fintype.card_subtype]
  congr 1
  ext i
  simp [mask]

/-- The zero-rank convention gives zero labels. Failure events still include rank zero. -/
def labels (P : Matrix J J ℝ) (c : ℝ) := (Real.sqrt c • P).mulVec

theorem labels_cov {c : ℝ} (p : 0 ≤ c) :
    CenteredCov ((iid J).map (labels (band h a b) c)) (c • band h a b) := by
  have t := (iid_cov J).map (Real.sqrt c • band h a b)
  rw [mul_one,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt p,band_symm,band_idem] at t
  exact t

instance labels_gaussian (P : Matrix J J ℝ) (c : ℝ) :
    IsGaussian ((iid J).map (labels P c)) := gaussian_matrix _

/-- No injectivity requirement on the observation map. -/
theorem labels_block {κ : Type} [Fintype κ] (v : κ → J) {c : ℝ} (p : 0 ≤ c) :
    CenteredCov (((iid J).map (labels (band h a b) c)).map (restrictLabels v))
      ((c • band h a b).submatrix v v) ∧
    IsGaussian (((iid J).map (labels (band h a b) c)).map (restrictLabels v)) :=
  ⟨(labels_cov h a b p).coords v,gaussian_coords _⟩

end Superposition
namespace Types.Parts
variable (P : B.Parts) (g : Shuffle P.color) (a b : ℝ)
open Superposition

theorem fraction_eq_rank :
    P.fraction g a b = ((P.proj g a b).rank : ℝ) / P.N := by
  rw [fraction_count,proj,band_rank]
  rfl

def sampleGaussian :=
  Superposition.labels (P.proj g a b) ((P.N : ℝ) / ((P.proj g a b).rank : ℝ))

theorem sampleGaussian_cov :
    CenteredCov ((iid P.Site).map (P.sampleGaussian g a b))
      (((P.fraction g a b)⁻¹) • (P.proj g a b)) := by
  rw [fraction_eq_rank,inv_div]
  exact labels_cov (P.hermitian (P.draw g)) a b (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end Types.Parts
end GaussianWave

end

/-! # Pair covariance for two observations using one projected vertex vector -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Sampling IntervalApprox Config.Numbering
namespace Types.Parts.Rows
variable {P : B.Parts} {D : TypedTree B V} {x : V} {C : ℝ} {E : Expanding B}
    (W : WindowSpec D E)

theorem projection_cross_square (T : Rows P D x C) (h : 0 ≤ C)
    (g : Shuffle P.color) (y z : V) :
    T.law.two.mean (fun w =>
      (P.proj g W.lo W.hi (T.site g w.1 y) (T.site g w.2 z))^2) ≤
        (C * B.maxDegree ^ D.depth z x) / P.N := by
  rw [Law.two_mean]
  apply le_trans (T.law.mono ?_) (T.law.avg_const ((C * B.maxDegree ^ D.depth z x) / P.N)).le
  intro i
  let u := T.site g i y
  apply (T.spread h g z (fun q => (P.proj g W.lo W.hi u q)^2) (fun _ => sq_nonneg _)).trans
  rw [roots,Law.mean_uniform,P.sites,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine mul_le_of_le_one_right (by positivity) ?_
  exact Eigenbasis.sum_square (P.hermitian (P.draw g)) _ (fun _ => by
    rw [abs_of_nonneg (mask_bounds _ _ _).1]
    exact (mask_bounds _ _ _).2) _

variable (P' : ℕ → B.Parts) (T : ∀ n, Rows (P' n) D x C)
    (grow : Tendsto (fun n => ((P' n).N : ℝ)) atTop atTop)
    (h : 0 ≤ C)

include grow h in
theorem projection_cross_entry (y z : V) :
    InProb (pairDraw P' T) (fun n w =>
      (P' n).proj w.1 W.lo W.hi ((T n).site w.1 w.2.1 y) ((T n).site w.1 w.2.2 z)) 0 := by
  have e := (tendsto_const_nhds (x := C * B.maxDegree ^ D.depth z x)).div_atTop grow
  apply inProb_of_sq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
  · exact fun _ => Law.mean_nonneg _ (fun _ => sq_nonneg _)
  intro n
  simp only [sub_zero,pairDraw,Law.joint_mean]
  exact (Law.mono _ (fun g => (T n).projection_cross_square W h g y z)).trans
    ((draws (P' n).color).avg_const _).le

include grow h in
theorem projection_cross_reverse (y z : V) :
    InProb (pairDraw P' T) (fun n w =>
      (P' n).proj w.1 W.lo W.hi ((T n).site w.1 w.2.2 y) ((T n).site w.1 w.2.1 z)) 0 := by
  have r (n : ℕ) (g : Shuffle (P' n).color) (i j : (P' n).Site) :
      (P' n).proj g W.lo W.hi i j = (P' n).proj g W.lo W.hi j i := by
    have e := Eigenbasis.band_symm ((P' n).hermitian ((P' n).draw g)) W.lo W.hi
    exact congrArg (fun A => A j i) e
  simp_rw [r _ _ ((T _).site _ _ y) ((T _).site _ _ z)]
  exact projection_cross_entry W P' T grow h z y

include grow h in
theorem raw_pair {d : ℕ} (e : Fin d → V) :
    let K := Matrix.of fun i j => D.projection W.lo W.hi (e i) (e j)
    InProb (pairDraw P' T) (fun n w =>
      twoCov ((P' n).proj w.1 W.lo W.hi) (fun r => (T n).site w.1 r ∘ e) w.2)
      (fromBlocks K 0 0 K) := by
  dsimp only
  apply InProb.matrix
  intro i j
  cases i <;> cases j <;> rename_i i j <;>
    simp only [twoCov,pick2,submatrix_apply,Function.comp_apply,
      Sum.elim_inl,Sum.elim_inr, fromBlocks_apply₁₁,fromBlocks_apply₂₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₂,of_apply,Matrix.zero_apply]
  · have t := left P' T (projection_entry E P' T grow h W.left W.right (e i) (e j))
    exact t
  · exact projection_cross_entry W P' T grow h (e i) (e j)
  · exact projection_cross_reverse W P' T grow h (e i) (e j)
  · have t := right P' T (projection_entry E P' T grow h W.left W.right (e i) (e j))
    exact t

include grow in
theorem pair_fraction :
    InProb (pairDraw P' T) (fun n w => (P' n).fraction w.1 W.lo W.hi) W.weight := by
  intro U u
  have f := fraction_limit D E P' grow W.left W.right U u
  simp only [pairDraw,Law.prob,Law.joint_mean,lawOfGraphs] at f ⊢
  apply f.congr
  intro n
  exact congrArg (draws (P' n).color).mean
    (funext fun g => ((T n).law.two.avg_const _).symm)

include grow h in
theorem scaled_pair {d : ℕ} (e : Fin d → V) :
    let K := Matrix.of fun i j => W.K (e i) (e j)
    InProb (pairDraw P' T) (fun n w =>
      twoCov (((P' n).fraction w.1 W.lo W.hi)⁻¹ • (P' n).proj w.1 W.lo W.hi)
        (fun r => (T n).site w.1 r ∘ e) w.2) (fromBlocks K 0 0 K) := by
  have q := ((pair_fraction W P' T grow).both (raw_pair W P' T grow h e)).comp
    (f := fun u => u.1⁻¹ • u.2)
    ((continuousAt_fst.inv₀ W.mass.ne').smul continuousAt_snd)
  convert q using 1
  ext i j
  cases i <;> cases j <;> simp [WindowSpec.K,div_eq_inv_mul]

end Types.Parts.Rows
end GaussianWave

end

/-! # Bounded continuous Gaussian tests at possibly singular covariance -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace Superposition

variable {J : Type} [Fintype J] {K : Matrix J J ℝ}
    {μ : Measure (J → ℝ)} [IsGaussian μ] (u : CenteredCov μ K)

include u in
theorem test_tendsto {M : ℕ → Matrix J J ℝ} {ν : ℕ → Measure (J → ℝ)}
    (g : ∀ n, IsGaussian (ν n)) (p : ∀ n, CenteredCov (ν n) (M n))
    (t : Tendsto M atTop (𝓝 K)) (f : BoundedContinuousFunction (J → ℝ) ℝ) :
    Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let e := (equivFin J).symm
  let S (ρ : Measure (J → ℝ)) [IsGaussian ρ] : ProbabilityMeasure (Vec (card J)) :=
    ⟨ρ.map (restrictLabels e),Measure.isProbabilityMeasure_map (measurable_restrictLabels e).aemeasurable⟩
  let b := f.compContinuous (⟨restrictLabels e.symm,(takeCoords e.symm).continuous⟩ :
    C(Vec (card J),J → ℝ))
  have w := CompactLaw.gaussian_limit (ν := fun n => S (ν n)) (μ := S μ)
    (fun n => (p n).coords e) (u.coords e)
    (fun _ => gaussian_coords e) (gaussian_coords e) (fun i j =>
      ((continuous_apply_apply (e i) (e j)).tendsto K).comp t)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp w b
  have q (ρ : Measure (J → ℝ)) [IsGaussian ρ] :
      (∫ y, b y ∂(S ρ : Measure _)) = ∫ y, f y ∂ρ := by
    change (∫ y, b y ∂ρ.map (restrictLabels e)) = _
    rw [integral_map (measurable_restrictLabels _).aemeasurable b.continuous.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change f (restrictLabels e.symm (restrictLabels e y)) = f y
    congr 1
    ext i
    simp [restrictLabels]
  simpa only [q] using h

include u in
theorem near_test (f : BoundedContinuousFunction (J → ℝ) ℝ) (A : Set ℝ)
    (h : A ∈ 𝓝 (∫ x, f x ∂μ)) :
    ∀ᶠ M in 𝓝 K, ∀ ν : Measure (J → ℝ), IsGaussian ν → CenteredCov ν M →
      (∫ x, f x ∂ν) ∈ A := by
  by_contra t
  let R := {M | ∃ ν : Measure (J → ℝ), IsGaussian ν ∧ CenteredCov ν M ∧ (∫ x, f x ∂ν) ∉ A}
  have z : K ∈ closure R := by
    rw [mem_closure_iff_frequently]
    exact (not_eventually.mp t).mono fun _ p => by push Not at p; exact p
  letI : FrechetUrysohnSpace (Matrix J J ℝ) := inferInstanceAs (FrechetUrysohnSpace (J → J → ℝ))
  obtain ⟨M,a,c⟩ := mem_closure_iff_seq_limit.mp z
  change ∀ n, ∃ ν : Measure (J → ℝ), IsGaussian ν ∧ CenteredCov ν (M n) ∧ (∫ x, f x ∂ν) ∉ A at a
  choose ν g v q using a
  obtain ⟨n,p⟩ := ((test_tendsto u g v c f).eventually h).exists
  exact q n p

include u in
theorem gaussian_expectation {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {P : ∀ n, Law (Ω n)}
    {M : ∀ n, Ω n → Matrix J J ℝ} {ν : ∀ n, Ω n → Measure (J → ℝ)}
    (g : ∀ n i, IsGaussian (ν n i)) (p : ∀ n i, CenteredCov (ν n i) (M n i))
    (t : InProb P M K) (f : BoundedContinuousFunction (J → ℝ) ℝ) :
    Tendsto (fun n => (P n).mean (fun i => ∫ x, f x ∂ν n i)) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  have b : InProb P (fun n i => ∫ x, f x ∂ν n i) (∫ x, f x ∂μ) := by
    refine t.pull fun A h => ⟨_,near_test u f A h,?_⟩
    intro n i v
    exact v _ (g n i) (p n i)
  apply b.average id continuousAt_id (isCompact_Icc (a := -‖f‖) (b := ‖f‖))
    continuousOn_id
  intro n i
  haveI := g n i
  have w := norm_integral_le_of_norm_le_const (μ := ν n i)
    (f := fun x => f x) (.of_forall fun _ => f.norm_coe_le_norm _)
  rw [Real.norm_eq_abs,show (ν n i).real univ = 1 by simp,mul_one] at w
  exact abs_le.mp w

end Superposition
end GaussianWave

end

/-! # Variance of spatial tests for one shared Gaussian field -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Sampling
namespace Superposition

variable {J R H : Type} [Fintype J] [Fintype R] [Fintype H]
    (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ]
    (f : BoundedContinuousFunction (J → ℝ) ℝ)

def centered := f - BoundedContinuousFunction.const _ (∫ x, f x ∂μ)

def productTest : BoundedContinuousFunction ((J ⊕ J) → ℝ) ℝ :=
  (centered μ f).compContinuous ⟨restrictLabels Sum.inl,(takeCoords Sum.inl).continuous⟩ *
  (centered μ f).compContinuous ⟨restrictLabels Sum.inr,(takeCoords Sum.inr).continuous⟩

theorem double_zero : (∫ x, productTest μ f x ∂double μ) = 0 := by
  have a : (∫ x, centered μ f x ∂μ) = 0 := by
    simp only [centered,BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.const_apply]
    rw [integral_sub (f.integrable μ) (integrable_const _)]
    simp
  rw [double,integral_map (paste J).continuous.measurable.aemeasurable
    (productTest μ f).continuous.aestronglyMeasurable]
  change (∫ x, centered μ f x.1 * centered μ f x.2 ∂μ.prod μ) = 0
  rw [integral_prod_mul,a,zero_mul]

omit [Fintype R] in
theorem composed_integrable {X : Type} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {v : X → J → ℝ} (m : Measurable v) :
    Integrable (fun x => f (v x)) ν :=
  (f.integrable (ν.map v)).comp_measurable m

theorem interchange {X : Type} [MeasurableSpace X] (ν : Measure X)
    (U : Law R) (w : R → X → ℝ) (u : ∀ i, Integrable (w i) ν) :
    (∫ y, U.mean (fun i => w i y) ∂ν) = U.mean (fun i => ∫ y, w i y ∂ν) := by
  simp only [Law.mean,LinearMap.coe_mk,AddHom.coe_mk]
  rw [integral_finset_sum _ (fun i _ => (u i).const_mul (U.p i))]
  simp_rw [integral_const_mul]

variable (U : Law R) (v : R → J → H)

def deviation (y : H → ℝ) :=
  U.mean (fun i => f (restrictLabels (v i) y)) - ∫ x, f x ∂μ

omit [Fintype H] [Fintype J] [IsProbabilityMeasure μ] in
theorem deviation_square (y : H → ℝ) :
    deviation μ f U v y ^ 2 =
      U.two.mean (fun z => productTest μ f (restrictLabels (pick2 v z) y)) := by
  rw [deviation,sq,← U.avg_const (∫ x, f x ∂μ),← U.mean_sub,U.mean_product]
  rfl

variable (ν : Measure (H → ℝ)) [IsProbabilityMeasure ν]

omit [Fintype H] [IsProbabilityMeasure μ] in
theorem deviation_integrable :
    Integrable (fun y => deviation μ f U v y ^ 2) ν := by
  simp_rw [deviation_square]
  simp only [Law.mean,LinearMap.coe_mk,AddHom.coe_mk]
  exact integrable_finset_sum _ (fun z _ =>
    (composed_integrable (productTest μ f) (measurable_restrictLabels (pick2 v z))).const_mul _)

omit [Fintype H] [IsProbabilityMeasure μ] in
theorem deviation_formula :
    (∫ y, deviation μ f U v y ^ 2 ∂ν) =
      U.two.mean (fun z => ∫ x, productTest μ f x ∂ν.map (restrictLabels (pick2 v z))) := by
  simp_rw [deviation_square]
  rw [interchange ν U.two (fun z y => productTest μ f (restrictLabels (pick2 v z) y))
    (fun _ => composed_integrable _ (measurable_restrictLabels _))]
  exact congrArg U.two.mean (funext fun _ => (integral_map
    (measurable_restrictLabels _).aemeasurable (productTest μ f).continuous.aestronglyMeasurable).symm)

end Superposition
end GaussianWave

end
