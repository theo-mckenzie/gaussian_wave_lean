import GaussianWave.MarkovIdentification
import Mathlib.Probability.Independence.Integration

/-! Actual standard deviations in both regressions. Each residual scale is
the target variance, even when the original two variances differ. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U V N M : Ω → ℝ} {θ : ℝ} {b c : ℝ≥0}

def standardized (μ : Measure Ω) (U : Ω → ℝ) (x : Ω) :=
  (Real.sqrt (Var[U; μ]))⁻¹ * U x

namespace Regression
variable (R : Regression μ U V N θ b)
include R

omit [IsProbabilityMeasure μ] in
theorem target_variance (L : Regression μ V U M θ c) (h : |θ| < 1) :
    Var[V; μ] = (b:ℝ) ∧ Var[U; μ] = (c:ℝ) ∧
    θ * Real.sqrt (Var[U; μ]) = θ * Real.sqrt (Var[V; μ]) := by
  have t := (sq_lt_one_iff_abs_lt_one θ).mpr h
  by_cases w : θ = 0
  · have a := R.var_eq t
    have d := L.var_eq t
    simp only [w,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,one_mul,zero_add] at a d ⊢
    exact ⟨a,d,trivial⟩
  obtain ⟨x,y,z⟩ := R.same_scale L t (Or.inl w)
  rw [x,y,z]
  exact ⟨rfl,rfl,rfl⟩

omit R [IsProbabilityMeasure μ] in
theorem rescale_noise (n : Measurable N) (g : μ.map N = gaussianReal 0 b)
    (p : 0 < b) :
    μ.map (fun x => (Real.sqrt (b:ℝ))⁻¹ * N x) = gaussianReal 0 1 := by
  let r := (Real.sqrt (b:ℝ))⁻¹
  have u : (0:ℝ) < b := by exact_mod_cast p
  have e : scaledVar r b = 1 := by
    apply NNReal.eq
    rw [scaledVar_val,NNReal.coe_one,show r = _ from rfl,inv_pow,Real.sq_sqrt u.le,inv_mul_cancel₀ u.ne']
  change μ.map ((fun y : ℝ => r * y) ∘ N) = _
  rw [← Measure.map_map (g := fun y : ℝ => r*y) (by fun_prop) n,g,
    gaussianReal_map_const_mul,mul_zero]
  exact congrArg (gaussianReal 0) e

omit [IsProbabilityMeasure μ] in
theorem normalize (L : Regression μ V U M θ c) (h : |θ| < 1) (p : 0 < b) :
    Regression μ (standardized μ U) (standardized μ V)
      (fun x => (Real.sqrt (b:ℝ))⁻¹ * N x) θ 1 := by
  obtain ⟨a,d,j⟩ := R.target_variance L h
  refine ⟨measurable_const.mul R.root,measurable_const.mul R.noise,
    R.square.const_mul _,?_,rescale_noise R.noise R.gaussian p,
    R.independent.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id),?_⟩
  · unfold standardized
    rw [integral_const_mul,R.centered,mul_zero]
  filter_upwards [R.equation] with x t
  unfold standardized
  rw [t,a]
  by_cases w : θ = 0
  · simp [w]
  rw [a] at j
  rw [mul_left_cancel₀ w j]
  ring

omit [IsProbabilityMeasure μ] in
theorem actual_correlation (L : Regression μ V U M θ c) (h : |θ| < 1)
    (p : 0 < b) (q : 0 < c) :
    (∫ x, standardized μ U x * standardized μ V x ∂μ) = θ := by
  have a := R.normalize L h p
  have d := L.normalize R h q
  rw [a.cross,(a.target_variance d h).2.1,NNReal.coe_one,mul_one]

theorem actual_roots (L : Regression μ V U M θ c) (h : |θ| < 1)
    (p : 0 < b) (q : 0 < c) :
    μ.map (standardized μ U) = gaussianReal 0 1 ∧
    μ.map (standardized μ V) = gaussianReal 0 1 := by
  have a := R.normalize L h p
  have d := L.normalize R h q
  have t := (sq_lt_one_iff_abs_lt_one θ).mpr h
  exact ⟨a.root_gaussian d t,d.root_gaussian a t⟩

theorem marginal (L : Regression μ V U M θ c) (h : |θ| < 1)
    (p : 0 < b) (q : 0 < c) : μ.map U = gaussianReal 0 c := by
  have d := (R.actual_roots L h p q).1
  let r := Real.sqrt (Var[U; μ])
  have w := (R.target_variance L h).2.1
  have u : 0 < Var[U; μ] := by rw [w];exact_mod_cast q
  have v : 0 < r := Real.sqrt_pos.mpr u
  have z : (fun y : ℝ => r*y) ∘ standardized μ U = U := by
    funext x
    exact mul_inv_cancel_left₀ v.ne' _
  have e : scaledVar r 1 = c := by
    apply NNReal.eq
    rw [scaledVar_val,NNReal.coe_one,mul_one,show r = _ from rfl,Real.sq_sqrt u.le,w]
  conv_lhs => rw [← z]
  rw [← Measure.map_map (g := fun y : ℝ => r*y) (by fun_prop)
      (R.normalize L h p).root,d,gaussianReal_map_const_mul,mul_zero]
  exact congrArg (gaussianReal 0) e

end Regression
end GaussianWave

end

/-! Gaussian marginals of every linear functional on a star. No common
scale is required. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

variable {d e : ℕ} {a b : Vec d} {u v : Vec e}
    {μ : Measure (Vec d)} {ν : Measure (Vec e)} {r r' : ℝ≥0}

def NormalLabel (μ : Measure (Vec d)) (w : Vec d) :=
  ∃ t : ℝ≥0, μ.map (label w) = gaussianReal 0 t

def NormalStar (μ : Measure (Vec d)) := ∀ w, NormalLabel μ w

theorem NormalLabel.smul (h : NormalLabel μ a) (p : ℝ) : NormalLabel μ (p • a) := by
  obtain ⟨t,e⟩ := h
  refine ⟨scaledVar p t,?_⟩
  rw [show label (p • a) = (fun x : ℝ => p*x) ∘ label a from funext (label_smul p a),
    ← Measure.map_map (g := fun x : ℝ => p*x) (by fun_prop) (continuous_label _).measurable,
    e,gaussianReal_map_const_mul,mul_zero]
  rfl

theorem BranchLaw.normal_of_root (L : BranchLaw a μ r) (h : NormalLabel μ a) :
    NormalStar μ := by
  intro w
  obtain ⟨t,e⟩ := h
  let p := coeff a w
  have hv := orth_perp L.root_ne w
  have hi : IndepFun (fun z => p * label a z) (label (perp a w)) μ :=
    (L.indep_label hv).comp (measurable_const.mul measurable_id) measurable_id
  have hm : μ.map (fun z => p * label a z) = gaussianReal 0 (scaledVar p t) := by
    rw [← show (fun x : ℝ => p*x) ∘ label a = (fun z => p * label a z) from rfl,
      ← Measure.map_map (g := fun x : ℝ => p*x) (by fun_prop) (continuous_label a).measurable,
      e, gaussianReal_map_const_mul, mul_zero]
    rfl
  have he := gaussianReal_add_gaussianReal_of_indepFun hi hm (L.orthogonal _ hv)
  have hf : (fun z => p * label a z) + label (perp a w) = label w := by
    funext z
    simp only [Pi.add_apply, label, perp_dot, p]
    ring
  rw [hf,zero_add] at he
  exact ⟨_,he⟩

theorem Star.normal_of_pair {S : Star d} (hd : d = 2) (i : Fin d)
    (h : ∀ p q, NormalLabel μ (combine p q S.a (S.b i))) : NormalStar μ := by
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

theorem PairLink.normal_next {S : Star e} {i : Fin e}
    (L : PairLink μ a b ν S.a (S.b i)) (he : 2 ≤ e)
    (branch : 3 ≤ e → ∃ r, BranchLaw S.a ν r)
    (hs : NormalStar μ) : NormalStar ν := by
  by_cases h : e = 2
  · apply Star.normal_of_pair (S := S) h i
    intro x y
    unfold NormalLabel
    rw [← (L.change_pair x y x y).law_left.map_eq]
    exact hs _
  obtain ⟨_, H⟩ := branch (by omega)
  apply H.normal_of_root
  unfold NormalLabel
  rw [← L.law_left.map_eq]
  exact hs _

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem PairLink.normal_seed (L : PairLink μ a b ν u v)
    (A : BranchLaw a μ r) (B : BranchLaw v ν r') (C : Centered μ) (D : Centered ν)
    (h₂ : ∀ x, MemLp (label x) 2 μ) (h₂' : ∀ y, MemLp (label y) 2 ν)
    (hn : ∀ p : ℝ, b ≠ p • a) : NormalStar μ ∧ NormalStar ν := by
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
  have h₁ : NormalLabel μ (unitLabel a) :=
    ⟨r', R.marginal revR ht A.scale_pos B.scale_pos⟩
  have h₂v : NormalLabel ν (unitLabel v) :=
    ⟨r, L.normalized.flip.law_left.map_eq.symm.trans (revR.marginal R ht B.scale_pos A.scale_pos)⟩
  exact ⟨A.normalize.normal_of_root h₁, B.normalize.normal_of_root h₂v⟩

namespace StarLaws
variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}
    {l : ℝ} {i : T} (P : StarLaws G)

theorem normal_propagate (E : Expanding B) (h : P.Branches)
    (hs : NormalStar (P.μ i)) : ∀ x, NormalStar (P.μ x) := by
  intro x
  have reach := E.connected i x
  induction reach with
  | refl => exact hs
  | @tail x y _ hy ih =>
    obtain ⟨k, hk⟩ := hy
    obtain ⟨j, hj⟩ := B.opposite hk
    exact (P.link hk hj).flip.normal_next (S := G.star y) (i := j)
      (E.min_degree y) (h y) ih

theorem normal_stars (E : Expanding B) (R : G.Regular l) (H : P.Smooth) :
    ∀ x, NormalStar (P.μ x) := by
  obtain ⟨a, i, b, j, p, q, ha, hb, C, hq⟩ := good_chain E R
  obtain ⟨_,h₁⟩ := H.branches a ha
  obtain ⟨_,h₂⟩ := H.branches b hb
  have t := (C.endpoint_link R P).normal_seed h₁ h₂ (H.mean a) (H.mean b)
    (H.square a) (H.square b) ((G.star a).endpoint_nonparallel i p hq)
  exact P.normal_propagate E H.branches t.1

end StarLaws
end GaussianWave

end

/-! Gaussian stars at every regular energy, including the zeros of
corridor coefficients and rational residuals. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
  {l : ℝ} {X : Process D}

theorem gaussian_stars_of_planes (E : Expanding B) (h : D.IsRegular l) (F : Frames B l)
    (H : X.CenteredSolution l) (P : X.PlaneDensities (h.2.data.boundary E) F) :
    ∀ x : V, IsGaussian (X.starLaw (x := x) rfl) := by
  let C := h.2.data.boundary E
  intro x
  have m := (H.laws E C F).normal_stars E (C.regular F) (H.smooth E C F P) (D.ty x)
  haveI := gaussian_of_labels m
  rw [← H.recover E C F x]
  exact isGaussian_map (μ := (H.laws E C F).μ (D.ty x))
    (LinearMap.toContinuousLinearMap ((C.data (D.ty x)).A (F _)).mulVecLin)

end GaussianWave

end

/-! Remove the added wave without requiring the output covariance to
be a common scalar multiple of the wave covariance. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
  {l : ℝ} {X : Process D}

theorem cancel_scalar_gaussian {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ≥0} (e : μ ∗ gaussianReal 0 b = gaussianReal 0 a) :
    μ = gaussianReal 0 (a-b) := by
  have h := gaussian_variance_order e
  have t : μ ∗ gaussianReal 0 b = gaussianReal 0 (a-b) ∗ gaussianReal 0 b := by
    rw [e,gaussianReal_conv_gaussianReal,tsub_add_cancel_of_le h,zero_add]
  apply Measure.ext_of_charFun
  funext s
  have j := congrArg (fun P : Measure ℝ => charFun P s) t
  dsimp only at j
  rw [charFun_conv,charFun_conv] at j
  exact mul_right_cancel₀ (char_gaussian_ne _ _) j

theorem cancel_normal {n : ℕ} {μ ν : Measure (Vec n)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t)
    (Y : ∀ v, ∃ r : ℝ≥0, ν.map (label v) = gaussianReal 0 r)
    (Z : ∀ v, ∃ r : ℝ≥0, ((μ.prod ν).map (mixFields t)).map (label v) = gaussianReal 0 r) :
    IsGaussian μ := by
  apply gaussian_of_labels
  intro v
  let s := Real.sqrt (1+t)
  have z : scaleLaw ((μ.prod ν).map (mixFields t)) s = hotLaw μ ν t := by
    rw [heat_mix,scale_scale,mul_inv_cancel₀ (show s ≠ 0 from by unfold s; positivity),scale_one]
  have q := congrArg (Measure.map (labelL v)) z
  rw [hotLaw_map] at q
  change (scaleLaw ((μ.prod ν).map (mixFields t)) s).map (label v) =
    hotLaw (μ.map (label v)) (ν.map (label v)) t at q
  obtain ⟨a,e⟩ := Z v
  obtain ⟨b,f⟩ := Y v
  rw [scale_projection,e,f,hotLaw] at q
  simp only [smul_eq_mul,gaussianReal_map_const_mul,mul_zero] at q
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (continuous_label v).measurable.aemeasurable
  exact ⟨_,cancel_scalar_gaussian q.symm⟩

namespace Process

theorem CenteredSolution.directional (H : X.CenteredSolution l) (G : X.Gaussian)
    {n} (v : Fin n → V) (u : Vec n) : ∃ r : ℝ≥0,
    (X.μ.map (restrictLabels v)).map (label u) = gaussianReal 0 r := by
  have hm := (measurable_restrictLabels v).aemeasurable (μ := X.μ)
  have m : CenteredCov (X.μ.map (restrictLabels v))
      (Matrix.of fun i j => X.secondKernel (v i) (v j)) := by
    refine ⟨fun i => ?_,fun i => ?_,fun i j => ?_⟩
    · exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hm).mpr
        (H.square _)
    · rw [integral_map hm (measurable_pi_apply i).aestronglyMeasurable]
      exact H.centered _
    · rw [integral_map hm ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
      rfl
  haveI := G v
  exact ⟨_,m.gaussian_projection u⟩

theorem remove_gaussian (X Y : Process D) (M : X.CenteredSolution l)
    (N : Y.CenteredSolution l) (G : Y.Gaussian) {t : ℝ} (ht : 0 ≤ t)
    (H : (X.warm Y t).Gaussian) : X.Gaussian := by
  have f (n) (v : Fin n → V) : IsGaussian (X.μ.map (restrictLabels v)) := by
    haveI := Measure.isProbabilityMeasure_map (μ := X.μ) (measurable_restrictLabels v).aemeasurable
    haveI := Measure.isProbabilityMeasure_map (μ := Y.μ) (measurable_restrictLabels v).aemeasurable
    apply cancel_normal ht (N.directional G v)
    rw [← X.restrict_mix Y v t]
    exact (X.heat_centered Y M N t).directional H v
  intro ι _ v
  let e := Fintype.equivFin ι
  let u := v ∘ e.symm
  let L : Vec (Fintype.card ι) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := restrictLabels e, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  haveI := f _ u
  have h := isGaussian_map (μ := X.μ.map (restrictLabels u)) L.toContinuousLinearMap
  change IsGaussian ((X.μ.map (restrictLabels u)).map (restrictLabels e)) at h
  have a : restrictLabels e ∘ restrictLabels u = restrictLabels v := by
    funext z i
    simp [restrictLabels,u]
  rwa [Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _),a] at h

end Process
end GaussianWave

end

/-! Linear predictors on an arbitrary finite (possibly singular) overlap.
The normal equations are solvable because an annihilator corresponds to
a random variable that is zero almost surely. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

namespace LeastSquares
variable {ι J : Type} [Fintype J] {μ : Measure (ι → ℝ)}
    {K : Matrix ι ι ℝ} (C : CenteredCov μ K) (w : J → ι)

theorem linear_coordinates (p : (J → ℝ) →ₗ[ℝ] ℝ) :
    ∃ a, ∀ x, p x = a ⬝ᵥ x := by
  refine ⟨fun i => p (Pi.single i 1),fun x => ?_⟩
  have s : (∑ i, x i • (Pi.single i (1:ℝ) : J → ℝ)) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = p (∑ i, x i • (Pi.single i (1:ℝ) : J → ℝ)) := congrArg p s.symm
    _ = _ := by simp [map_sum,dotProduct,mul_comm]

include C in
theorem normal_equations (y : ι) :
    ∃ a : J → ℝ, ∀ j, K (w j) y = ∑ k, a k * K (w j) (w k) := by
  let A := K.submatrix w w
  let v := fun j => K (w j) y
  let u := fun (z : ι → ℝ) (j : J) => z (w j)
  have annihilate (p : J → ℝ) (h : ∀ a, p ⬝ᵥ A *ᵥ a = 0) :
      ∀ᵐ z ∂μ, p ⬝ᵥ u z = 0 := by
    have m : CenteredCov (μ.map u) A := by
      have t : Measurable u := measurable_pi_lambda _ fun j => measurable_pi_apply _
      refine ⟨fun j => ?_,fun j => ?_,fun i j => ?_⟩
      · exact (memLp_map_measure_iff (measurable_pi_apply j).aestronglyMeasurable
          t.aemeasurable).mpr (C.square _)
      · rw [integral_map t.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
        exact C.mean _
      · rw [integral_map t.aemeasurable ((measurable_pi_apply i).mul
          (measurable_pi_apply j)).aestronglyMeasurable]
        exact C.pair _ _
    have e : p ᵥ* A = 0 := by
      funext j
      simpa only [dotProduct_mulVec,dotProduct_single,mul_one,Pi.zero_apply]
        using h (Pi.single j 1)
    exact ae_of_ae_map (measurable_pi_lambda _ (fun j => measurable_pi_apply (w j))).aemeasurable
      (m.annihilate e)
  have t : v ∈ LinearMap.range A.mulVecLin := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ m
    obtain ⟨p,hp⟩ := linear_coordinates φ
    have f (a) : p ⬝ᵥ A *ᵥ a = 0 := by
      rw [← hp]
      exact (Submodule.mem_dualAnnihilator _).mp m _ ⟨a,rfl⟩
    have s : (∫ z, (p ⬝ᵥ u z) * z y ∂μ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [annihilate p f] with z hz
      exact (congrArg (· * z y) hz).trans (zero_mul _)
    simp only [dotProduct,Finset.sum_mul,u,mul_assoc] at s
    rw [integral_finset_sum _ (f := fun j (z : ι → ℝ) => p j * (z (w j) * z y))
      (fun j _ => ((C.square _).integrable_mul (C.square _)).const_mul _)] at s
    simp only [integral_const_mul,C.pair] at s
    rw [hp]
    exact s
  obtain ⟨a,ha⟩ := t
  refine ⟨a,fun j => ?_⟩
  simpa only [v,Matrix.mulVecLin_apply,Matrix.mulVec,A,dotProduct,submatrix_apply,
    mul_comm] using (congrFun ha j).symm

include C in
theorem orthogonal_fit : ∃ P : Matrix ι J ℝ,
    ∀ j y, (∫ z, z (w j) * (z y - (P *ᵥ (fun k => z (w k))) y) ∂μ) = 0 := by
  choose p a using normal_equations C w
  refine ⟨Matrix.of p,fun j y => ?_⟩
  simp only [Matrix.mulVec,Matrix.of_apply,dotProduct,Finset.mul_sum,mul_sub]
  have hi (i : J) : Integrable (fun z => z (w j) * (p y i * z (w i))) μ :=
    (C.square _).integrable_mul ((C.square _).const_mul _)
  have hj : Integrable (fun z => z (w j) * z y) μ := (C.square _).integrable_mul (C.square _)
  rw [integral_sub hj
        (integrable_finset_sum _ (fun i _ => hi i)),
      integral_finset_sum _ (fun i _ => hi i), C.pair, a]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_left_comm _ (p y i),integral_const_mul,C.pair]

variable [Fintype ι]

def readLinear (w : J → ι) : (ι → ℝ) →L[ℝ] (J → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z j => z (w j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem gaussian_fit [IsGaussian μ] (c : ∀ i, (∫ z, z i ∂μ) = 0) :
    ∃ p : (J → ℝ) →L[ℝ] (ι → ℝ), ∃ r : (ι → ℝ) →L[ℝ] (ι → ℝ),
      IndepFun (readLinear w) r μ ∧ ∀ z, r z + p (readLinear w z) = z := by
  let M : Matrix ι ι ℝ := Matrix.of (fun i j => ∫ z, z i * z j ∂μ)
  have h : CenteredCov μ M :=
    ⟨fun i => IsGaussian.memLp_dual μ (ContinuousLinearMap.proj i) 2 (by simp), c,fun _ _ => rfl⟩
  obtain ⟨P,hp⟩ := orthogonal_fit h w
  let p := P.mulVecLin.toContinuousLinearMap
  let r := ContinuousLinearMap.id ℝ (ι → ℝ) - p.comp (readLinear w)
  exact ⟨p,r,h.blocks_indep _ _ hp,fun z => sub_add_cancel z _⟩

end LeastSquares
end GaussianWave

end

/-! A right-side innovation independent of the overlap is independent
of the entire left-hand observation under separation. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

namespace Split
variable {Ω α β ι : Type} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → α} {B : Ω → β} {W : Ω → ι}

theorem Separate.innovation (h : Separate μ A B W) (a : Measurable A)
    (b : Measurable B) (w : Measurable W) {u : α → ι} (c : Measurable u)
    (e : u ∘ A = W) (i : IndepFun W B μ) : IndepFun A B μ := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t m n
  let f := t.indicator (fun _ => (1:ℝ≥0∞))
  let g := s.indicator (fun _ => (1:ℝ≥0∞))
  have mf : Measurable f := measurable_const.indicator n
  have mg : Measurable g := measurable_const.indicator m
  have z : Read μ W W (f ∘ B) (fun _ => ∫⁻ x, f (B x) ∂μ) := by
    intro j r
    rw [lintegral_mul_const (f := fun x => j (W x)) _ (r.comp w)]
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (r.comp w) (mf.comp b) (i.comp r mf)
  have l := h.test w c e mf measurable_const z _ mg
  rw [lintegral_mul_const (f := fun x => g (A x)) _ (mg.comp a)] at l
  have d : (fun x => g (A x) * (f ∘ B) x) =
      (A ⁻¹' s ∩ B ⁻¹' t).indicator 1 := by
    funext x
    by_cases p : A x ∈ s <;> by_cases q : B x ∈ t <;> simp [f,g,p,q]
  have u' : (fun x => g (A x)) = (A ⁻¹' s).indicator 1 := by
    funext x
    by_cases p : A x ∈ s <;> simp [g,p]
  have v' : (fun x => f (B x)) = (B ⁻¹' t).indicator 1 := by
    funext x
    by_cases p : B x ∈ t <;> simp [f,p]
  rwa [d,u',v',lintegral_indicator_one ((a m).inter (b n)),lintegral_indicator_one (a m),
    lintegral_indicator_one (b n)] at l

theorem pull_indep (a : Measurable A) (b : Measurable B)
    {Δ : Type} [MeasurableSpace Δ] {ρ : Measure Δ} {r : Δ → Ω} (d : Measurable r)
    (h : IndepFun A B (ρ.map r)) : IndepFun (A ∘ r) (B ∘ r) ρ := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t m n
  have z := indepFun_iff_measure_inter_preimage_eq_mul.mp h s t m n
  rw [Measure.map_apply d ((a m).inter (b n)),Measure.map_apply d (a m),Measure.map_apply d (b n)] at z
  exact z

end Split
end GaussianWave

end

/-! Separated Gaussian marginals glue to a Gaussian vector. The proof
works with an arbitrary finite overlap, including singular pairs. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

namespace Region
open LeastSquares
variable {V : Type} {A B : Set V} {μ : Measure (V → ℝ)} [IsProbabilityMeasure μ]

def stitch (A B : Set V) [Fintype A] [Fintype B] [Fintype ↥(A ∪ B)] :
    ((A → ℝ) × (B → ℝ)) →L[ℝ] (↥(A ∪ B) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := merge A B
      map_add' := by intro x y; funext i; simp only [merge,Pi.add_apply]; split <;> rfl
      map_smul' := by intro c x; funext i; simp only [merge,Pi.smul_apply]; split <;> rfl }

theorem gaussian_union (a : A.Finite) (b : B.Finite)
    (m : ∀ x, (∫ z, z x ∂μ) = 0)
    (h : Separated μ A B (A ∩ B)) (g : IsGaussian (law μ A)) (j : IsGaussian (law μ B)) :
    IsGaussian (law μ (A ∪ B)) := by
  letI := a.fintype
  letI := b.fintype
  letI := (a.union b).fintype
  letI := (a.inter_of_left B).fintype
  let u : ↥(A ∩ B) → A := fun i => ⟨i,i.property.1⟩
  let v : ↥(A ∩ B) → B := fun i => ⟨i,i.property.2⟩
  have q (i : B) : (∫ z, z i ∂law μ B) = 0 := by
    rw [law,integral_map (measurable_restrictLabels _).aemeasurable
      (measurable_pi_apply _).aestronglyMeasurable]
    exact m i.val
  obtain ⟨p,r,i,z⟩ := gaussian_fit v q
  have n : IndepFun (takeOn (A ∩ B)) (r ∘ takeOn B) μ :=
    Split.pull_indep (readLinear v).continuous.measurable r.continuous.measurable
      (take_meas B) i
  have t : IndepFun (takeOn A) (r ∘ takeOn B) μ :=
    (Split.Separate.restrict h measurable_id r.continuous.measurable).innovation
       (take_meas _) (r.continuous.measurable.comp (take_meas _)) (take_meas _)
       (readLinear u).continuous.measurable rfl n
  let R := fun x => (takeOn A x, r (takeOn B x))
  have mr : Measurable R := (take_meas _).prodMk (r.continuous.measurable.comp (take_meas _))
  have gr : IsGaussian (μ.map R) := by
    have e : μ.map R = (law μ A).prod ((law μ B).map r) := by
      rw [show law μ B = μ.map (takeOn B) from rfl,
        Measure.map_map r.continuous.measurable (take_meas _)]
      exact (indepFun_iff_map_prod_eq_prod_map_map (take_meas A).aemeasurable
        (r.continuous.measurable.comp (take_meas _)).aemeasurable).mp t
    rw [e]
    infer_instance
  let l := ContinuousLinearMap.fst ℝ (A → ℝ) (B → ℝ)
  let s := ContinuousLinearMap.snd ℝ (A → ℝ) (B → ℝ)
  let L := (stitch A B).comp (l.prod (s + p.comp ((readLinear u).comp l)))
  have eq : L ∘ R = takeOn (A ∪ B) := by
    funext x
    change merge A B (takeOn A x, r (takeOn B x) + p (readLinear v (takeOn B x))) = _
    rw [z]
    exact merge_trim (takeOn (A ∪ B) x)
  have f := isGaussian_map (μ := μ.map R) L
  rw [Measure.map_map L.continuous.measurable mr,eq] at f
  exact f

end Region
end GaussianWave

end

/-! Induction across a separating edge and then over the finitely many
branches of a ball. Gaussianity on a single star alone is insufficient. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

open LeastSquares Region
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {μ : Measure (V → ℝ)} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem gaussian_subtuple {J K : Type} [Fintype J] [Fintype K]
    {a : J → V} {b : K → V} (h : IsGaussian (μ.map (restrictLabels a)))
    (f : ∀ i, ∃ j, a j = b i) : IsGaussian (μ.map (restrictLabels b)) := by
  choose w q using f
  have u : readLinear w ∘ restrictLabels a = restrictLabels b := by
    funext z i
    exact congrArg z (q i)
  have t := isGaussian_map (μ := μ.map (restrictLabels a)) (readLinear w)
  rwa [Measure.map_map (readLinear w).continuous.measurable (measurable_restrictLabels _),u] at t

namespace TypedTree
variable (D) (m : ∀ v, (∫ z, z v ∂μ) = 0)
    (a : D.TwoMarkov μ) (s : ∀ x, IsGaussian (law μ (D.ball x 1)))
include a s m

theorem sprout_normal (k : ℕ)
    (u : ∀ ⦃x y⦄, D.graph.Adj x y → IsGaussian (law μ (D.piece x y k)))
    (x : V) (J) : IsGaussian (law μ (D.sprout x k J)) := by
  induction J using Finset.induction_on with
  | empty => rw [D.sprout_empty]; exact s _
  | @insert i J h ih =>
    rw [D.sprout_insert]
    refine gaussian_union (D.sprout_finite _ _ _) (D.piece_finite _ _ _) m ?_ ih
      (u (D.nbr_adj x i).symm)
    rw [D.sprout_inter x k J i h]
    exact (a (D.nbr_adj x i)).mono (D.sprout_flank x k J i h) inter_subset_left

theorem piece_normal (k : ℕ) : ∀ ⦃x y⦄, D.graph.Adj x y →
    IsGaussian (law μ (D.piece x y k)) := by
  induction k with
  | zero =>
    intro x y h
    rw [D.piece_zero h]
    letI := (D.lens_finite x y 0).fintype
    letI := (D.ball_finite x 1).fintype
    exact gaussian_subtuple (s x) (fun i => ⟨⟨i.val,D.star_shared h i.property⟩,rfl⟩)
  | succ k ih =>
    intro x y h
    obtain ⟨i,rfl⟩ := D.nbr_onto h
    rw [← D.sprout_erase]
    exact D.sprout_normal m a s k ih _ _

theorem ball_normal (x : V) (k : ℕ) :
    IsGaussian (law μ (D.ball x (k+1))) := by
  rw [← D.sprout_all]
  exact D.sprout_normal m a s k (D.piece_normal m a s k) x _

end TypedTree

theorem Process.normal_of_stars (X : Process D) (m : ∀ v, (∫ z, z v ∂X.μ) = 0)
    (a : D.TwoMarkov X.μ) (s : ∀ x, IsGaussian (X.starLaw (x := x) rfl)) :
    X.Gaussian := by
  have v (x : V) : IsGaussian (law X.μ (D.ball x 1)) := by
    letI := (D.ball_finite x 1).fintype
    apply gaussian_subtuple (s x)
    intro z
    have hz : D.depth x z.val ≤ 1 := z.property
    rcases Nat.eq_zero_or_pos (D.depth x z.val) with h|h
    · exact ⟨none,D.depth_zero.mp h⟩
    obtain ⟨i,e⟩ := D.nbr_onto (D.depth_one.mp (Nat.le_antisymm hz h))
    exact ⟨some i,e⟩
  obtain ⟨x⟩ := D.tree.isConnected.nonempty
  intro ι _ u
  let k := Finset.univ.sup (fun i => D.depth x (u i))
  letI := (D.ball_finite x (k+1)).fintype
  apply gaussian_subtuple (D.ball_normal m a v x k)
  intro i
  refine ⟨⟨u i,?_⟩,rfl⟩
  exact (Finset.le_sup (f := fun i => D.depth x (u i)) (Finset.mem_univ i)).trans (Nat.le_succ k)

end GaussianWave

end

/-! The Gaussian assertion of Theorem 1.14.
There is no branch exclusion and no assumption on the covariance of X. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {l : ℝ}

namespace Process
variable (X : Process D) (E : Expanding B) (h : D.IsRegular l)

include h in
theorem typical_gaussian (p : X.FreshTypical E) (M : X.CenteredSolution l) :
    X.Gaussian := by
  obtain ⟨Y, ⟨G,N⟩, _⟩ := h.unique_wave E
  have r := N.centered_solution E h
  obtain ⟨v, sep, q⟩ := X.warm_structure E h Y N G p M
  have a := gaussian_stars_of_planes E h (E.frames l) v q.branches
  intro ι _ vtx
  exact X.remove_gaussian Y M r G zero_le_one
    ((X.warm Y 1).normal_of_stars v.centered sep a) vtx

include h in
theorem every_regular (p : X.FreshTypical E)
    (mean : ∀ x, (∫ z, z x ∂X.μ) = 0)
    (moment : ∀ x, MemLp (fun z => z x) 2 X.μ)
    (eq : ∀ x, ∀ᵐ z ∂X.μ, (∑ i, z (D.nbr x i)) = l * z x)
    {J : Type} [Fintype J] (v : J → V) :
    IsGaussian (X.μ.map (restrictLabels v)) := by
  haveI := D.countable
  exact X.typical_gaussian E h p ⟨mean,moment,ae_all_iff.mpr eq⟩ v

end Process
end GaussianWave

end
