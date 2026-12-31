import GaussianWave.RegularTree
import GaussianWave.CenteredSolutions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Independent wave heating on the full product space

The heating map uses one independent wave for the whole tree.
Every star projection is the corresponding normalized convolution.
No centering or covariance hypothesis is made about the input.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal MatrixOrder

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
    {l : ℝ} {C : Boundary B l} {K : V → V → ℝ} {G : StarSystem B}

/-- The squared norm with the matrix square root in (5.2). -/
def Snapshot.squares (P : Snapshot G) := B.total fun a i =>
  let S := G.star a
  let F := P.f a
  ∫ z, ‖(WithLp.toLp 2 (CFC.sqrt (S.Q i) *ᵥ
    (F.score z - (S.J i)ᵀ *ᵥ F.observed i z)) : EuclideanSpace ℝ (Fin (B.deg a)))‖^2 ∂F.μ

theorem Snapshot.squares_eq (P : Snapshot G) : P.squares = P.defect := by
  apply congrArg B.total
  funext a i
  let S := G.star a
  have hp : (S.Q i).PosSemidef := weight_psd _ _ (S.green.pos i)
  apply integral_congr_ae
  filter_upwards with z
  rw [EuclideanSpace.norm_sq_eq, energy_sqrt _ hp]
  simp [dotProduct, S, sq]

def mixFields (t : ℝ) (z : (V → ℝ) × (V → ℝ)) : V → ℝ :=
  (Real.sqrt (1+t))⁻¹ • (z.1 + Real.sqrt t • z.2)

theorem measurable_mixFields (t : ℝ) : Measurable (mixFields (V := V) t) := by
  apply measurable_pi_lambda
  intro i
  simp only [mixFields, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  fun_prop

namespace Process
variable (X Y : Process D)

theorem restrict_mix {ι : Type*} (v : ι → V) (t : ℝ) :
    ((X.μ.prod Y.μ).map (mixFields t)).map (restrictLabels v) =
      ((X.μ.map (restrictLabels v)).prod (Y.μ.map (restrictLabels v))).map (mixFields t) := by
  rw [Measure.map_prod_map _ _ (measurable_restrictLabels _) (measurable_restrictLabels _),
    Measure.map_map (measurable_restrictLabels _) (measurable_mixFields _),
    Measure.map_map (measurable_mixFields _)
      ((measurable_restrictLabels _).prodMap (measurable_restrictLabels _))]
  rfl

def warm (t : ℝ) : Process D where
  μ := (X.μ.prod Y.μ).map (mixFields t)
  prob := Measure.isProbabilityMeasure_map (measurable_mixFields t).aemeasurable
  invariant e he := by
    rw [X.restrict_mix, X.invariant e he, Y.invariant e he]

theorem warm_star {x a} (hx : D.ty x = a) (t : ℝ) :
    (X.warm Y t).starLaw hx =
      scaleLaw (hotLaw (X.starLaw hx) (Y.starLaw hx) t) (Real.sqrt (1+t))⁻¹ := by
  have e (U W : Measure (Labels (B.deg a))) [IsProbabilityMeasure U] [IsProbabilityMeasure W] :
      hotLaw U W t = (U.prod W).map (fun p => p.1 + Real.sqrt t • p.2) := by
    have hm := Measure.map_prod_map U W measurable_id
      (show Measurable (fun x => Real.sqrt t • x) by fun_prop)
    rw [Measure.map_id] at hm
    rw [hotLaw, Measure.conv, hm, Measure.map_map measurable_add (by fun_prop)]
    rfl
  rw [scaleLaw, e, Measure.map_map (measurable_const_smul _) (by fun_prop)]
  exact X.restrict_mix Y (D.site hx) t

def D₀ (E : Expanding B) (F : Frames B l) (t : ℝ) :=
  (X.warm Y t).delta E F - Y.delta E F

namespace SolutionL2
variable {X Y} (H : X.SolutionL2 l) (E : Expanding B) (F : Frames B l)
include H

variable (U : D.StarKernel C K) (N : Y.Eigen K) (G' : Y.Gaussian)
include U N G'

theorem warm_laws (t : ℝ) :
    (X.warm Y t).stars E = (X.stars E).normalized C F (H.solves E) t := by
  apply RawFamily.ext
  intro a
  rw [RawFamily.normalized_law, ← Y.wave_stars E F U N G']
  exact X.warm_star Y (D.root_type E a) t

theorem gap : X.D₀ Y E F = (X.stars E).D₀ C F (H.solves E) := by
  funext t
  rw [D₀, delta, delta, H.warm_laws E F U N G', Y.wave_stars E F U N G']
  rfl

end SolutionL2
end Process
end GaussianWave

end

/-!
# Lemmas 5.3 and 5.4 on the product probability space

The field X only satisfies the equation and finite second moments.
Heating uses an independent copy of a Gaussian eigenvector process Y.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal MatrixOrder

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
    {l : ℝ} {C : Boundary B l} {K : V → V → ℝ} {X Y : Process D}

def Process.AllPlanes (X : Process D) (C : Boundary B l) (F : Frames B l) : Prop :=
  ∀ x : V, ∃ f : Vec (B.deg (D.ty x)) → ℝ,
    X.standardized C F x = volume.withDensity (fun z => ENNReal.ofReal (f z)) ∧
    (∀ z, 0 < f z) ∧ ContDiff ℝ 2 f ∧
    ∀ i, ∃ g, Factors (((C.system F).star (D.ty x)).J i) f g

theorem Process.AllPlanes.branches {F : Frames B l} (A : X.AllPlanes C F) :
    X.PlaneDensities C F := fun x _ => A x

theorem Process.AllPlanes.independent {F : Frames B l} (A : X.AllPlanes C F) (x : V)
    (i : Fin (B.deg (D.ty x))) :
    let J := ((C.system F).star (D.ty x)).J i
    IndepFun (planePart J) (residualPart J) (X.standardized C F x) := by
  haveI : IsProbabilityMeasure (X.standardized C F x) :=
    Measure.isProbabilityMeasure_map (continuous_applyMatrix _).measurable.aemeasurable
  obtain ⟨f,hf,hp,hc,hfac⟩ := A x
  obtain ⟨s,hs⟩ := (density_of_c2 hf hp hc).2
  exact (hfac i).choose_spec.independent (((C.system F).star (D.ty x)).coisometry i) hs

namespace Process.SolutionL2
variable (H : X.SolutionL2 l) (E : Expanding B) (F : Frames B l)
    (U : D.StarKernel C K) (N : Y.Eigen K) (G : Y.Gaussian)

def snapshot (C : Boundary B l) (t : ℝ) :=
  ((X.stars E).profile C F (H.solves E) (H.finite E)).atTime t

include H U N G

theorem heating {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 * (X.D₀ Y E F b - X.D₀ Y E F a) =
      (∫ t in Ioc a b, (H.snapshot E F C t).fisher) ∧
    (∫ t in Ioc a b, (H.snapshot E F C t).fisher) =
      (∫ t in Ioc a b, (H.snapshot E F C t).squares) ∧
    0 ≤ (∫ t in Ioc a b, (H.snapshot E F C t).squares) := by
  simp_rw [H.gap E F U N G, Snapshot.squares_eq]
  exact (X.stars E).heating C F (H.solves E) (H.finite E) ha hab

theorem standardized_heat (t : ℝ) (x : V) :
    (X.warm Y t).standardized C F x =
      (((X.stars E).coordinates C F (H.solves E)).normalized t).μ (D.ty x) := by
  rw [standardized, (X.warm Y t).star_eq E, H.warm_laws E F U N G, RawFamily.normalized,
    RawFamily.whiten_realize]

theorem equality (he : X.D₀ Y E F 1 = X.D₀ Y E F 2) :
    ∃ t ∈ Ioc (1:ℝ) 2, (X.warm Y t).AllPlanes C F := by
  rw [H.gap E F U N G, (X.stars E).D₀_eq C F (H.solves E) (H.finite E) zero_lt_one,
    (X.stars E).D₀_eq C F (H.solves E) (H.finite E) (by norm_num : (0:ℝ) < 2)] at he
  let S := (X.stars E).coordinates C F (H.solves E)
  have m : S.FiniteSecond := (X.stars E).coordinates_second C F (H.solves E) (H.finite E)
  obtain ⟨t,ht,hf⟩ := S.common_factors m he
  have ht' := zero_lt_one.trans ht.1
  have hc : 0 < Real.sqrt (1+t) := by positivity
  refine ⟨t,ht,?_⟩
  intro x
  let a := D.ty x
  have s := (positive_heat (S.μ a) (StarLaws.wave_spherical (C.system F) a) ht').scale hc
  rw [H.standardized_heat E F U N G]
  refine ⟨_,s.law,s.positive,?_,fun i => ⟨_, hf a i⟩⟩
  exact contDiff_const.mul ((density_smooth (S.μ a) ht').comp
    (contDiff_const.smul contDiff_id))

end Process.SolutionL2

/-- Lemma 5.3 including both endpoints and normalized star finiteness.
The low-noise conclusion needs only finite initial star entropies here. -/
theorem lemma_5_3 (E : Expanding B) (h : D.IsRegular l) (F : Frames B l)
    (H : X.SolutionL2 l) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian) :
    let P := H.snapshot E F (h.2.data.boundary E)
    (∀ a b : ℝ, 0 < a → a < b →
      2 * (X.D₀ Y E F b - X.D₀ Y E F a) = (∫ t in Ioc a b, (P t).fisher) ∧
      (∫ t in Ioc a b, (P t).fisher) = (∫ t in Ioc a b, (P t).squares) ∧
      0 ≤ (∫ t in Ioc a b, (P t).squares)) ∧
    Tendsto (X.D₀ Y E F) atTop (𝓝 0) ∧
    (∀ t, 0 < t → (X.warm Y t).FiniteStars F ∧ X.D₀ Y E F t ≤ 0) ∧
    (X.FiniteStars F → Tendsto (X.D₀ Y E F) (𝓝[>] 0) (𝓝 (X.delta E F - Y.delta E F))) := by
  let C := h.2.data.boundary E
  have U : D.StarKernel C (D.covariance l) := h.star_kernel E
  refine ⟨fun _ _ => H.heating E F U N G, ?_, ?_, ?_⟩
  · rw [H.gap E F U N G]
    exact (X.stars E).high C F (H.solves E) (H.finite E)
  · intro t ht
    rw [(X.warm Y t).finite_iff E F, H.warm_laws E F U N G, H.gap E F U N G]
    exact ⟨(X.stars E).normalized_finite C F (H.solves E) (H.finite E) ht,
      (X.stars E).nonpos C F (H.solves E) (H.finite E) ht⟩
  · intro k
    rw [H.gap E F U N G, Process.delta, Process.delta, Y.wave_stars E F U N G]
    exact (X.stars E).low C F (H.solves E) (H.finite E) ((X.finite_iff E F).mp k)

/-- Lemma 5.4. Endpoint equality already gives a common time in (1,2]. -/
theorem lemma_5_4 (E : Expanding B) (h : D.IsRegular l) (F : Frames B l)
    (H : X.SolutionL2 l) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
    (he : X.D₀ Y E F 1 = X.D₀ Y E F 2) :
    ∃ t ∈ Ioc (1:ℝ) 2, (X.warm Y t).AllPlanes (h.2.data.boundary E) F :=
  H.equality E F (h.star_kernel E) N G he

end GaussianWave

end

/-!
# The heated eigenvector process and transverse rigidity

Heating preserves all the prescribed moments of an eigenvector process,
including correlations of distant sites, by independence of the two
full input fields. Lemma 5.5 is also stated directly on a branching star.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal MatrixOrder
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
    {l : ℝ} {C : Boundary B l} {K : V → V → ℝ} {X Y : Process D}

theorem Process.Eigen.solution (E : Expanding B) (h : D.IsRegular l)
    (M : X.Eigen (D.covariance l)) : X.SolutionL2 l :=
  ⟨X.square E (h.star_kernel E) M, h.equation E X M⟩

theorem Process.Eigen.centered_solution (E : Expanding B) (h : D.IsRegular l)
    (M : X.Eigen (D.covariance l)) : X.CenteredSolution l :=
  ⟨M.centered, X.square E (h.star_kernel E) M, h.equation E X M⟩

theorem Process.warm_eigen (E : Expanding B) (h : D.IsRegular l)
    (M : X.Eigen (D.covariance l)) (N : Y.Eigen (D.covariance l)) {t : ℝ} (ht : 0 ≤ t) :
    (X.warm Y t).Eigen (D.covariance l) := by
  have u := X.square E (h.star_kernel E) M
  have v := Y.square E (h.star_kernel E) N
  have a (x : V) := (u x).integrable (by norm_num)
  have b (x : V) := (v x).integrable (by norm_num)
  have hm := (measurable_mixFields t).aemeasurable (μ := X.μ.prod Y.μ)
  constructor
  · intro x
    change (∫ z, z x ∂(X.μ.prod Y.μ).map (mixFields t)) = 0
    rw [integral_map hm (measurable_pi_apply _).aestronglyMeasurable]
    simp only [mixFields, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [integral_const_mul, integral_add ((a x).comp_fst _) (((b x).comp_snd _).const_mul _),
      integral_const_mul, integral_fun_fst (fun z : V → ℝ => z x),
      integral_fun_snd (fun z : V → ℝ => z x), M.centered, N.centered]
    simp
  intro x y
  change (∫ z, z x * z y ∂(X.μ.prod Y.μ).map (mixFields t)) = _
  rw [integral_map hm ((measurable_pi_apply x).mul (measurable_pi_apply y)).aestronglyMeasurable]
  let c := Real.sqrt t
  let d := (Real.sqrt (1+t))⁻¹
  have e (z : (V → ℝ) × (V → ℝ)) : mixFields t z x * mixFields t z y =
      d^2 * ((z.1 x * z.1 y + c * (z.1 x * z.2 y)) +
        (c * (z.1 y * z.2 x) + t * (z.2 x * z.2 y))) := by
    change d * (z.1 x + c * z.2 x) * (d * (z.1 y + c * z.2 y)) = _
    have hc : c^2 = t := Real.sq_sqrt ht
    linear_combination d^2 * z.2 x * z.2 y * hc
  have lhs : Integrable (fun z : (V → ℝ) × (V → ℝ) => z.1 x * z.1 y) (X.μ.prod Y.μ) :=
    ((u x).integrable_mul (u y)).comp_fst _
  have rhs : Integrable (fun z : (V → ℝ) × (V → ℝ) => z.2 x * z.2 y) (X.μ.prod Y.μ) :=
    ((v x).integrable_mul (v y)).comp_snd _
  have h₁ := ((a x).mul_prod (b y)).const_mul c
  have h₂ := ((a y).mul_prod (b x)).const_mul c
  have left : Integrable (fun z : (V → ℝ) × (V → ℝ) =>
      z.1 x * z.1 y + c * (z.1 x * z.2 y)) (X.μ.prod Y.μ) := lhs.add h₁
  have right : Integrable (fun z : (V → ℝ) × (V → ℝ) =>
      c * (z.1 y * z.2 x) + t * (z.2 x * z.2 y)) (X.μ.prod Y.μ) := h₂.add (rhs.const_mul t)
  simp_rw [e]
  rw [integral_const_mul, integral_add left right,
    integral_add lhs h₁, integral_add h₂ (rhs.const_mul t), integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_fun_fst (fun z : V → ℝ => z x * z y), integral_fun_snd (fun z : V → ℝ => z x * z y),
    integral_prod_mul (fun z : V → ℝ => z x) (fun z : V → ℝ => z y),
    integral_prod_mul (fun z : V → ℝ => z y) (fun z : V → ℝ => z x),
    M.centered, M.centered, M.kernel, N.kernel]
  simp only [d, inv_pow, Real.sq_sqrt (show 0 ≤ 1+t by positivity), zero_mul, mul_zero,
    zero_add, add_zero, measureReal_univ_eq_one, one_smul]
  field_simp

/-- Lemma 5.5. The Gaussian transverse statement is intrinsic, including
all projections of the orthogonal component, and its independence
from the root is independence of random vectors. -/
theorem lemma_5_5 (E : Expanding B) (F : Frames B l) (H : X.CenteredSolution l)
    (P : X.PlaneDensities C F) (x : V) (hx : 3 ≤ B.deg (D.ty x)) :
    let a := ((C.system F).star (D.ty x)).a
    let μ := X.standardized C F x
    ∃ r : ℝ≥0, BranchLaw a μ r ∧ IsGaussian (μ.map (perp a)) ∧
      (X.Eigen (D.kernel C) → r = 1) := by
  haveI : IsProbabilityMeasure (X.standardized C F x) :=
    Measure.isProbabilityMeasure_map (continuous_applyMatrix _).measurable.aemeasurable
  obtain ⟨f,hf,hp,hc,hfac⟩ := P x hx
  obtain ⟨hs,s,h⟩ := density_of_c2 hf hp hc
  have hm := (H.smooth E C F P).mean (D.ty x)
  rw [H.laws_eq E C F] at hm
  obtain ⟨r,L,A,Q⟩ := branching_star (S := (C.system F).star (D.ty x)) hx h hs hm hfac
  refine ⟨r,L,A, fun M => Q ?_⟩
  intro u
  have k := ((C.data (D.ty x)).matched (F (D.ty x))
    (X.star_cov E (D.kernel_star C) M (x := x) rfl)).var u
  rw [NNReal.coe_one, one_mul] at k
  exact k

end GaussianWave

end

/-!
# Hermitian bases and the real resolutions of Lemma 5.1

Use the Hilbert space norm on complex coordinates. The two columns at
an edge really span the complexification of the real label plane.
-/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal MatrixOrder InnerProductSpace ComplexConjugate

variable {d : ℕ}

abbrev CVec (d : ℕ) := EuclideanSpace ℂ (Fin d)
def complexLabel (v : Vec d) : CVec d := WithLp.toLp 2 (fun i => (v i:ℂ))
def columnU (a b : Vec d) (h : ℂ) : CVec d := WithLp.toLp 2 (cavityU a b h)

theorem column_inner (a b u v : Vec d) (h k : ℂ) :
    ⟪columnU a b h, columnU u v k⟫_ℂ = herm (cavityU a b h) (cavityU u v k) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem column_span (a b : Vec d) (h : ℂ) :
    columnU a b h ∈ Submodule.span ℂ {complexLabel a, complexLabel b} := by
  refine Submodule.mem_span_pair.mpr ⟨h/(Real.sqrt h.im:ℂ), (Real.sqrt h.im:ℂ)⁻¹, ?_⟩
  ext i
  change (h/(Real.sqrt h.im:ℂ)) * (a i:ℂ) + (Real.sqrt h.im:ℂ)⁻¹ * (b i:ℂ) =
    ((b i:ℂ) + h * (a i:ℂ))/(Real.sqrt h.im:ℂ)
  ring

namespace Star
variable (S : Star d)

def columns (i : Fin d) := columnU S.a (S.b i) (S.h i)
def pair (i : Fin d) : Fin 2 → CVec d := ![S.columns i, columnU (S.b i) S.a (S.k i)]

theorem columns_orthonormal : Orthonormal ℂ S.columns := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [columns, columns, column_inner]
  exact S.green.gram i j

theorem columns_span : Submodule.span ℂ (range S.columns) = ⊤ := by
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_span_eq_card S.columns_orthonormal.linearIndependent, finrank_top,
    finrank_euclideanSpace_fin, Fintype.card_fin]

def basis : OrthonormalBasis (Fin d) ℂ (CVec d) :=
  OrthonormalBasis.mk S.columns_orthonormal S.columns_span.ge

theorem basis_apply (i : Fin d) : S.basis i = S.columns i := by simp [basis]

theorem pair_orthonormal (i : Fin d) : Orthonormal ℂ (S.pair i) := by
  apply orthonormal_iff_ite.mpr
  intro j k
  fin_cases j <;> fin_cases k <;> simp [pair, columns, column_inner, (S.edge i).norm_one,
    (S.edge i).reverse.norm_one, (S.edge i).orthogonal, (S.edge i).reverse.orthogonal]

theorem pair_span (i : Fin d) :
    Submodule.span ℂ (range (S.pair i)) =
      Submodule.span ℂ {complexLabel S.a, complexLabel (S.b i)} := by
  classical
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact column_span _ _ _
    · rw [Set.pair_comm]
      exact column_span _ _ _
  · rw [finrank_span_eq_card (S.pair_orthonormal i).linearIndependent, Fintype.card_fin]
    apply le_trans (finrank_span_le_card _)
    simp only [Set.toFinset_insert, Set.toFinset_singleton]
    exact le_trans (Finset.card_insert_le _ _) (by simp)

theorem real_plane (i : Fin d) (s : Vec d) :
    ((S.J i)ᵀ * S.J i) *ᵥ s = s ↔ s ∈ Submodule.span ℝ {S.a, S.b i} := by
  constructor
  · intro h
    rw [J, ← (S.edge i).canonical_projection] at h
    rw [← h, add_mulVec]
    have hw (a b : Vec d) (k : ℂ) : weight a b k *ᵥ s ∈ Submodule.span ℝ {a,b} := by
      rw [weight, add_mulVec, smul_mulVec, smul_mulVec, rankOne_apply, rankOne_apply]
      apply Submodule.add_mem
      · apply Submodule.smul_mem
        apply Submodule.smul_mem
        exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    exact Submodule.add_mem _ (hw _ _ _) (by rw [Set.pair_comm]; exact hw _ _ _)
  · rintro h
    obtain ⟨p,q,h⟩ := Submodule.mem_span_pair.mp h
    rw [← h, ← mulVec_mulVec, mulVec_add, mulVec_smul, mulVec_smul, mulVec_add,
      mulVec_smul, mulVec_smul, J, (S.edge i).fixes_root, (S.edge i).fixes_leaf]

end Star

theorem lemma_5_1 (S : Star d) :
    Orthonormal ℂ S.columns ∧ Submodule.span ℂ (range S.columns) = ⊤ ∧
    (∑ i, S.Q i) = 1 ∧ ∀ i, Orthonormal ℂ (S.pair i) ∧
      Submodule.span ℂ (range (S.pair i)) =
        Submodule.span ℂ {complexLabel S.a, complexLabel (S.b i)} ∧
      (S.Q i).trace = 1 ∧ (S.Q i).PosSemidef ∧
      (∀ s ∈ Submodule.span ℝ {S.a, S.b i}, s ≠ 0 → 0 < energy (S.Q i) s) ∧
      (∀ s, S.a ⬝ᵥ s = 0 → S.b i ⬝ᵥ s = 0 → S.Q i *ᵥ s = 0) ∧
      S.Q i + weight (S.b i) S.a (S.k i) = (S.J i)ᵀ * S.J i ∧
      S.J i * S.Q i * (S.J i)ᵀ = S.q i ∧ (S.q i).PosDef := by
  refine ⟨S.columns_orthonormal, S.columns_span, S.green.sum_weights, fun i =>
    ⟨S.pair_orthonormal i, S.pair_span i, S.green.trace_one i, weight_psd _ _ (S.green.pos i),
      ?_, fun _ ha hb => weight_kills ha hb _, (S.edge i).canonical_projection,
      (S.edge i).compressed, S.q_posDef i⟩⟩
  intro s hs hn
  have h := (S.real_plane i s).mpr hs
  rw [Star.J, ← (S.edge i).canonical_projection] at h
  exact positive_on_plane (S.green.pos i) h hn

/-- Lemma 5.2 at arbitrary finite dimension, with the Fisher bound. -/
theorem lemma_5_2 {μ γ : Measure (Vec d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (H : SecondMoment μ) (N : Spherical γ 1) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let I := fun t => information (hotLaw μ γ t) (scoreAt μ t)
    IntegrableOn I (Ioc a b) ∧
      hotEntropy μ γ b - hotEntropy μ γ a = (∫ t in Ioc a b, I t) / 2 ∧
      (∀ t, 0 < t → I t ≤ d / t) := by
  obtain ⟨i,e⟩ := deBruijn H N a b ha hab
  exact ⟨i, by linarith, fun _ ht => information_bound μ N ht⟩

end GaussianWave

end

/-!
# Scale invariance and the role of the covariance normalization

The upper bound also holds for uncentered solutions. Multiplying
the Gaussian wave by two leaves Δ₀ unchanged and changes every
one-site law, so dropping the covariance hypothesis from the
unscaled equality criterion would be incorrect.
-/

noncomputable section
namespace GaussianWave.Process
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
  {l : ℝ} {C : Boundary B l} {c : ℝ} (X : Process D)

def dilate (c : ℝ) : Process D where
  μ := scaleLaw X.μ c
  prob := inferInstance
  invariant e he := by rw [X.restrict_scale, X.invariant e he]

theorem dilate_solution (H : X.SolutionL2 l) (c : ℝ) : (X.dilate c).SolutionL2 l where
  square x := by
    have h := (measurable_const_smul (α := V → ℝ) c).aemeasurable (μ := X.μ)
    exact (memLp_map_measure_iff (measurable_pi_apply x).aestronglyMeasurable h).mpr
      ((H.square x).const_mul c)
  equation := by
    haveI := D.countable
    apply ae_all_iff.mpr
    intro x
    have hm : MeasurableSet {z : V → ℝ | (∑ i, z (D.nbr x i)) = l * z x} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    apply (ae_map_iff (measurable_const_smul c).aemeasurable hm).mpr
    filter_upwards [H.equation] with z hz
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hz x]
    ring

theorem scale_invariance (E : Expanding B) (h : D.IsRegular l) (F : Frames B l)
    (H : X.SolutionL2 l) (k : X.FiniteStars F) (hc : c ≠ 0) :
    (X.dilate c).FiniteStars F ∧ (X.dilate c).delta E F = X.delta E F := by
  let C := h.2.data.boundary E
  let S := (X.stars E).coordinates C F (H.solves E)
  have m : S.FiniteSecond := (X.stars E).coordinates_second C F (H.solves E) (H.finite E)
  have f : ∀ a, FiniteEntropy (S.μ a) :=
    (X.stars E).coordinates_finite C F (H.solves E) ((X.finite_iff E F).mp k)
  have mf : (S.scale c).FiniteSecond := fun a => (m a).scale c
  have ff : ∀ a, FiniteEntropy ((S.scale c).μ a) := fun a => ((f a).scale hc).1
  have e : (X.dilate c).stars E = RawFamily.realize C F (S.scale c) := by
    apply RawFamily.ext
    intro a
    change (scaleLaw X.μ c).map (restrictLabels (D.site (D.root_type E a))) =
      (scaleLaw (S.μ a) c).map ((C.data a).A (F a)).mulVec
    rw [X.restrict_scale, scale_project, show (S.μ a).map ((C.data a).A (F a)).mulVec =
      (X.stars E).μ a from (C.data a).recover_solution _ (H.solves E a)]
    rfl
  rw [(X.dilate c).finite_iff E F, delta, delta, e]
  refine ⟨(RawFamily.finite_iff C F _).mpr ff, ?_⟩
  rw [← sub_left_inj (a := (RawFamily.wave C F).delta F), RawFamily.realize_gap C F _ mf ff,
    S.scale_delta m f hc]
  exact ((X.stars E).start_gap C F (H.solves E) (H.finite E) ((X.finite_iff E F).mp k)).symm

theorem unrestricted_upper (Y : Process D) (E : Expanding B) (h : D.IsRegular l)
    (F : Frames B l) (H : X.SolutionL2 l) (k : X.FiniteStars F)
    (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian) : X.delta E F ≤ Y.delta E F := by
  rw [delta, delta, Y.wave_stars E F (h.star_kernel E) N G]
  exact (X.stars E).unrestricted_upper _ F (H.solves E) (H.finite E) ((X.finite_iff E F).mp k)

theorem scale_control (E : Expanding B) (h : D.IsRegular l) (F : Frames B l)
    (M : X.Eigen (D.covariance l)) (G : X.Gaussian) :
    (X.dilate 2).SolutionL2 l ∧ (X.dilate 2).FiniteStars F ∧
    (X.dilate 2).delta E F = X.delta E F ∧
    (∀ x : V, (X.dilate 2).starLaw (x := x) rfl ≠ X.starLaw (x := x) rfl) := by
  have f := X.wave_finite E F (h.star_kernel E) M G
  obtain ⟨k,e⟩ := X.scale_invariance E h F (M.solution E h) f (by norm_num : (2:ℝ) ≠ 0)
  refine ⟨X.dilate_solution (M.solution E h) _, k, e, ?_⟩
  intro x he
  have t := congrArg (fun ρ : Measure (Labels (B.deg (D.ty x))) =>
    ∫ z, z none * z none ∂ρ) he
  dsimp only [starLaw] at t
  have hm : Measurable (fun z : Labels (B.deg (D.ty x)) => z none * z none) := by fun_prop
  rw [integral_map (measurable_restrictLabels _).aemeasurable hm.aestronglyMeasurable,
    integral_map (measurable_restrictLabels _).aemeasurable hm.aestronglyMeasurable] at t
  change (∫ z, z x * z x ∂scaleLaw X.μ 2) = (∫ z, z x * z x ∂X.μ) at t
  have hm' : Measurable (fun z : V → ℝ => z x * z x) := by fun_prop
  rw [scaleLaw, integral_map (measurable_const_smul (α := V → ℝ) (2:ℝ)).aemeasurable
    hm'.aestronglyMeasurable] at t
  simp only [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2:ℝ) _ 2, integral_const_mul,
    M.kernel] at t
  have hp := TypedTree.StarKernel.positive (h.star_kernel E) E x
  linarith

end GaussianWave.Process

end

/-!
# The unconjugated product in the regular-tree example

For a purely imaginary cavity ib and pure imaginary g, the two
outgoing complex labels have bilinear product expectation −2 b² Im g.
This tests the distinction between Hermitian and bilinear products.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology Complex
open scoped NNReal

variable {d : ℕ} {μ : Measure (Labels d)} {L : LocalGreen d 0}

def outgoingLabel (b : ℝ) (i : Fin d) (x : Labels d) : ℂ :=
  x (some i) + (b:ℂ) * I * x none

theorem unconjugated (M : CenteredCov μ L.K) {i j : Fin d} (hij : i ≠ j)
    {b : ℝ} (hi : L.h i = (b:ℂ)*I) (hj : L.h j = (b:ℂ)*I) (hg : L.g.re = 0) :
    (∫ x, outgoingLabel b i x * outgoingLabel b j x ∂μ) =
      -2 * (b:ℂ)^2 * (L.g.im : ℂ) := by
  let p (u v : Site d) := fun x : Labels d => ((x u * x v : ℝ) : ℂ)
  have hp (u v) : Integrable (p u v) μ := by
    have h : Integrable (fun x => x u * x v) μ := (M.square u).integrable_mul (M.square v)
    exact h.ofReal
  have ep (u v) : (∫ x, p u v x ∂μ) = (L.K u v : ℂ) := by
    unfold p
    rw [integral_complex_ofReal, M.pair]
  let a := (b:ℂ) * I
  have e (x : Labels d) : outgoingLabel b i x * outgoingLabel b j x =
      p (some i) (some j) x + a * (p none (some j) x + p none (some i) x) +
        a^2 * p none none x := by
    simp only [outgoingLabel, p, a, Complex.ofReal_mul]; ring
  have h₁ : Integrable (fun x => p none (some j) x + p none (some i) x) μ :=
    (hp _ _).add (hp _ _)
  have h₂ : Integrable (fun x => p (some i) (some j) x +
      a * (p none (some j) x + p none (some i) x)) μ :=
    (hp _ _).add (h₁.const_mul a)
  simp_rw [e]
  rw [integral_add h₂ ((hp none none).const_mul _),
    integral_add (hp _ _) (h₁.const_mul _), integral_const_mul, integral_const_mul,
    integral_add (hp _ _) (hp _ _), ep, ep, ep, ep, L.leaves, L.edge, L.edge, L.root,
    if_neg hij, hi, hj]
  simp [a, hg]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- In the regular-tree example c = √(degree−1) and v = c/degree. -/
theorem regular_weight (a b : Vec d) {c : ℝ} (hc : 0 < c) :
    let v := c / (c^2+1)
    let u := (Real.sqrt v)⁻¹ • a
    let w := (Real.sqrt v)⁻¹ • b
    weight a b ((c:ℂ)⁻¹ * I) =
      (c^2+1)⁻¹ • (vecMulVec u u + c^2 • vecMulVec w w) := by
  dsimp only
  have hv : 0 < c/(c^2+1) := by positivity
  have hs := Real.sq_sqrt hv.le
  have h : 0 < Real.sqrt (c/(c^2+1)) := Real.sqrt_pos.mpr hv
  ext i j
  rw [weight_apply, ← Complex.ofReal_inv]
  simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_mul, add_zero, inv_inv, Matrix.smul_apply, Matrix.add_apply,
    vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  rw [hs]
  field_simp
  ring

namespace Cubic
def data := (at_zero.2.data.boundary expanding).data ()

theorem cavity (i : Fin 3) : data.h i = ((Real.sqrt 2 / 2 : ℝ):ℂ) * I := by
  let x := (0:ℕ)
  let y := tree.nbr x i
  have ha : tree.graph.Adj x y := tree.nbr_adj _ _
  have e := tendsto_nhds_unique (at_zero.2.data.limit_h ha).1
    (Band.cavity_limit expanding ((Band.regular_band expanding).mp at_zero) ha)
  change (at_zero.2.data.boundary expanding).h (tree.ty x) (tree.ty y) = _
  rw [at_zero.2.data.boundary_h expanding ha, e]
  have hr : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8:ℝ) = 2^2*2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num [Band.root, Band.forward, B, hr]
  ring

theorem pure : data.g.re = 0 := by
  have e := data.diagonal
  have h (i : Fin (B.deg ())) : data.h i = ((Real.sqrt 2 / 2 : ℝ):ℂ) * I := cavity i
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  have t := congrArg Complex.im e
  norm_num [B] at t
  exact t

theorem root_variance : data.g.im = Real.sqrt 2 / 3 := by
  have h : tree.covariance 0 0 0 = data.K none none := at_zero.star_kernel expanding
    (x := 0) rfl none none
  rw [data.root, variance] at h
  exact h.symm

theorem product (X : Process tree) (M : X.Eigen (tree.covariance 0)) (x : ℕ)
    (i j : Fin 3) (h : i ≠ j) :
    (∫ z, outgoingLabel (Real.sqrt 2/2) i z * outgoingLabel (Real.sqrt 2/2) j z
      ∂X.starLaw (x := x) rfl) = -(Real.sqrt 2 : ℂ)/3 := by
  have m : CenteredCov (X.starLaw (x := x) rfl) data.K :=
    X.star_cov expanding (at_zero.star_kernel expanding) M rfl
  rw [unconjugated m h (cavity i) (cavity j) pure, root_variance]
  have hr : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  push_cast
  rw [div_pow, hr]
  ring

end Cubic
end GaussianWave

end

/-!
# Pointwise rigidity and strict monotonicity of the entropy comparison

For matched moments, vanishing Fisher defect even at one positive
time forces the original star laws to be those of the wave. Unlike
the initial entropy comparison this requires no initial densities.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal MatrixOrder
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
    {G : StarSystem B} {l t : ℝ} {C : Boundary B l} {X Y : Process D}

namespace StarLaws
variable (P : StarLaws G) (H : P.FiniteSecond)

theorem pointwise (ht : 0 < t) :
    HasDerivAt (fun s => 2 * (P.profile H).gap s) (P.heated t).fisher t := by
  let A := P.profile H
  have star (a : T) : HasDerivAt (fun s => 2 * A.starH a s) ((P.heated t).f a).starInfo t := by
    rw [P.heated_pos ht]
    exact deBruijn_point (H a) (wave_spherical G a) ht
  have edge (a : T) (i : Fin (B.deg a)) :
      HasDerivAt (fun s => 2 * A.edgeH a i s) (((P.heated t).f a).edgeInfo i) t := by
    rw [← P.heated_edge_info ht a i]
    exact deBruijn_point (P.edge_second H a i) (wave_edge G a i) ht
  have u (a : T) := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => edge a i)
  have w := HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => ((star a).sub ((u a).div_const 2)).const_mul (B.w a))
  apply w.congr_of_eventuallyEq
  filter_upwards with s
  change 2 * A.gap s = _
  rw [Heat.gap, contrast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.sub_apply, ← Finset.mul_sum]
  ring

theorem zero_implies_wave (E : Expanding B) (R : G.Regular l)
    (M : ∀ a, Matched (P.μ a) 1) (ht : 0 < t) (hz : (P.heated t).fisher = 0) :
    ∀ a, P.μ a = (wave G).μ a := by
  have m (a) : Matched ((P.heat (wave G) t).μ a) (hotScale t) :=
    (M a).hot (wave_spherical G a) t
  have s : (P.heat (wave G) t).Smooth := by
    refine ⟨fun a => (m a).centered, fun a => (m a).square, ?_⟩
    intro a _
    exact ⟨_, _, positive_heat (P.μ a) (wave_spherical G a) ht,
      density_log_smooth _ ht, fun i => ⟨_, (P.densities t ht).planes_of_zero hz a i⟩⟩
  have u := (P.heat (wave G) t).gaussian_stars_scaled (κ := hotScale t)
    E R s (fun a => (m a).var)
  exact fun a => hot_of_spherical (wave_spherical G a) (t := t) (u a)

theorem zero_iff_wave (E : Expanding B) (R : G.Regular l)
    (M : ∀ a, Matched (P.μ a) 1) (ht : 0 < t) :
    (P.heated t).fisher = 0 ↔ ∀ a, P.μ a = (wave G).μ a := by
  refine ⟨P.zero_implies_wave E R M ht, fun h => ?_⟩
  have m : P.FiniteSecond := fun a => (M a).quadratic
  have f (a) : FiniteEntropy (P.μ a) := by rw [h]; exact (wave_spherical G a).finite_entropy
  have b := P.low m f
  rw [P.delta_eq (wave G) h, sub_self] at b
  apply (P.pointwise m ht).unique
  apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  simp only [(P.profile m).saturated (P.high m) b hs, mul_zero]

theorem strict (E : Expanding B) (R : G.Regular l)
    (M : ∀ a, Matched (P.μ a) 1) (hne : ¬ ∀ a, P.μ a = (wave G).μ a) :
    StrictMonoOn (P.profile H).gap (Ioi 0) := by
  intro a ha b hb hab
  apply ((P.profile H).monotone ha hb hab.le).lt_of_ne
  intro he
  obtain ⟨t,h,hz⟩ := (P.profile H).global_db.common_time
    (fun t => (P.heated t).fisher_nonneg) ha hab he
  exact hne (P.zero_implies_wave E R M (lt_trans ha h.1) hz)

end StarLaws

namespace Process
variable (E : Expanding B) (h : D.IsRegular l) (F : Frames B l)
    (M : X.Eigen (D.covariance l)) (N : Y.Eigen (D.covariance l)) (G' : Y.Gaussian)

include N G' in
theorem actual_wave_iff (H : X.SolutionL2 l) :
    let C := h.2.data.boundary E
    let S := (X.stars E).coordinates C F (H.solves E)
    (∀ a, S.μ a = (StarLaws.wave (C.system F)).μ a) ↔ X.SameStars Y := by
  let C := h.2.data.boundary E
  let S := (X.stars E).coordinates C F (H.solves E)
  rw [X.same_iff Y E, Y.wave_stars E F (h.star_kernel E) N G']
  constructor
  · intro e a
    have r : RawFamily.realize C F S = X.stars E :=
      (X.stars E).coordinates_recover _ _ _
    rw [← r]
    exact congrArg (Measure.map ((C.data a).A (F a)).mulVec) (e a)
  · intro e a
    change ((X.stars E).μ a).map ((C.data a).whiten (F a)).mulVec = _
    rw [e]
    exact RawFamily.whiten_realize C F _ _

include N G' in
theorem gap_derivative (H : X.SolutionL2 l) (ht : 0 < t) :
    HasDerivAt (fun s => 2 * X.D₀ Y E F s)
      (H.snapshot E F (h.2.data.boundary E) t).squares t := by
  let C := h.2.data.boundary E
  let S := (X.stars E).coordinates C F (H.solves E)
  have m : S.FiniteSecond := (X.stars E).coordinates_second _ _ _ (H.finite E)
  rw [Snapshot.squares_eq, ← Snapshot.fisher_eq_defect, H.gap E F (h.star_kernel E) N G']
  apply (S.pointwise m ht).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [(X.stars E).D₀_eq C F (H.solves E) (H.finite E) hs]
  rfl

include M N G' in
theorem single_time_rigidity (ht : 0 < t) :
    ((M.solution E h).snapshot E F (h.2.data.boundary E) t).squares = 0 ↔ X.SameStars Y := by
  let C := h.2.data.boundary E
  let H := M.solution E h
  let S := (X.stars E).coordinates C F (H.solves E)
  have m : ∀ a, Matched (S.μ a) 1 :=
    (X.stars E).matched C F (X.star_eigen E (h.star_kernel E) M)
  rw [Snapshot.squares_eq, ← Snapshot.fisher_eq_defect]
  exact (S.zero_iff_wave E (C.regular F) m ht).trans (actual_wave_iff E h F N G' H)

include M N G' in
theorem strict_heating (hne : ¬X.SameStars Y) :
    StrictMonoOn (X.D₀ Y E F) (Ioi 0) ∧
      ∀ t, 0 < t → X.D₀ Y E F t < 0 ∧
        0 < ((M.solution E h).snapshot E F (h.2.data.boundary E) t).squares := by
  let C := h.2.data.boundary E
  let H := M.solution E h
  let S := (X.stars E).coordinates C F (H.solves E)
  have m : ∀ a, Matched (S.μ a) 1 :=
    (X.stars E).matched C F (X.star_eigen E (h.star_kernel E) M)
  have s : S.FiniteSecond := (X.stars E).coordinates_second _ _ _ (H.finite E)
  have g := S.strict s E (C.regular F) m (mt (actual_wave_iff E h F N G' H).mp hne)
  have st : StrictMonoOn (X.D₀ Y E F) (Ioi 0) := by
    intro a ha b hb hab
    rw [H.gap E F (h.star_kernel E) N G', (X.stars E).D₀_eq C F (H.solves E) (H.finite E) ha,
      (X.stars E).D₀_eq C F (H.solves E) (H.finite E) hb]
    exact g ha hb hab
  refine ⟨st, fun t ht => ⟨?_,?_⟩⟩
  · have hu : 0 < t+1 := by linarith
    exact (st ht hu (by linarith)).trans_le
      ((lemma_5_3 E h F H N G').2.2.1 _ hu).2
  · refine lt_of_le_of_ne ?_ (fun e => hne ((single_time_rigidity E h F M N G' ht).mp e.symm))
    rw [Snapshot.squares_eq, ← Snapshot.fisher_eq_defect]
    exact Snapshot.fisher_nonneg _

theorem gap_zero (X Y : Process D) :
    X.D₀ Y E F 0 = X.delta E F - Y.delta E F := by
  have eq : mixFields (V := V) 0 = Prod.fst := by
    funext z
    simp [mixFields]
  have hw : X.warm Y 0 = X := by
    have e : (X.warm Y 0).μ = X.μ := by
      change (X.μ.prod Y.μ).map (mixFields (V := V) 0) = _
      rw [eq, measurePreserving_fst.map_eq]
    generalize X.warm Y 0 = Z at *
    cases X
    cases Z
    congr
  rw [D₀, hw]

include N G' in
/-- The entire entropy deficit is the integral of the squared score
residual on positive times. The input may have unmatched moments. -/
theorem deficit_integral (H : X.SolutionL2 l) (k : X.FiniteStars F) :
    let I := fun t => (H.snapshot E F (h.2.data.boundary E) t).squares
    IntegrableOn I (Ioi 0) ∧
      2 * (Y.delta E F - X.delta E F) = ∫ t in Ioi 0, I t := by
  let I := fun t => (H.snapshot E F (h.2.data.boundary E) t).squares
  let g := fun t => 2 * X.D₀ Y E F t
  have d : ∀ t ∈ Ioi (0:ℝ), HasDerivAt g (I t) t :=
    fun _ ht => gap_derivative E h F N G' H ht
  have hn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ I t := by
    intro t _
    unfold I
    rw [Snapshot.squares_eq, ← Snapshot.fisher_eq_defect]
    exact Snapshot.fisher_nonneg _
  have m := lemma_5_3 E h F H N G'
  have hInf : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero] using m.2.1.const_mul 2
  have h₀ : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    change Tendsto g (𝓝[>] 0) (𝓝 (2 * X.D₀ Y E F 0))
    rw [gap_zero]
    exact (m.2.2.2 k).const_mul 2
  refine ⟨integrableOn_Ioi_deriv_of_nonneg h₀ d hn hInf, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg h₀ d hn hInf]
  dsimp only [g]
  rw [gap_zero]
  ring

include h M N G' in
/-- A second route to Section 5's conclusion. Use strict heating and
the low-noise endpoint, with no appeal to a star maximization theorem. -/
theorem comparison_by_scores (k : X.FiniteStars F) :
    X.delta E F ≤ Y.delta E F ∧ (X.delta E F = Y.delta E F ↔ X.SameStars Y) := by
  by_cases he : X.SameStars Y
  · have e := (X.same_iff Y E).mp he
    have p : X.stars E = Y.stars E := RawFamily.ext e
    have eq : X.delta E F = Y.delta E F := by rw [delta,delta,p]
    exact ⟨eq.le, fun _ => he, fun _ => eq⟩
  obtain ⟨st,neg⟩ := strict_heating E h F M N G' he
  have lim := (lemma_5_3 E h F (M.solution E h) N G').2.2.2 k
  have e : X.delta E F - Y.delta E F ≤ X.D₀ Y E F 1 := by
    apply le_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht ht'
    exact (st ht (show (1:ℝ) ∈ Ioi 0 by simp) ht').le
  have s := sub_neg.mp (e.trans_lt (neg 1 zero_lt_one).1)
  exact ⟨s.le, fun h => (s.ne h).elim, fun h => (he h).elim⟩

end Process
end GaussianWave

end
