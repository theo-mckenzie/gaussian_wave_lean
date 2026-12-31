import GaussianWave.RegularEnergy

/-!
# Transfer on an actual path between two branching vertices

With vertices numbered 0 through n+1, the coefficient `pathCoeff l n`
is the paper's c_(n−1), including c_(−1) = 0. Only the listed vertex
values are used. Nonbacktracking suffices since the graph is a tree.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
    {l : ℝ} {v : ℕ → V} {n : ℕ}

def pathCoeff (l : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => l * pathCoeff l (n+1) - pathCoeff l n

namespace TypedTree
structure Corridor (D : TypedTree B V) (v : ℕ → V) (n : ℕ) : Prop where
  edges : ∀ i ≤ n, D.graph.Adj (v i) (v (i+1))
  internal : ∀ i < n, B.deg (D.ty (v (i+1))) = 2
  forward : ∀ i < n, v (i+2) ≠ v i

namespace Corridor
variable (P : D.Corridor v n)

theorem shorten (P : D.Corridor v (n+1)) : D.Corridor v n :=
  ⟨fun i hi => P.edges i (by omega), fun i hi => P.internal i (by omega),
    fun i hi => P.forward i (by omega)⟩

include P

theorem chain (l : ℝ) :
    ∃ (i : Fin (B.deg (D.ty (v 0)))) (j : Fin (B.deg (D.ty (v (n+1))))),
      D.nbr (v 0) i = v 1 ∧ D.nbr (v (n+1)) j = v n ∧
      Chain B l (D.ty (v 0)) i (D.ty (v (n+1))) j (-(pathCoeff l n)) (pathCoeff l (n+1)) := by
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := D.nbr_onto (P.edges 0 le_rfl)
    obtain ⟨j,hj⟩ := D.nbr_onto (P.edges 0 le_rfl).symm
    refine ⟨i,j,hi,hj,?_⟩
    rw [pathCoeff, pathCoeff, neg_zero]
    exact .start ((D.nbr_ty _ _).symm.trans (congrArg D.ty hi))
      ((D.nbr_ty _ _).symm.trans (congrArg D.ty hj))
  | succ n ih =>
    obtain ⟨i,j,hi,hj,C⟩ := ih P.shorten
    obtain ⟨m,hm⟩ := D.nbr_onto (P.edges (n+1) le_rfl)
    obtain ⟨k,hk⟩ := D.nbr_onto (P.edges (n+1) le_rfl).symm
    have hn : m ≠ j := fun e => P.forward n (by omega)
      (hm.symm.trans ((congrArg (D.nbr _) e).trans hj))
    refine ⟨i,k,hi,hk,?_⟩
    rw [pathCoeff.eq_3 l n, sub_eq_neg_add]
    exact C.extend (P.internal n (by omega)) m hn
      ((D.nbr_ty _ _).symm.trans (congrArg D.ty hm))
      ((D.nbr_ty _ _).symm.trans (congrArg D.ty hk))

theorem step {z : V → ℝ} (h : ∀ x, (∑ i, z (D.nbr x i)) = l * z x) (i : ℕ) (hi : i < n) :
    z (v (i+2)) = l * z (v (i+1)) - z (v i) := by
  obtain ⟨u,hu⟩ := D.nbr_onto (P.edges i (by omega)).symm
  obtain ⟨w,hw⟩ := D.nbr_onto (P.edges (i+1) (by omega))
  have hn : w ≠ u := fun e => P.forward i hi (hw.symm.trans ((congrArg (D.nbr _) e).trans hu))
  have eq := h (v (i+1))
  rw [← Finset.add_sum_erase _ (fun a => z (D.nbr (v (i+1)) a)) (Finset.mem_univ u),
    erase_two (P.internal i hi) hn, Finset.sum_singleton, hu, hw] at eq
  linarith

theorem nextstar {z : V → ℝ} (h : ∀ x, (∑ i, z (D.nbr x i)) = l * z x) :
    z (v (n+1)) = -(pathCoeff l n) * z (v 0) + pathCoeff l (n+1) * z (v 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pathCoeff]
  | one => rw [P.step h 0 (by decide)]; simp [pathCoeff]; ring
  | more n ih ih' =>
    rw [P.step h (n+1) (by omega), ih' P.shorten, ih P.shorten.shorten,
      pathCoeff.eq_3 l (n+1), pathCoeff.eq_3 l n]
    ring

end Corridor

theorem kernel_solution (D : TypedTree B V) (C : Boundary B l) (x y : V) :
    (∑ i, D.kernel C x (D.nbr y i)) = l * D.kernel C x y := by
  classical
  have h := congrArg Complex.im (D.green_source C y x)
  simp only [Complex.sub_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_mul, add_zero, apply_ite Complex.im, Complex.one_im,
    Complex.zero_im, ite_self, sub_eq_zero] at h
  simp_rw [D.kernel_symm C x]
  exact h

theorem Corridor.endpoints (P : D.Corridor v n) (C : Boundary B l) (F : Frames B l)
    (i : Fin (B.deg (D.ty (v 0)))) (hi : D.nbr (v 0) i = v 1) :
    let S := (C.system F).star (D.ty (v 0))
    D.kernel C (v 0) (v (n+1)) =
      S.a ⬝ᵥ combine (-(pathCoeff l n)) (pathCoeff l (n+1)) S.a (S.b i) := by
  let S := (C.system F).star (D.ty (v 0))
  have hr : D.kernel C (v 0) (v 0) = S.a ⬝ᵥ S.a :=
    (D.kernel_star C (x := v 0) rfl none none).trans
      ((C.data _).root.trans S.green.root.symm)
  have he : D.kernel C (v 0) (v 1) = S.a ⬝ᵥ S.b i := by
    rw [← hi]
    exact (D.kernel_star C (x := v 0) rfl none (some i)).trans
      (((C.data _).edge i).trans (S.green.edge i).symm)
  rw [P.nextstar (D.kernel_solution C (v 0)), hr, he]
  simp only [S, combine, dotProduct_add, dotProduct_smul, smul_eq_mul]

end TypedTree
end GaussianWave

end

/-!
# Square-integrable solutions and the plane factorizations in Lemma 5.6

Here no covariance matching or initial entropy assumption is made.
Only C² positive densities at branching stars are required, and their
continuous scores are constructed by differentiation.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
    {l : ℝ} {d : ℕ}

theorem density_of_c2 {μ : Measure (Vec d)} {f : Vec d → ℝ}
    (law : μ = volume.withDensity fun x => ENNReal.ofReal (f x)) (pos : ∀ x, 0 < f x)
    (smooth : ContDiff ℝ 2 f) : SmoothLog f ∧ ∃ s, PositiveDensity μ f s := by
  have hs : SmoothLog f := smooth.log (fun x => (pos x).ne')
  let g := fun x => Real.log (f x)
  let s := fun x i => fderiv ℝ g x (Pi.single i 1)
  refine ⟨hs, s, law, pos, smooth.continuous, ?_, ?_⟩
  · exact continuous_pi fun i =>
      (hs.fderiv_right (m := 1) (by norm_num)).continuous.clm_apply continuous_const
  intro x v t
  have h := HasFDerivAt.comp_hasDerivAt (l := g) (f := fun r : ℝ => x + r • v)
    t ((hs.differentiable (by norm_num)) _).hasFDerivAt (affine_line x v t)
  let L := fderiv ℝ g (x + t • v)
  have he : s (x + t • v) ⬝ᵥ v = L v := by
    have e : ∑ i, v i • (Pi.single i (1:ℝ) : Vec d) = v := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      _ = ∑ i, L (v i • (Pi.single i (1:ℝ) : Vec d)) := by
        simp only [dotProduct, s, map_smul, smul_eq_mul, L, mul_comm]
      _ = L v := by rw [← map_sum, e]
  rw [he]
  exact h

namespace Process
variable (X : Process D)

structure SolutionL2 (l : ℝ) : Prop where
  square : ∀ x, MemLp (fun z => z x) 2 X.μ
  equation : ∀ᵐ z ∂X.μ, ∀ x, (∑ i, z (D.nbr x i)) = l * z x

namespace SolutionL2
variable {X} (H : X.SolutionL2 l) (E : Expanding B)
include H

theorem solves : (X.stars E).Solves l := by
  have h {x a} (hx : D.ty x = a) : ∀ᵐ z ∂X.starLaw hx, Solution l z := by
    subst a
    have hm : MeasurableSet {z : Labels (B.deg (D.ty x)) | Solution l z} := by
      unfold Solution
      exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
    rw [starLaw, ae_map_iff (measurable_restrictLabels _).aemeasurable hm]
    filter_upwards [H.equation] with z hz
    exact hz x
  exact fun a => h (D.root_type E a)

theorem finite : (X.stars E).FiniteSecond := by
  intro a i
  exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
    (measurable_restrictLabels (D.site (D.root_type E a))).aemeasurable).mpr (H.square _)

end SolutionL2

structure CenteredSolution (l : ℝ) : Prop where
  centered : ∀ x, (∫ z, z x ∂X.μ) = 0
  square : ∀ x, MemLp (fun z => z x) 2 X.μ
  equation : ∀ᵐ z ∂X.μ, ∀ x, (∑ i, z (D.nbr x i)) = l * z x

theorem CenteredSolution.toL2 {Z : Process D} (H : Z.CenteredSolution l) :
    Z.SolutionL2 l := ⟨H.square,H.equation⟩

def secondKernel (x y : V) := ∫ z, z x * z y ∂X.μ

def standardized (C : Boundary B l) (F : Frames B l) (x : V) :=
  (X.starLaw (x := x) rfl).map ((C.data (D.ty x)).whiten (F (D.ty x))).mulVec

def PlaneDensities (C : Boundary B l) (F : Frames B l) : Prop :=
  ∀ x : V, 3 ≤ B.deg (D.ty x) →
    ∃ f : Vec (B.deg (D.ty x)) → ℝ,
      X.standardized C F x = volume.withDensity (fun z => ENNReal.ofReal (f z)) ∧
      (∀ z, 0 < f z) ∧ ContDiff ℝ 2 f ∧
      ∀ i, ∃ g, Factors (((C.system F).star (D.ty x)).J i) f g

namespace CenteredSolution
variable {X} (H : X.CenteredSolution l) (E : Expanding B) (C : Boundary B l) (F : Frames B l)
include H

theorem solves : (X.stars E).Solves l := H.toL2.solves E

theorem moments (x : V) : CenteredCov (X.starLaw (x := x) rfl)
    (Matrix.of fun i j => X.secondKernel (D.site (x := x) rfl i) (D.site (x := x) rfl j)) := by
  let v := D.site (x := x) rfl
  have hm := (measurable_restrictLabels v).aemeasurable (μ := X.μ)
  unfold starLaw
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hm).mpr (H.square _)
  · rw [integral_map hm (measurable_pi_apply i).aestronglyMeasurable]
    exact H.centered _
  · rw [integral_map hm ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
    rfl

def laws := (X.stars E).coordinates C F (H.solves E)

theorem laws_eq (x : V) : (H.laws E C F).μ (D.ty x) = X.standardized C F x := by
  rw [standardized, X.star_eq E]
  rfl

theorem smooth (P : X.PlaneDensities C F) : (H.laws E C F).Smooth := by
  constructor
  · intro a
    obtain ⟨x,rfl⟩ := D.types_onto E a
    rw [H.laws_eq E C F]
    have h := (H.moments x).map ((C.data (D.ty x)).whiten (F _))
    haveI := Measure.isFiniteMeasure_map (μ := X.starLaw (x := x) rfl)
      (f := ((C.data (D.ty x)).whiten (F _)).mulVec)
    exact ⟨fun v => (h.linear_square v).integrable (by norm_num), h.linear_mean⟩
  · intro a v
    obtain ⟨x,rfl⟩ := D.types_onto E a
    rw [H.laws_eq E C F]
    exact ((H.moments x).map _).linear_square _
  · intro a ha
    obtain ⟨x,rfl⟩ := D.types_onto E a
    obtain ⟨f,hf,hp,hc,fac⟩ := P x ha
    obtain ⟨hs,s,h⟩ := density_of_c2 hf hp hc
    rw [H.laws_eq E C F]
    exact ⟨f,s,h,hs,fac⟩

end CenteredSolution
end Process
end GaussianWave

end

/-!
# Common covariance scale on a typed tree

The two endpoint conditions below determine a single positive scale
for all star covariances. Lemma 5.6 itself only asserts Gaussianity.
Its proof without type invariance is in UnrestrictedStars.lean.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
  {l : ℝ} {d : ℕ} {r : ℝ≥0} {μ : Measure (Vec d)}

theorem Matched.polarize (M : Matched μ r) (v w : Vec d) :
    (∫ z, label v z * label w z ∂μ) = (r:ℝ) * (v ⬝ᵥ w) := by
  have h (u : Vec d) : (∫ z, label u z ^ 2 ∂μ) = (r:ℝ) * (u ⬝ᵥ u) := by
    rw [← variance_of_integral_eq_zero (continuous_label u).measurable.aemeasurable
      (M.centered.mean u), M.var]
  have p := h (v+w)
  have q : Integrable (fun z => label v z * label w z) μ :=
    (M.square v).integrable_mul (M.square w)
  have e (z : Vec d) : label (v+w) z ^ 2 =
      label v z ^ 2 + label w z ^ 2 + 2 * (label v z * label w z) := by
    rw [label, add_dotProduct, label, label]; ring
  simp_rw [e] at p
  have hv := (M.square v).integrable_sq
  have hw := (M.square w).integrable_sq
  have hi : Integrable (fun z => label v z ^ 2 + label w z ^ 2) μ := hv.add hw
  rw [integral_add hi (q.const_mul _), integral_add hv hw, integral_const_mul,
    h, h, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm w v] at p
  linarith

theorem Spherical.raw [IsProbabilityMeasure μ] (h : Spherical μ r)
    (C : LocalGreen d l) (F : Frame d l) :
    IsGaussian (μ.map (C.A F).mulVec) ∧
      CenteredCov (μ.map (C.A F).mulVec) ((r:ℝ) • C.K) := by
  haveI := h.gaussian
  refine ⟨isGaussian_map (μ := μ) (LinearMap.toContinuousLinearMap (C.A F).mulVecLin), ?_⟩
  have M := h.matched
  have hm := (continuous_applyMatrix (C.A F)).measurable.aemeasurable (μ := μ)
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hm).mpr
      (M.square (C.A F i))
  · rw [integral_map hm (measurable_pi_apply i).aestronglyMeasurable]
    exact M.centered.mean _
  · rw [integral_map hm ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable,
      Matrix.smul_apply, smul_eq_mul, ← C.gram_rows F]
    exact M.polarize _ _

namespace Process.CenteredSolution
variable {X : Process D} (H : X.CenteredSolution l) (E : Expanding B) (C : Boundary B l)
    (F : Frames B l) {v : ℕ → V} {n : ℕ}
include H

theorem recover (x : V) :
    ((H.laws E C F).μ (D.ty x)).map ((C.data (D.ty x)).A (F _)).mulVec =
      X.starLaw (x := x) rfl := by
  rw [X.star_eq E]
  exact congrArg (fun P : RawFamily B => P.μ (D.ty x))
    ((X.stars E).coordinates_recover C F (H.solves E))

theorem normalized_variance (x : V) :
    Var[label (unitLabel ((C.system F).star (D.ty x)).a); (H.laws E C F).μ (D.ty x)] =
      Var[fun z => z x; X.μ] / D.kernel C x x := by
  let S := (C.system F).star (D.ty x)
  let ν := (H.laws E C F).μ (D.ty x)
  have h : Var[label S.a; ν] = Var[fun z => z x; X.μ] := by
    have t := congrArg (fun ρ : Measure (Labels (B.deg (D.ty x))) =>
      Var[fun z => z none; ρ]) (H.recover E C F x)
    dsimp only [starLaw] at t
    rw [variance_map (measurable_pi_apply _).aemeasurable (continuous_applyMatrix _).measurable.aemeasurable,
      variance_map (measurable_pi_apply _).aemeasurable (measurable_restrictLabels _).aemeasurable] at t
    exact t
  have he : S.a ⬝ᵥ S.a = D.kernel C x x :=
    ((C.data _).gram_rows (F _) none none).trans (D.kernel_star C (x := x) rfl none none).symm
  have hp := TypedTree.StarKernel.positive (D.kernel_star C) E x
  have e : label (unitLabel S.a) = fun z => (Real.sqrt (D.kernel C x x))⁻¹ * label S.a z := by
    funext z
    rw [unitLabel, he, label, smul_dotProduct]
    rfl
  change Var[label (unitLabel S.a); ν] = _
  rw [e, variance_mul, inv_pow, Real.sq_sqrt hp.le, h, div_eq_inv_mul]

theorem from_spherical (s : ∀ a, Spherical ((H.laws E C F).μ a) r) (x : V) :
    IsGaussian (X.starLaw (x := x) rfl) ∧
      CenteredCov (X.starLaw (x := x) rfl) ((r:ℝ) • (C.data (D.ty x)).K) := by
  have h := (s (D.ty x)).raw (C.data _) (F _)
  rw [H.recover E C F] at h
  exact h

include E in
theorem two_branches (P : X.PlaneDensities C F) (L : D.Corridor v n)
    (start : 3 ≤ B.deg (D.ty (v 0))) (finish : 3 ≤ B.deg (D.ty (v (n+1))))
    (nonzero : pathCoeff l (n+1) ≠ 0)
    (endpoint : D.kernel C (v 0) (v (n+1)) ≠ 0 ∨
      (Var[fun z => z (v 0); X.μ] = D.kernel C (v 0) (v 0) ∧
       Var[fun z => z (v (n+1)); X.μ] = D.kernel C (v (n+1)) (v (n+1)))) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : V, IsGaussian (X.starLaw (x := x) rfl) ∧
      CenteredCov (X.starLaw (x := x) rfl) (r • (C.data (D.ty x)).K) := by
  obtain ⟨i,j,hi,_,c⟩ := L.chain l
  have h := (H.laws E C F).two_branches E (C.regular F) (H.smooth E C F P)
    start finish c nonzero
  rw [← L.endpoints C F i hi, H.normalized_variance, H.normalized_variance] at h
  have hp (x : V) := (TypedTree.StarKernel.positive (D.kernel_star C) E x).ne'
  obtain ⟨a,ha,g⟩ := h (endpoint.imp_right (fun m => by rw [m.1,m.2,div_self (hp _),div_self (hp _)]))
  exact ⟨a,ha,H.from_spherical E C F g⟩

end Process.CenteredSolution

variable {X : Process D} {v : ℕ → V} {n : ℕ}

/-- The restriction of the operator covariance to the star at x. -/
def TypedTree.starCovariance (D : TypedTree B V) (l : ℝ) (x : V) : RawCov (B.deg (D.ty x)) :=
  Matrix.of fun i j => D.covariance l (D.site (x := x) rfl i) (D.site (x := x) rfl j)

theorem TypedTree.IsRegular.star_covariance (h : D.IsRegular l) (E : Expanding B) (x : V) :
    D.starCovariance l x = ((h.2.data.boundary E).data (D.ty x)).K := by
  ext i j
  exact h.star_kernel E (x := x) rfl i j

/-- Common scale from nonzero endpoint wave covariance or prescribed endpoint variances. -/
theorem lemma_5_6 (E : Expanding B) (h : D.IsRegular l) (F : Frames B l)
    (H : X.CenteredSolution l) (P : X.PlaneDensities (h.2.data.boundary E) F)
    (L : D.Corridor v n) (start : 3 ≤ B.deg (D.ty (v 0)))
    (finish : 3 ≤ B.deg (D.ty (v (n+1)))) (nonzero : pathCoeff l (n+1) ≠ 0)
    (endpoint : D.covariance l (v 0) (v (n+1)) ≠ 0 ∨
      (Var[fun z => z (v 0); X.μ] = D.covariance l (v 0) (v 0) ∧
       Var[fun z => z (v (n+1)); X.μ] = D.covariance l (v (n+1)) (v (n+1)))) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : V, IsGaussian (X.starLaw (x := x) rfl) ∧
      CenteredCov (X.starLaw (x := x) rfl) (r • D.starCovariance l x) := by
  have e : D.covariance l = D.kernel (h.2.data.boundary E) := h.2.data.kernel_eq E
  rw [e] at endpoint
  simp_rw [h.star_covariance E]
  exact H.two_branches E _ F P L start finish nonzero endpoint

/-- Gaussianity under the prescribed moments. Only the branching stars
need the density and factorization hypotheses. -/
theorem lemma_5_7 (E : Expanding B) (h : D.IsRegular l) (F : Frames B l)
    (M : X.Eigen (D.covariance l)) (P : X.PlaneDensities (h.2.data.boundary E) F) :
    ∀ x : V, IsGaussian (X.starLaw (x := x) rfl) := by
  let C := h.2.data.boundary E
  have H : X.CenteredSolution l :=
    ⟨M.centered, X.square E (h.star_kernel E) M, h.equation E X M⟩
  have K : ∀ a, IdentityCov ((H.laws E C F).μ a) := by
    intro a u
    have e := ((X.stars E).matched C F (X.star_eigen E (h.star_kernel E) M) a).var u
    rw [NNReal.coe_one, one_mul] at e
    exact e
  have s := (H.laws E C F).gaussian_stars E (C.regular F) (H.smooth E C F P) K
  exact fun x => (H.from_spherical E C F s x).1

end GaussianWave

end
