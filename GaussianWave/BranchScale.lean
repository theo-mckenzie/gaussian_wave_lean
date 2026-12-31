import GaussianWave.HeatedComparison
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Exceptional energies for paths joining branching vertices

The polynomial at index n+1 is c_n of the paper. The rational obstruction
is tested away from its listed poles. We prove finiteness by evaluating at
one sufficiently large real energy, without a degree calculation.
-/

noncomputable section
namespace GaussianWave
open Polynomial

def pathPoly : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | n+2 => X * pathPoly (n+1) - pathPoly n

@[simp] theorem path_eval (l : ℝ) (n : ℕ) : (pathPoly n).eval l = pathCoeff l n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pathPoly,pathCoeff]
  | one => simp [pathPoly,pathCoeff]
  | more n a b => simp [pathPoly,pathCoeff,a,b]

theorem path_growth {l : ℝ} (h : 2 ≤ l) (n : ℕ) :
    0 ≤ pathCoeff l n ∧ pathCoeff l n < pathCoeff l (n+1) := by
  induction n with
  | zero => simp [pathCoeff]
  | succ n ih =>
    refine ⟨ih.1.trans ih.2.le,?_⟩
    rw [pathCoeff]
    nlinarith [ih.2,ih.1]

namespace Exclusions
variable {d : ℕ} (n : Fin d → ℕ)

def residual (l : ℝ) :=
  l - ∑ i, pathCoeff l (n i) / pathCoeff l (n i + 1)

def denom := ∏ i, pathPoly (n i+1)

def numer := X * denom n -
  ∑ i, pathPoly (n i) * ∏ j ∈ Finset.univ.erase i, pathPoly (n j+1)

theorem factor {l : ℝ} (h : ∀ i, pathCoeff l (n i+1) ≠ 0) :
    (numer n).eval l = residual n l * (denom n).eval l := by
  simp only [numer,residual,denom,eval_sub,eval_mul,eval_X,eval_finset_sum,eval_prod,path_eval,
    sub_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← mul_assoc,div_mul_cancel₀ _ (h i)]

def bad := {l | (∃ i, pathCoeff l (n i+1) = 0) ∨ residual n l = 0}

theorem finite : (bad n).Finite := by
  let t : ℝ := d + 2
  have q (i) := path_growth (l := t) (by unfold t; simp) (n i)
  have p (i) : 0 < pathCoeff t (n i+1) := (q i).1.trans_lt (q i).2
  have hd : 0 < (denom n).eval t := by
    simp only [denom,eval_prod,path_eval]
    exact Finset.prod_pos fun i _ => p i
  have a : (∑ i, pathCoeff t (n i) / pathCoeff t (n i+1)) ≤ d := by
    have b := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => ((div_lt_one (p i)).mpr (q i).2).le)
    simpa using b
  have hr : 0 < residual n t := by unfold residual; unfold t at *; linarith
  have hp : (numer n * denom n).eval t ≠ 0 := by
    rw [eval_mul,factor n (fun i => (p i).ne')]
    positivity
  have u : numer n * denom n ≠ 0 := by intro z; exact hp (by rw [z,eval_zero])
  apply ((numer n * denom n).roots.toFinset.finite_toSet).subset
  intro l hl
  rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots u,IsRoot,eval_mul]
  by_cases b : ∃ i, pathCoeff l (n i+1) = 0
  · obtain ⟨i,hi⟩ := b
    apply mul_eq_zero_of_right
    simp only [denom,eval_prod,path_eval]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  · push_neg at b
    rw [factor n b,hl.resolve_left (fun ⟨i,hi⟩ => b i hi),zero_mul,zero_mul]

end Exclusions
end GaussianWave

end

/-!
# A finite exclusion depending only on the slot system

Fix one path to the next branching type for every outgoing branch slot.
These paths and the resulting finite set are independent of the energy.
-/

noncomputable section
namespace GaussianWave
open Matrix
open scoped NNReal

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}
    {l : ℝ} {a b : T} {i : Fin (B.deg a)} {j : Fin (B.deg b)} {p q : ℝ}

/-- Record the coefficients as well as the length so the same induction
also supplies the next branching vertex at other energies. -/
theorem Chain.path_coefficients (u : Chain B l a i b j p q) :
    ∃ n, q = pathCoeff l (n+1) ∧ p = -pathCoeff l n ∧
      ∀ t, Chain B t a i b j (-pathCoeff t n) (pathCoeff t (n+1)) := by
  induction u with
  | start h s =>
    refine ⟨0,rfl,by simp [pathCoeff],fun t => ?_⟩
    simpa [pathCoeff] using Chain.start (l := t) h s
  | extend _ d m r h s ih =>
    obtain ⟨n,rfl,rfl,c⟩ := ih
    refine ⟨n+1,?_,rfl,fun t => ?_⟩
    · rw [pathCoeff.eq_3 l n]
      ring
    rw [show pathCoeff t (n+1+1) = -pathCoeff t n + t*pathCoeff t (n+1) by
      rw [pathCoeff.eq_3 t n];ring]
    exact (c t).extend d m r h s

theorem Chain.polynomial (H : Chain B l a i b j p q) :
    ∃ n, ∀ s, Chain B s a i b j (-pathCoeff s n) (pathCoeff s (n+1)) := by
  obtain ⟨n, _, _, v⟩ := H.path_coefficients
  exact ⟨n, v⟩

namespace Expanding
variable (E : Expanding B)
abbrev Branch (B : Types T) := {a // 3 ≤ B.deg a}

include E in
theorem branch_length_exists (u : Branch B) (i : Fin (B.deg u.val)) :
    ∃ n, ∃ (b : T) (j : Fin (B.deg b)), 3 ≤ B.deg b ∧
      ∀ s, Chain B s u.val i b j (-pathCoeff s n) (pathCoeff s (n+1)) := by
  obtain ⟨b,j,_,_,C,h⟩ := chain_finishes 0 B E u.val u.property i
  obtain ⟨n,g⟩ := C.polynomial
  exact ⟨n,b,j,h,g⟩

def branchLength (u : Branch B) (i) := (E.branch_length_exists u i).choose
def excluded : Set ℝ := ⋃ u, Exclusions.bad (E.branchLength u)

theorem excluded_finite : E.excluded.Finite :=
  Set.finite_iUnion (fun u => Exclusions.finite (E.branchLength u))

theorem correlated (R : G.Regular l) (h : l ∉ E.excluded) (u : Branch B) :
    ∃ i b j p q, 3 ≤ B.deg b ∧ Chain B l u.val i b j p q ∧ q ≠ 0 ∧
      (G.star u.val).a ⬝ᵥ combine p q (G.star u.val).a ((G.star u.val).b i) ≠ 0 := by
  let S := G.star u.val
  let n := E.branchLength u
  have hu : l ∉ Exclusions.bad n := fun g => h (Set.mem_iUnion.mpr ⟨u,g⟩)
  have hp (i) : pathCoeff l (n i + 1) ≠ 0 := fun e => hu (.inl ⟨i,e⟩)
  have hr : Exclusions.residual n l ≠ 0 := fun e => hu (.inr e)
  by_contra! bad
  have z (i) : S.a ⬝ᵥ S.b i =
      pathCoeff l (n i) / pathCoeff l (n i+1) * (S.a ⬝ᵥ S.a) := by
    obtain ⟨b,j,hb,c⟩ := (E.branch_length_exists u i).choose_spec
    have w := bad i b j _ _ hb (c l) (hp i)
    change S.a ⬝ᵥ combine (-pathCoeff l (n i)) (pathCoeff l (n i+1)) S.a (S.b i) = 0 at w
    rw [combine,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at w
    rw [div_mul_eq_mul_div,eq_div_iff (hp i)]
    linarith
  have t : S.a ⬝ᵥ (∑ i, S.b i) = S.a ⬝ᵥ (l • S.a) := congrArg _ (R u.val).eigenvectors
  rw [dotProduct_sum,dotProduct_smul,smul_eq_mul] at t
  simp_rw [z] at t
  rw [← Finset.sum_mul] at t
  have i : Fin (B.deg u.val) := ⟨0,by have := u.property; omega⟩
  exact hr (sub_eq_zero.mpr (mul_right_cancel₀ (self_pos (S.root_ne i)).ne' t.symm))

end Expanding

theorem StarLaws.gaussian_off_excluded (P : StarLaws G) (E : Expanding B)
    (R : G.Regular l) (h : l ∉ E.excluded) (H : P.Smooth) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ a, Spherical (P.μ a) r := by
  obtain ⟨a,ha⟩ := E.branch
  obtain ⟨i,b,j,p,q,hb,c,hq,hc⟩ := E.correlated R h ⟨a,ha⟩
  exact P.two_branches E R H ha hb c hq (Or.inl hc)

end GaussianWave

end

/-!
# The quadratic correction at the initial level

For any compatible finite-second-moment stars the contrast of the
whitened squared norms vanishes. No covariance matching is used.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}

namespace StarLaws
variable (P : StarLaws G) (H : P.FiniteSecond)
include H

theorem moment_balance :
    contrast B (fun a => moment (P.μ a)) (fun a i => moment (P.edgeLaw a i)) = 0 := by
  let e := fun a i => ∫ z, energy ((G.star a).q i) ((G.star a).J i *ᵥ z) ∂P.μ a
  have m (a) : moment (P.μ a) = ∑ i, e a i := by
    let S := G.star a
    have q : ∀ i, e a i = ∫ z, energy (S.Q i) z ∂P.μ a := by
      intro i
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => ((S.edge i).projected_energy z).symm)
    simp_rw [q]
    have u (i) : Integrable (fun z => energy (S.Q i) z) (P.μ a) := (H a).coordinates.quadratic _
    rw [← integral_finset_sum _ (fun i _ => u i)]
    simp_rw [S.sum_energy]
    rfl
  have b : B.total e = B.total (fun a i => moment (P.edgeLaw a i)) / 2 := by
    apply B.average_pair
    intro a i c j h h'
    let S := G.star a
    let U := G.star c
    have w := ((P.swap_observation h h').comp (continuous_energy (U.q j)).measurable).integral_eq
    simp only [Function.comp_apply] at w
    have s : ScoreL2 (P.μ a) (S.J i).mulVec := (H a).coordinates.matrix _
    unfold e moment edgeLaw
    rw [← w,← integral_add (s.quadratic _) ((s.matrix swap).quadratic _),
      integral_map (continuous_applyMatrix _).measurable.aemeasurable
        (quadratic_cont _).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Star.q,U,G.reverse a i c j h h']
    exact (S.edge i).pair_energy (G.swapK a i c j h h') _
  unfold contrast
  simp_rw [m,mul_sub,← mul_div_assoc]
  rw [Finset.sum_sub_distrib,← Finset.sum_div]
  exact sub_eq_zero.mpr b

theorem cost_contrast (f : ∀ a, FiniteEntropy (P.μ a)) :
    let W := wave G
    contrast B (fun a => cost (P.μ a) (W.μ a)) (fun a i => cost (P.edgeLaw a i) (W.edgeLaw a i)) =
      W.delta - P.delta := by
  let W := wave G
  have eq {d : ℕ} {μ ν : Measure (Vec d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s : SecondMoment μ) (n : Spherical ν 1) (u : FiniteEntropy μ) :
      cost μ ν = entropy ν - entropy μ + (moment μ - d)/2 := by
    rw [s.cost_eq n zero_lt_one ((s.cost_iff n zero_lt_one).mpr u),n.entropy_eq zero_lt_one]
    simp
  have q (a i) := (G.star a).coisometry i
  have v := fun a => eq (H a) (wave_spherical G a) (f a)
  have e (a i) : cost (P.edgeLaw a i) (W.edgeLaw a i) = entropy (W.edgeLaw a i) -
      entropy (P.edgeLaw a i) + (moment (P.edgeLaw a i) - 2)/2 := by
    simpa only [Nat.cast_ofNat] using eq (μ := P.edgeLaw a i) (ν := W.edgeLaw a i)
      ((H a).matrix _) ((wave_spherical G a).project (q a i))
      ((H a).finite_project (wave_spherical G a) (f a) (q a i))
  have z := P.moment_balance H
  change contrast B (fun a => cost (P.μ a) (W.μ a))
    (fun a i => cost (P.edgeLaw a i) (W.edgeLaw a i)) = W.delta - P.delta
  unfold W at e ⊢
  simp_rw [v,e]
  unfold delta
  rw [← contrast_sub]
  conv_rhs => rw [← add_zero (contrast B _ _),← zero_div (2:ℝ),← z]
  unfold contrast
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib (f := fun i => moment (P.edgeLaw a i)),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end StarLaws
namespace RawFamily
variable {l : ℝ} (P : RawFamily B) (C : Boundary B l) (F : Frames B l)

theorem realized_cost_general (S : StarLaws (C.system F)) (M : S.FiniteSecond)
    (H : ∀ a, FiniteEntropy (S.μ a)) :
    (realize C F S).costGap (wave C F) = (wave C F).delta F - (realize C F S).delta F := by
  let W := StarLaws.wave (C.system F)
  have n : ∀ a, Spherical (W.μ a) 1 := StarLaws.wave_spherical _
  have f (a) : FiniteCost (S.μ a) (W.μ a) :=
    ((M a).cost_iff (n a) zero_lt_one).mpr (H a)
  have v (a) : cost ((realize C F S).μ a) ((realize C F W).μ a) = cost (S.μ a) (W.μ a) :=
    (f a).recover (continuous_applyMatrix _).measurable (continuous_applyMatrix _).measurable
      (whiten_realize C F S a) (whiten_realize C F W a)
  have u (a i) : cost ((realize C F S).edge a i) ((realize C F W).edge a i) =
      cost (S.edgeLaw a i) (W.edgeLaw a i) := by
    let D := (C.system F).star a
    have q : FiniteCost (S.edgeLaw a i) (W.edgeLaw a i) :=
      ((f a).map (continuous_applyMatrix _).measurable).1
    rw [realize_edge,realize_edge]
    exact q.matrix (D.edge i).sqrt_unit
  rw [← neg_sub,realize_gap C F S M H,neg_sub]
  unfold costGap wave
  unfold W at v u
  simp_rw [v,u]
  exact S.cost_contrast M H

theorem cost_solution (L : P.Solves l) (M : P.FiniteSecond) (H : P.FiniteStars F) :
    P.costGap (wave C F) = (wave C F).delta F - P.delta F := by
  have q := realized_cost_general C F (P.coordinates C F L)
    (P.coordinates_second C F L M) (P.coordinates_finite C F L H)
  rwa [coordinates_recover] at q

end RawFamily

namespace Process
variable {V : Type*} {D : TypedTree B V} {l : ℝ} (X Y : Process D) (E : Expanding B)
  (h : D.IsRegular l) (N : Y.Eigen (D.covariance l)) (Yg : Y.Gaussian)

include h N Yg in
theorem signed_initial_general (F : Frames B l) (M : X.SolutionL2 l)
    (H : X.LocalFinite Y) (f : X.FiniteStars F) :
    (X.levels Y E).value 0 = Y.delta E F - X.delta E F := by
  rw [X.first_cost Y E H]
  unfold delta
  rw [Y.wave_stars E F (h.star_kernel E) N Yg]
  exact (X.stars E).cost_solution _ F (M.solves E) (M.finite E) ((X.finite_iff E F).mp f)

include h N Yg in
theorem star_bound_of_levels (F : Frames B l) (M : X.SolutionL2 l)
    (H : X.LocalFinite Y) (f : X.FiniteStars F)
    (A : ∀ n, ∃ k ≥ n, (X.levels Y E).value k ≤ 0) :
    Y.delta E F ≤ X.delta E F := by
  obtain ⟨k,hk,p⟩ := A 0
  have q := (X.levels_increasing Y E (Y.regular_ref E h N Yg) H hk).trans p
  rwa [X.signed_initial_general Y E h N Yg F M H f,sub_nonpos] at q

end Process
end GaussianWave

end

/-!
# Unknown covariance and recovery of a common star scale

A centered solution remains a centered solution under independent
heating. Equality at two positive times and the finite path exclusion
then give Gaussianity at all stars with a single positive scale.
-/

noncomputable section
namespace GaussianWave.Process
open Region MeasureTheory
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l c : ℝ} {C : Boundary B l} (X Y : Process D) (E : Expanding B)

open ProbabilityTheory Set
open scoped NNReal

theorem heat_solution (M : X.SolutionL2 l) (N : Y.SolutionL2 l) (t : ℝ) :
    (X.warm Y t).SolutionL2 l where
  square x := by
    have h := (measurable_mixFields t).aemeasurable (μ := X.μ.prod Y.μ)
    exact (memLp_map_measure_iff (measurable_pi_apply x).aestronglyMeasurable h).mpr
      ((((M.square x).comp_fst Y.μ).add (((N.square x).comp_snd X.μ).const_mul (Real.sqrt t))).const_mul
        (Real.sqrt (1+t))⁻¹)
  equation := by
    haveI := D.countable
    apply ae_all_iff.mpr
    intro x
    have hm : MeasurableSet {z : V → ℝ | (∑ i, z (D.nbr x i)) = l * z x} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    apply (ae_map_iff (measurable_mixFields _).aemeasurable hm).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae M.equation,
      Measure.quasiMeasurePreserving_snd.ae N.equation] with z a b
    simp only [mixFields,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,
      Finset.sum_add_distrib,a x,b x]
    ring

theorem heat_centered (M : X.CenteredSolution l) (N : Y.CenteredSolution l) (t : ℝ) :
    (X.warm Y t).CenteredSolution l := by
  have s := X.heat_solution Y M.toL2 N.toL2 t
  refine ⟨fun x => ?_,s.square,s.equation⟩
  have a := (M.square x).integrable (by norm_num)
  have b := (N.square x).integrable (by norm_num)
  change (∫ z, z x ∂(X.μ.prod Y.μ).map (mixFields t)) = 0
  rw [integral_map (measurable_mixFields _).aemeasurable (measurable_pi_apply _).aestronglyMeasurable]
  simp only [mixFields,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rw [integral_const_mul,integral_add (a.comp_fst _) ((b.comp_snd _).const_mul _),
    integral_const_mul,integral_fun_fst (fun z : V → ℝ => z x),integral_fun_snd (fun z : V → ℝ => z x),
    M.centered,N.centered]
  simp

variable (h : D.IsRegular l) (M : X.CenteredSolution l) (N : Y.Eigen (D.covariance l))
    (G : Y.Gaussian) (F : Frames B l)

-- Undo the standardization once a single variance works for all types.
include h N G M in
theorem scaled_stars_of_spherical
    (s : ∃ r : ℝ≥0, 0 < r ∧ ∀ b, Spherical ((M.laws E (h.2.data.boundary E) F).μ b) r) :
    ∃ c : ℝ, 0 < c ∧ X.SameStars (Y.dilate c) := by
  let C := h.2.data.boundary E
  let S := M.laws E C F
  obtain ⟨r,hr,u⟩ := s
  have hp : 0 < (r:ℝ) := hr
  refine ⟨Real.sqrt r,Real.sqrt_pos.mpr hp,?_⟩
  rw [X.same_iff _ E]
  intro b
  have ex : (X.stars E).μ b = (S.μ b).map ((C.data b).A (F b)).mulVec :=
    ((C.data b).recover_solution _ (M.solves E b)).symm
  have ey : ((Y.dilate (Real.sqrt r)).stars E).μ b = scaleLaw ((Y.stars E).μ b) (Real.sqrt r) :=
    Y.restrict_scale _ _
  rw [ex,ey,Y.wave_stars E F (h.star_kernel E) N G]
  change _ = scaleLaw (((StarLaws.wave (C.system F)).μ b).map ((C.data b).A (F b)).mulVec) _
  rw [← scale_project,(u b).eq_normal hp rfl]
  exact congrArg (Measure.map ((C.data b).A (F b)).mulVec)
    ((StarLaws.wave_spherical (C.system F) b).scale hp).symm

include h N G M in
theorem scaled_stars (ne : l ∉ E.excluded)
    (a : X.AllPlanes (h.2.data.boundary E) F) :
    ∃ c : ℝ, 0 < c ∧ X.SameStars (Y.dilate c) := by
  let C := h.2.data.boundary E
  let S := M.laws E C F
  exact X.scaled_stars_of_spherical Y E h M N G F
    (S.gaussian_off_excluded E (C.regular F) ne (M.smooth E C F a.branches))

include h M N G in
theorem common_scale (ne : l ∉ E.excluded) (e : X.D₀ Y E F 1 = X.D₀ Y E F 2) :
    ∃ t ∈ Ioc (1:ℝ) 2, ∃ c : ℝ, 0 < c ∧ (X.warm Y t).SameStars (Y.dilate c) := by
  obtain ⟨t,p,q⟩ := lemma_5_4 E h F M.toL2 N G e
  exact ⟨t,p,(X.warm Y t).scaled_stars Y E h
    (X.heat_centered Y M (N.centered_solution E h) t) N G F ne q⟩

end GaussianWave.Process

end

/-!
# Removing wave noise when only the output scale is known

The characteristic function bound at frequency one gives the required
order of the variances. No division by a possibly zero variance is needed.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

theorem gaussian_variance_order {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b a : ℝ≥0} (h : μ ∗ gaussianReal 0 b = gaussianReal 0 a) : b ≤ a := by
  have u := congrArg (fun ρ : Measure ℝ => ‖charFun ρ 1‖) h
  dsimp only at u
  rw [charFun_conv,norm_mul] at u
  have q := u.ge.trans (mul_le_of_le_one_left (norm_nonneg _)
    (norm_charFun_le_one (μ := μ) _))
  simp [charFun_gaussianReal,Complex.norm_exp] at q
  change (b:ℝ) ≤ a
  linarith

theorem scaled_deconvolution {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b a : ℝ≥0} {c : ℝ} {r : ℝ≥0}
    (h : μ ∗ gaussianReal 0 b = gaussianReal 0 a) (e : (a:ℝ) - b = c * r) :
    μ = gaussianReal 0 (scaledVar (Real.sqrt c) r) := by
  have p : (b:ℝ) ≤ a := gaussian_variance_order h
  have w : scaledVar (Real.sqrt c) r + b = a := by
    apply NNReal.eq
    rw [NNReal.coe_add,scaledVar_val]
    rcases eq_or_ne r 0 with z|z
    · simp only [z,NNReal.coe_zero,mul_zero,zero_add] at e ⊢
      linarith
    have u := nonneg_of_mul_nonneg_left (show 0 ≤ c*(r:ℝ) by linarith)
      (show (0:ℝ) < r from NNReal.coe_pos.mpr (pos_of_ne_zero z))
    rw [Real.sq_sqrt u]
    linarith
  have t : μ ∗ gaussianReal 0 b = gaussianReal 0 (scaledVar (Real.sqrt c) r) ∗ gaussianReal 0 b := by
    rw [gaussianReal_conv_gaussianReal,w,zero_add,h]
  apply Measure.ext_of_charFun
  funext s
  have a' := congrArg (fun P : Measure ℝ => charFun P s) t
  dsimp only at a'
  rw [charFun_conv,charFun_conv] at a'
  exact mul_right_cancel₀ (char_gaussian_ne _ _) a'

theorem scale_scale {V : Type*} (μ : Measure (V → ℝ)) (a b : ℝ) :
    scaleLaw (scaleLaw μ b) a = scaleLaw μ (a*b) := by
  unfold scaleLaw
  rw [Measure.map_map (measurable_const_smul _) (measurable_const_smul _)]
  simp only [Function.comp_def,smul_smul]

theorem scale_one {V : Type*} (μ : Measure (V → ℝ)) : scaleLaw μ 1 = μ := by
  simp [scaleLaw]

theorem scale_projection {n} (ν : Measure (Vec n)) (v : Vec n) (c : ℝ) :
    (scaleLaw ν c).map (label v) = (ν.map (label v)).map (fun x : ℝ => c*x) := by
  unfold scaleLaw
  rw [Measure.map_map (continuous_label _).measurable (measurable_const_smul _),
    Measure.map_map (by fun_prop) (continuous_label _).measurable]
  simp only [Function.comp_def,label,dotProduct_smul,smul_eq_mul]

theorem remove_scaled {n} {μ ν : Measure (Vec n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {t a : ℝ} (ht : 0 ≤ t) (g : ∀ v, ∃ r : ℝ≥0, ν.map (label v) = gaussianReal 0 r)
    (h : (μ.prod ν).map (mixFields t) = scaleLaw ν a) :
    μ = scaleLaw ν (Real.sqrt ((1+t)*a^2-t)) := by
  rw [heat_mix] at h
  have e := congrArg (fun ρ => scaleLaw ρ (Real.sqrt (1+t))) h
  dsimp only at e
  rw [scale_scale,scale_scale,mul_inv_cancel₀ (by positivity),scale_one] at e
  apply ext_labels
  intro v
  obtain ⟨r,hr⟩ := g v
  have q := congrArg (Measure.map (labelL v)) e
  rw [hotLaw_map] at q
  change hotLaw (μ.map (label v)) (ν.map (label v)) t =
    (scaleLaw ν (Real.sqrt (1+t)*a)).map (label v) at q
  rw [scale_projection,hr,hotLaw] at q
  simp only [smul_eq_mul,gaussianReal_map_const_mul,mul_zero] at q
  rw [scale_projection,hr,gaussianReal_map_const_mul,mul_zero]
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (continuous_label v).measurable.aemeasurable
  refine scaled_deconvolution (r := r) (c := (1+t)*a^2-t) q ?_
  rw [NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_mk,mul_pow,
    Real.sq_sqrt ht,Real.sq_sqrt (show 0 ≤ 1+t by positivity)]
  ring

namespace Process
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l t a : ℝ} (X Y : Process D)

theorem remove_scaled_wave (E : Expanding B) (h : D.IsRegular l) (N : Y.Eigen (D.covariance l))
    (G : Y.Gaussian) (ht : 0 ≤ t) (q : (X.warm Y t).μ = (Y.dilate a).μ) :
    X.μ = (Y.dilate (Real.sqrt ((1+t)*a^2-t))).μ := by
  apply law_ext
  intro n v
  haveI := G v
  haveI := Measure.isProbabilityMeasure_map (μ := X.μ) (measurable_restrictLabels v).aemeasurable
  change _ = (scaleLaw Y.μ _).map _
  rw [Y.restrict_scale]
  apply remove_scaled ht (fun u => ⟨_,(Y.finite_cov E (h.star_kernel E) N v).gaussian_projection u⟩)
  rw [← X.restrict_mix Y v t,← Y.restrict_scale]
  exact congrArg (Measure.map (restrictLabels v)) q

end Process
end GaussianWave

end

/-!
# Identification up to scale outside a finite set

The gap at a single positive time suffices. At a maximum its derivative
vanishes, so all stars factor at that same time. Comparison for dilations
is kept explicit until scale invariance in every region has been proven.
-/

noncomputable section
namespace GaussianWave.Process
open Region MeasureTheory
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l c : ℝ} {C : Boundary B l} (X Y : Process D) (E : Expanding B)

open ProbabilityTheory Filter Set Topology
variable (h : D.IsRegular l) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
  {t : ℝ} (M : X.CenteredSolution l)

include N G h in
theorem planes_at_max (F : Frames B l) (H : X.SolutionL2 l) (ht : 0 < t)
    (m : 0 ≤ X.D₀ Y E F t) : (X.warm Y t).AllPlanes (h.2.data.boundary E) F := by
  let C := h.2.data.boundary E
  let S := (X.stars E).coordinates C F (H.solves E)
  have hi : IsLocalMax (fun u => 2 * X.D₀ Y E F u) t := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact mul_le_mul_of_nonneg_left (((lemma_5_3 E h F H N G).2.2.1 s hs).2.trans m) (by norm_num)
  have z := (gap_derivative E h F N G H ht).deriv.symm.trans hi.deriv_eq_zero
  rw [Snapshot.squares_eq,← Snapshot.fisher_eq_defect] at z
  have w : (S.heated t).fisher = 0 := z
  have hc : 0 < Real.sqrt (1+t) := by positivity
  intro x
  let a := D.ty x
  have s := (positive_heat (S.μ a) (StarLaws.wave_spherical (C.system F) a) ht).scale hc
  rw [H.standardized_heat E F (h.star_kernel E) N G]
  refine ⟨_,s.law,s.positive,?_,fun i => ⟨_,
    ((S.densities t ht).planes_of_zero w a i).rescale_by hc⟩⟩
  exact contDiff_const.mul ((density_smooth (S.μ a) ht).comp (contDiff_const.smul contDiff_id))

theorem dilate_one : X.dilate 1 = X := by
  cases X
  simp only [dilate,scale_one]

theorem undilate {a : ℝ} (ha : 0 < a) (S : X.SameStars (Y.dilate a)) :
    (X.dilate a⁻¹).SameStars Y := by
  intro x
  change (scaleLaw X.μ a⁻¹).map _ = _
  rw [X.restrict_scale]
  have q : X.starLaw (x := x) rfl = scaleLaw (Y.starLaw (x := x) rfl) a :=
    (S x).trans (Y.restrict_scale _ _)
  change scaleLaw (X.starLaw (x := x) rfl) a⁻¹ = _
  rw [q,scale_scale,inv_mul_cancel₀ ha.ne',scale_one]

def CostBound := X.LocalFinite Y ∧ ∀ n, ∃ k ≥ n, (X.levels Y E).value k ≤ 0

include h M N G in
theorem centered_from_bounds (ne : l ∉ E.excluded) (ht : 0 < t)
    (A : ∀ s : ℝ, 0 < s → ((X.warm Y t).dilate s).CostBound Y E) :
    ∃ b : ℝ, 0 ≤ b ∧ X.μ = (Y.dilate b).μ := by
  let F := E.frames l
  let Z := X.warm Y t
  have m := X.heat_centered Y M (N.centered_solution E h) t
  have z := A 1 zero_lt_one
  rw [dilate_one] at z
  have f : Z.FiniteStars F := ((lemma_5_3 E h F M.toL2 N G).2.2.1 t ht).1
  have p := Z.star_bound_of_levels Y E h N G F m.toL2 z.1 f z.2
  have q := X.planes_at_max Y E h N G F M.toL2 ht (sub_nonneg.mpr p)
  obtain ⟨a,ha,e⟩ := Z.scaled_stars Y E h m N G F ne q
  have u := A a⁻¹ (inv_pos.mpr ha)
  have v := (Z.dilate a⁻¹).all_radii Y E (Y.regular_ref E h N G) u.1 (Z.undilate Y ha e) u.2
  have w : Z.μ = (Y.dilate a).μ := by
    have r := congrArg (fun ν => scaleLaw ν a) v
    change scaleLaw (scaleLaw Z.μ a⁻¹) a = _ at r
    rwa [scale_scale,mul_inv_cancel₀ ha.ne',scale_one] at r
  exact ⟨_,Real.sqrt_nonneg _,X.remove_scaled_wave Y E h N G ht.le w⟩

end GaussianWave.Process

end

/-!
# Normalization by the type-weighted second moment
-/

noncomputable section
namespace GaussianWave.Process
open Region MeasureTheory
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l c : ℝ} {C : Boundary B l} (X Y : Process D) (E : Expanding B)

def rootSecond := ∑ a, B.w a * ∫ z, z (D.root E a) ^ 2 ∂X.μ

def unitWave := Y.dilate (Real.sqrt (Y.rootSecond E))⁻¹

theorem second_dilate (c : ℝ) :
    (X.dilate c).rootSecond E = c^2 * X.rootSecond E := by
  unfold rootSecond
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change B.w a * (∫ z, z (D.root E a)^2 ∂(X.μ.map (fun x => c • x))) = _
  have m : Measurable (fun z : V → ℝ => z (D.root E a)^2) := by fun_prop
  rw [integral_map (measurable_const_smul _).aemeasurable m.aestronglyMeasurable]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul,mul_left_comm]

theorem root_energy (M : Y.Eigen (D.covariance l)) :
    Y.rootSecond E = ∑ a, B.w a * D.covariance l (D.root E a) (D.root E a) := by
  simp only [rootSecond,sq,M.kernel]

variable (h : D.IsRegular l) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)

include h N in
theorem wave_positive : 0 < Y.rootSecond E := by
  obtain ⟨b,_⟩ := E.branch
  rw [Y.root_energy E N]
  exact Finset.sum_pos (fun a _ => mul_pos (B.positive a) (TypedTree.StarKernel.positive (h.star_kernel E) E _))
    ⟨b,Finset.mem_univ b⟩

include h N in
theorem unit_second : (Y.unitWave E).rootSecond E = 1 := by
  have p := Y.wave_positive E h N
  rw [unitWave,second_dilate,inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']

include h N in
theorem scale_identification {b : ℝ} (hb : 0 ≤ b) (e : X.μ = (Y.dilate b).μ) :
    X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ := by
  have m : X.rootSecond E = b^2 * Y.rootSecond E := by
    rw [← Y.second_dilate E b]
    unfold rootSecond
    rw [e]
  have p := Y.wave_positive E h N
  rw [m,Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hb]
  change X.μ = scaleLaw (scaleLaw Y.μ _) _
  rw [scale_scale,mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr p).ne',mul_one]
  exact e

include h N G in
theorem normalized_from_bounds (M : X.CenteredSolution l) (ne : l ∉ E.excluded)
    {t : ℝ} (ht : 0 < t)
    (A : ∀ s : ℝ, 0 < s → ((X.warm Y t).dilate s).CostBound Y E) :
    X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ := by
  obtain ⟨_,p,e⟩ := X.centered_from_bounds Y E h N G M ne ht A
  exact X.scale_identification Y E h N p e

end GaussianWave.Process

end
