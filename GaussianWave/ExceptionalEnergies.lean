import GaussianWave.BranchExceptions
import GaussianWave.Gaussianity

/-! At imaginary spectral parameter the real parts vanish by strict
dissipation of the finite cavity recursion. This gives the zero edge
covariance directly from the operator, with no assumed symmetry. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

namespace CavitySystem
variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
    (A : ∀ i, J i → ι) {z : ℂ} {w : ι → ℂ}

theorem Physical.pure (h : Physical A z w) (q : z.re = 0) (x : ι) : (w x).re = 0 := by
  by_contra hx
  obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ
    (fun k => |(w k).re| / (w k).im) ⟨x,Finset.mem_univ _⟩
  let c := |(w i).re| / (w i).im
  have cp : 0 < c := lt_of_lt_of_le
    (div_pos (abs_pos.mpr hx) (h.2.1 x)) (m _ (Finset.mem_univ _))
  have wp : 0 < ‖w i‖^2 := pow_pos (norm_pos_iff.mpr
    (left_ne_zero_of_mul_eq_one (h.eqn A i))) _
  have y : |∑ j, (w (A i j)).re| ≤ c * (∑ j, (w (A i j)).im) := by
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => (div_le_iff₀ (h.2.1 _)).mp (m _ (Finset.mem_univ _))
  have t := congrArg Complex.re (congrArg (fun u => star (w i) * u) (h.eqn A i))
  simp only [← mul_assoc,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
    mul_one,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,
    Complex.sub_re,Complex.neg_re,Complex.conj_re,Complex.re_sum,q,neg_zero,zero_sub] at t
  have bad : |(w i).re| < |(w i).re| := calc
    |(w i).re| = ‖w i‖^2 * |∑ j, (w (A i j)).re| := by
      rw [← t,abs_mul,abs_neg,abs_of_pos wp]
    _ < ‖w i‖^2 * (c * (z.im + ∑ j, (w (A i j)).im)) :=
      mul_lt_mul_of_pos_left (y.trans_lt
        (mul_lt_mul_of_pos_left (lt_add_of_pos_left _ h.1) cp)) wp
    _ = c * (w i).im := by rw [mul_left_comm,h.budget A i]
    _ = |(w i).re| := div_mul_cancel₀ _ (h.2.1 i).ne'
  exact lt_irrefl _ bad

end CavitySystem

namespace TypedTree
open CavitySystem
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y : V} {z : ℂ}

theorem cavity_axis (u : z ∈ upper) (v : z.re = 0) (a : D.graph.Adj x y) :
    (D.cavityEntry x y z).re = 0 := by
  rw [← D.reads u a]
  exact (D.physical_message u).pure D.nextDir v _

theorem edge_axis (u : z ∈ upper) (v : z.re = 0) (a : D.graph.Adj x y) :
    (D.column univ z x y).im = 0 := by
  have c (i) : (D.column (D.cone x (D.nbr x i)) z (D.nbr x i) (D.nbr x i)).re = 0 :=
    D.cavity_axis u v (D.nbr_adj x i)
  have d : (D.column univ z x x).re = 0 := by
    rw [eq_inv_of_mul_eq_one_left ((D.columns u).diagonal x)]
    simp [Complex.inv_re,Complex.re_sum,c,v]
  rw [(D.columns u).adjacent a,Complex.mul_im,Complex.neg_re, d,
    show (D.column (D.cone x y) z y y).re = 0 from D.cavity_axis u v a]
  ring

theorem edge_covariance_zero (a : D.graph.Adj x y) : D.covariance 0 x y = 0 := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (D.edge_axis (z := spectralPoint 0 s) (by simpa [upper] using hs)
    (by simp [spectralPoint]) a).symm

end TypedTree
end GaussianWave

end

/-! Walks on the type graph allow loops and repeated edges. The parity
argument concerns the quotient by types, even though the cover is a tree. -/
noncomputable section
namespace GaussianWave
namespace Types
variable {I : Type*} [Fintype I] [DecidableEq I] (B : Types I)

def BipartiteTypes := ∃ P : I → Prop, ∀ a i, P a ↔ ¬ P (B.dst a i)
def Nonbipartite := ¬ B.BipartiteTypes

inductive TypeWalk (a : I) : I → ℕ → Prop
  | nil : TypeWalk a a 0
  | snoc {b c : I} {n : ℕ} : TypeWalk a b n → B.adj b c → TypeWalk a c (n+1)

def OddCircuit := ∃ a n, B.TypeWalk a a n ∧ Odd n

namespace TypeWalk
variable {B} {a b c : I} {m n : ℕ}

theorem join (u : B.TypeWalk a b m) (v : B.TypeWalk b c n) :
    B.TypeWalk a c (m+n) := by
  induction v with
  | nil => exact u
  | snoc _ h ih => exact ih.snoc h

theorem reverse (u : B.TypeWalk a b m) : B.TypeWalk b a m := by
  induction u with
  | nil => exact .nil
  | @snoc b c n _ h ih =>
    obtain ⟨_,e⟩ := h
    have q : B.TypeWalk c b 1 := .snoc .nil (B.opposite e)
    rw [Nat.add_comm]
    exact q.join ih

theorem colored (P : I → Prop) (t : ∀ a i, P a ↔ ¬ P (B.dst a i))
    (u : B.TypeWalk a b m) : (P a ↔ P b) ↔ m % 2 = 0 := by
  induction u with
  | nil => simp
  | @snoc b c n _ h ih =>
    obtain ⟨i,rfl⟩ := h
    have q := t b i
    have v : ((P a ↔ P (B.dst b i)) ↔ ¬ (P a ↔ P b)) := by tauto
    rw [v,ih]
    omega

theorem difference {f : I → ℝ} (h : ∀ a i, f (B.dst a i) = - f a)
    (u : B.TypeWalk a b m) : f b = (-1:ℝ)^m * f a := by
  induction u with
  | nil => simp
  | snoc _ e ih =>
    obtain ⟨i,rfl⟩ := e
    rw [h,ih,pow_succ]
    ring
end TypeWalk

variable {B}

theorem walks (E : Expanding B) (a b : I) : ∃ n, B.TypeWalk a b n := by
  have w := E.connected a b
  induction w with
  | refl => exact ⟨0,.nil⟩
  | tail _ h ih =>
    obtain ⟨n,u⟩ := ih
    exact ⟨n+1,u.snoc h⟩

theorem odd_iff (E : Expanding B) : B.OddCircuit ↔ B.Nonbipartite := by
  constructor
  · rintro ⟨a,n,v,⟨k,e⟩⟩ ⟨P,t⟩
    have := (v.colored P t).mp Iff.rfl
    omega
  intro h
  by_contra q
  obtain ⟨x,_⟩ := E.branch
  choose n v using walks E x
  apply h
  refine ⟨fun y => n y % 2 = 0,fun a i => ?_⟩
  have u := ((v a).snoc (c := B.dst a i) ⟨i,rfl⟩).join (v (B.dst a i)).reverse
  have e : ¬ Odd (n a + 1 + n (B.dst a i)) := fun e => q ⟨x,_,u,e⟩
  rw [Nat.odd_iff] at e
  dsimp only
  omega

/-- The two variances need not be known positive for this parity argument. -/
theorem swapped_equal (E : Expanding B) (odd : B.OddCircuit)
    {f g : I → ℝ} (step : ∀ a i, f (B.dst a i) = g a ∧ g (B.dst a i) = f a) :
    ∀ x, f x = g x := by
  let d := fun a => f a - g a
  have h (a i) : d (B.dst a i) = - d a := by
    dsimp only [d]
    rw [(step a i).1,(step a i).2,neg_sub]
  obtain ⟨a,n,v,k⟩ := odd
  have t := v.difference h
  rw [k.neg_one_pow] at t
  have z : d a = 0 := by linarith
  intro x
  obtain ⟨m,w⟩ := walks E a x
  apply sub_eq_zero.mp
  change d x = 0
  rw [w.difference h,z,mul_zero]

end Types
end GaussianWave

end

/-! At regular zero, every normalized opposite label is transverse.
The normalized root variances and transverse variances are attached to
types and are exchanged along each edge, including a self-loop. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {G : StarSystem B}

theorem TypedTree.IsRegular.orthogonal_zero (h : D.IsRegular 0) (E : Expanding B)
    (F : Frames B 0) (a : I) (i : Fin (B.deg a)) :
    let S := ((h.2.data.boundary E).system F).star a
    S.a ⬝ᵥ S.b i = 0 := by
  let t := D.root_type E a
  exact (((h.2.data.boundary E).data a).gram_rows (F a) none (some i)).trans
    ((h.star_kernel E t none (some i)).symm.trans
      (D.edge_covariance_zero (D.slots t i).property))

namespace StarLaws
variable (P : StarLaws G)

def rootVar (a : I) := Var[label (unitLabel (G.star a).a); P.μ a]

theorem swap_variances {r : I → ℝ≥0}
    (L : ∀ a, BranchLaw (G.star a).a (P.μ a) (r a))
    (z : ∀ a i, (G.star a).a ⬝ᵥ (G.star a).b i = 0) (a i) :
    P.rootVar (B.dst a i) = r a ∧ (r (B.dst a i):ℝ) = P.rootVar a := by
  have f {x y : I} {k : Fin (B.deg x)} {j : Fin (B.deg y)}
      (e : B.dst x k = y) (t : B.dst y j = x) : P.rootVar y = r x := by
    have q := (P.link e t).normalized
    have w : (G.star x).a ⬝ᵥ unitLabel ((G.star x).b k) = 0 := by
      rw [unitLabel,dotProduct_smul,z,smul_zero]
    rw [rootVar,← q.flip.law_left.variance_eq,(L x).variance w,q.right,
      unit_sq (L y).root_ne,mul_one]
  obtain ⟨j,hj⟩ := B.opposite (a := a) (i := i) rfl
  exact ⟨f rfl hj,(f hj rfl).symm⟩

theorem spherical_zero (E : Expanding B) (R : G.Regular 0) (H : P.Smooth)
    (d : ∀ a, 3 ≤ B.deg a) (N : B.Nonbipartite)
    (z : ∀ a i, (G.star a).a ⬝ᵥ (G.star a).b i = 0) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ a, Spherical (P.μ a) r := by
  choose r L using fun a => H.branches a (d a)
  have t := P.swap_variances L z
  have e := Types.swapped_equal E ((Types.odd_iff E).mpr N)
    (f := P.rootVar) (g := fun a => (r a : ℝ)) t
  obtain ⟨a,m⟩ := E.branch
  let i : Fin (B.deg a) := ⟨0,by omega⟩
  obtain ⟨j,hj⟩ := B.opposite (a := a) (i := i) rfl
  exact P.two_branches E R H m (d _) (Chain.start rfl hj) one_ne_zero
    (Or.inr ((e a).trans (t a i).1.symm))

end StarLaws
end GaussianWave

end

/-! The exceptional set of Section 6. The
earlier union of polynomial and rational zeros remains available as
`excluded`. The spectral nonregular set is a different construction. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {l : ℝ}

namespace Expanding
variable (E : Expanding B)

def exceptions : Set ℝ :=
  if (∀ a, 3 ≤ B.deg a) ∧ B.Nonbipartite then ∅ else E.excluded

theorem exceptions_finite : E.exceptions.Finite := by
  rw [exceptions]
  split
  · exact finite_empty
  · exact E.excluded_finite

theorem exceptions_empty (d : ∀ a, 3 ≤ B.deg a) (n : B.Nonbipartite) :
    E.exceptions = ∅ := if_pos ⟨d,n⟩

theorem exceptions_bipartite (d : ∀ a, 3 ≤ B.deg a) (n : B.BipartiteTypes) :
    E.exceptions = {0} := by
  rw [exceptions,if_neg (fun t => t.2 n),E.excluded_high_degree d]

theorem outside_cases (ne : l ∉ E.exceptions) :
    l ∉ E.excluded ∨ l = 0 ∧ (∀ a, 3 ≤ B.deg a) ∧ B.Nonbipartite := by
  by_cases p : (∀ a, 3 ≤ B.deg a) ∧ B.Nonbipartite
  · rw [E.excluded_high_degree p.1,mem_singleton_iff]
    exact or_iff_not_imp_left.mpr fun h => ⟨not_not.mp h,p⟩
  · rw [exceptions,if_neg p] at ne
    exact Or.inl ne

end Expanding

theorem Band.exceptions {B : Types Unit} (E : Expanding B) : E.exceptions = ∅ := by
  obtain ⟨i,hi⟩ := E.branch
  apply E.exceptions_empty (fun a => by rwa [Subsingleton.elim a i])
  rintro ⟨P,t⟩
  have w := t i ⟨0,by omega⟩
  rw [Subsingleton.elim (B.dst i _) i] at w
  exact iff_not_self w

theorem Biregular.Data.exceptions_two {C : Types Bool} (b : Data C) (d : C.deg false = 2) :
    let a := Real.sqrt (C.deg true)
    b.expanding.exceptions = {0,a,-a} := by
  rw [Expanding.exceptions,if_neg (by rintro ⟨h,_⟩; have := h false; omega)]
  exact b.excluded_two d

theorem StarLaws.spherical_outside (E : Expanding B) (h : D.IsRegular l)
    (F : Frames B l) (P : StarLaws ((h.2.data.boundary E).system F))
    (ne : l ∉ E.exceptions) (H : P.Smooth) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ a, Spherical (P.μ a) r := by
  rcases E.outside_cases ne with u | ⟨rfl,d,n⟩
  · exact P.gaussian_off_excluded E ((h.2.data.boundary E).regular F) u H
  exact P.spherical_zero E ((h.2.data.boundary E).regular F) H d n (h.orthogonal_zero E F)

end GaussianWave

end

/-! Simultaneous Gaussianity and conditional covariance identification
in Theorem 1.14. Both refer to the full process law. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {l : ℝ}

namespace Process
variable (X Y : Process D) (E : Expanding B)
variable (h : D.IsRegular l) (M : X.CenteredSolution l) (N : Y.Eigen (D.covariance l))
    (G : Y.Gaussian) (F : Frames B l)

include h N G M in
theorem scaled_stars_outside (ne : l ∉ E.exceptions)
    (a : X.AllPlanes (h.2.data.boundary E) F) :
    ∃ c : ℝ, 0 < c ∧ X.SameStars (Y.dilate c) := by
  let C := h.2.data.boundary E
  let S := M.laws E C F
  exact X.scaled_stars_of_spherical Y E h M N G F
    (StarLaws.spherical_outside E h F S ne (M.smooth E C F a.branches))

variable (p : X.FreshTypical E)
include h N G p in
theorem typical_scaled_outside (M : X.CenteredSolution l) (ne : l ∉ E.exceptions) :
    X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ :=
  X.typical_scale_of_stars E h Y N G p M fun v =>
    (X.warm Y 1).scaled_stars_outside Y E h v N G (E.frames l) ne

end Process

theorem theorem_1_16 (D : TypedTree B V) (E : Expanding B) (h : D.IsRegular l) :
    ∃ Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧ (Y.unitWave E).rootSecond E = 1 ∧
      ∀ X : Process D, X.FreshTypical E → X.CenteredSolution l →
        X.Gaussian ∧ (l ∉ E.exceptions →
          X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ) := by
  obtain ⟨Y,G,N⟩ := (h.unique_wave E).exists
  exact ⟨Y,G,N,Y.unit_second E h N,fun X p M =>
    ⟨X.typical_gaussian E h p M,fun ne =>
      X.typical_scaled_outside Y E h N G p M ne⟩⟩

end GaussianWave

end

/-! Canonical independent configuration draws. All radii and types use
one labeling per graph. Convergence is in the product of weak topologies. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

open Counting Config Fintype Types.Parts
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {l : ℝ}

namespace Process
open Config.Numbering Sampling
variable (X : Process D) (E : Expanding B)

local instance discrete (P : B.Parts) : MeasurableSpace (Shuffle P.color) := ⊤
local instance discrete_single (P : B.Parts) : MeasurableSingletonClass (Shuffle P.color) :=
  ⟨fun _ => trivial⟩

def IndependentTypical :=
  ∃ Z : ℕ → B.Parts, StrictMono (fun n => (Z n).N) ∧
    ∀ᵐ ω ∂productLaw (fun n => draws (Z n).color), ∃ f : ∀ n, (Z n).Site → ℝ,
      Tendsto (fun n => (Z n).readAll D E (ω n) (f n)) atTop (𝓝 (profile D E X))

theorem independent_iff_fresh : X.IndependentTypical E ↔ X.FreshTypical E := by
  rw [fresh_iff D E X]
  apply exists_congr
  intro Z
  apply and_congr_right
  intro g
  exact (independent_typical D E (profile D E X) Z g (unconditioned Z)).symm

theorem independent_identification (h : D.IsRegular l) (p : X.IndependentTypical E)
    (mean : ∀ x, (∫ z, z x ∂X.μ) = 0)
    (moment : ∀ x, MemLp (fun z => z x) 2 X.μ)
    (eq : ∀ x, ∀ᵐ z ∂X.μ, (∑ i, z (D.nbr x i)) = l * z x) :
    (∀ {J : Type} [Fintype J] (v : J → V), IsGaussian (X.μ.map (restrictLabels v))) ∧
      (l ∉ E.exceptions → ∀ Y : Process D, Y.Gaussian → Y.Eigen (D.covariance l) →
        X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ) := by
  haveI := D.countable
  have a := (X.independent_iff_fresh E).mp p
  have b : X.CenteredSolution l := ⟨mean,moment,ae_all_iff.mpr eq⟩
  exact ⟨fun v => X.typical_gaussian E h a b v,
    fun ne Y G N => X.typical_scaled_outside Y E h N G a b ne⟩

end Process
end GaussianWave

end
