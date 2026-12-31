import GaussianWave.FiniteExceptions
import GaussianWave.MarkovIdentification

/-! The forward flux and the fraction going to a specified child. -/
noncomputable section
namespace GaussianWave
open Filter Topology SimpleGraph SimpleGraph.Walk Set Region MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {x y z w v u : V} {l : ℝ} {k j : ℕ}

open scoped ComplexConjugate

theorem physical_flux {z h s : ℂ} (e : h * (-z - s) = 1) :
    h.im = ‖h‖^2 * (z.im + s.im) := by
  have b : (Complex.normSq h : ℂ) * (-z - s) = conj h := by
    rw [← Complex.mul_conj,mul_comm h,mul_assoc,e,mul_one]
  rw [Complex.sq_norm]
  have t := congrArg Complex.im b
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,Complex.neg_im,
    Complex.conj_im,zero_mul,add_zero] at t
  linarith

theorem telescope_flux (a b c : ℕ → ℝ) (r : ℕ) (p : ∀ j ≤ r, 0 < b j)
    (e : ∀ j < r, b j = a j * c j) (q : ∀ j < r, 0 < c j) :
    ∏ j ∈ Finset.range r, a j = b 0 / b r * ∏ j ∈ Finset.range r, b (j+1) / c j := by
  induction r with
  | zero => simp [(p 0 le_rfl).ne']
  | succ r ih =>
    have hr : a r = b r / c r := (eq_div_iff (q r (by omega)).ne').mpr (e r (by omega)).symm
    rw [Finset.prod_range_succ,Finset.prod_range_succ,ih
      (fun j u => p j (by omega)) (fun j u => e j (by omega)) (fun j u => q j (by omega)),
      hr]
    have t := (p r (by omega)).ne'
    have z := (p (r+1) le_rfl).ne'
    have v := (q r (by omega)).ne'
    field_simp

namespace RegularEnergy
variable (R : RegularEnergy D l)

def forwardFlux (x y : V) :=
  ∑ i ∈ Finset.univ.filter (fun i => D.nbr y i ≠ x), (R.h y (D.nbr y i)).im

theorem flux_eq (y : V) (i) :
    R.forwardFlux (D.nbr y i) y =
    ∑ j ∈ Finset.univ.erase i, (R.h y (D.nbr y j)).im := by
  unfold forwardFlux
  congr 1
  ext j
  simp [D.nbr_inj y |>.eq_iff]

theorem flux (a : D.graph.Adj x y) :
    (R.h x y).im = ‖R.h x y‖^2 * R.forwardFlux x y := by
  obtain ⟨i,rfl⟩ := D.nbr_onto a.symm
  rw [R.flux_eq,← Complex.im_sum]
  simpa only [Complex.neg_im,Complex.ofReal_im,zero_add] using physical_flux (R.degree_deleted y i)

theorem forward_bound (a : D.graph.Adj x y) (b : D.graph.Adj y z) (n : z ≠ x) :
    (R.h y z).im ≤ R.forwardFlux x y ∧
      (3 ≤ B.deg (D.ty y) → (R.h y z).im < R.forwardFlux x y) := by
  obtain ⟨i,rfl⟩ := D.nbr_onto a.symm
  obtain ⟨j,rfl⟩ := D.nbr_onto b
  have e : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr
    ⟨fun t => n (congrArg (D.nbr y) t),Finset.mem_univ _⟩
  have p (k) := (R.limit_h (D.nbr_adj y k)).2
  rw [R.flux_eq]
  refine ⟨Finset.single_le_sum (f := fun k => (R.h y (D.nbr y k)).im) (fun k _ => (p k).le) e,?_⟩
  intro d
  have w : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨k,h,t⟩ := Finset.exists_mem_ne w j
  exact Finset.single_lt_sum t e h (p k) (fun m _ _ => (p m).le)

end RegularEnergy
end GaussianWave

end

/-! Both directed endpoints are retained. Index j denotes the dart
from vertex j to vertex j+1. The last dart participates in the ratio,
but its cavity does not occur on the left. -/
noncomputable section
namespace GaussianWave
open Filter Topology SimpleGraph SimpleGraph.Walk Set Region MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {x y z w v u : V} {l : ℝ} {k j : ℕ}

namespace RegularEnergy

variable (R : RegularEnergy D l) (p : ℕ → V) {r : ℕ}
  (a : ∀ j ≤ r, D.graph.Adj (p j) (p (j+1)))
  (n : ∀ j < r, p (j+2) ≠ p j)

def factor (j : ℕ) := (R.h (p (j+1)) (p (j+2))).im / R.forwardFlux (p j) (p (j+1))

include a n

theorem split_fraction (j : ℕ) (d : j < r) :
    0 < R.factor p j ∧ R.factor p j ≤ 1 ∧
      (3 ≤ B.deg (D.ty (p (j+1))) → R.factor p j < 1) := by
  have b := R.forward_bound (a j d.le) (a (j+1) d) (n j d)
  have v := (R.limit_h (a (j+1) d)).2
  have q := v.trans_le b.1
  exact ⟨div_pos v q,(div_le_one q).mpr b.1,fun t => (div_lt_one q).mpr (b.2 t)⟩

theorem product_identity :
    ∏ j ∈ Finset.range r, ‖R.h (p j) (p (j+1))‖^2 =
      (R.h (p 0) (p 1)).im / (R.h (p r) (p (r+1))).im *
        ∏ j ∈ Finset.range r, R.factor p j := by
  apply telescope_flux (fun j => ‖R.h (p j) (p (j+1))‖^2)
    (fun j => (R.h (p j) (p (j+1))).im) (fun j => R.forwardFlux (p j) (p (j+1))) r
    (fun j b => (R.limit_h (a j b)).2) (fun j b => R.flux (a j b.le))
  intro j b
  exact (R.limit_h (a (j+1) b)).2.trans_le
    (R.forward_bound (a j b.le) (a (j+1) b) (n j b)).1

theorem small_coefficients (h : D.ty (p 0) = D.ty (p r))
    (t : D.ty (p 1) = D.ty (p (r+1))) (v : ∃ j < r, 3 ≤ B.deg (D.ty (p (j+1)))) :
    ∏ j ∈ Finset.range r, ‖R.h (p j) (p (j+1))‖ < 1 := by
  have e := R.product_identity p a n
  rw [R.h_type (a 0 (Nat.zero_le _)) (a r le_rfl) h t,
    div_self (R.limit_h (a r le_rfl)).2.ne',one_mul,Finset.prod_pow] at e
  have u : ∏ j ∈ Finset.range r, R.factor p j < ∏ _j ∈ Finset.range r, (1:ℝ) := by
    refine Finset.prod_lt_prod (fun j b => (R.split_fraction p a n j
      (Finset.mem_range.mp b)).1)
      (fun j b => (R.split_fraction p a n j (Finset.mem_range.mp b)).2.1) ?_
    obtain ⟨j,b,c⟩ := v
    exact ⟨j,Finset.mem_range.mpr b,(R.split_fraction p a n j b).2.2 c⟩
  rw [Finset.prod_const_one,← e] at u
  nlinarith

end RegularEnergy
end GaussianWave

end

/-! The two exceptional sets for the finite cone type assertion.
Positivity is required only for energies in the spectrum. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set Region MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u : V} {l : ℝ} {k j : ℕ}

open Filter Topology CavitySystem

theorem cone_type_green (E : Expanding B) :
    ∃ S T : Set ℝ, S.Finite ∧ T.Finite ∧ T = D.nonregular ∧
    (∀ l ∉ S, D.finiteBoundary l ∧
      (∀ x, ContinuousAt (edgeValue (D.fullEntry x)) l) ∧
      ∀ x y, D.graph.Adj x y → ContinuousAt (edgeValue (D.cavityEntry x y)) l) ∧
    ∀ l : ℝ, (l:ℂ) ∈ spectrum ℂ D.A → l ∉ T →
      (∀ x, 0 < (edgeValue (D.fullEntry x) l).im) ∧
        ∀ x y, D.graph.Adj x y → 0 < (edgeValue (D.cavityEntry x y) l).im := by
  obtain ⟨S,s,u⟩ := D.finite_boundary_continuous E
  refine ⟨S,D.nonregular,s,D.nonregular_finite E,rfl,u,?_⟩
  intro l m n
  have h : D.IsRegular l := Classical.byContradiction fun r => n ⟨m,r⟩
  haveI : NeBot (𝓝[upper] (l:ℂ)) := (vertical_upper l).neBot
  constructor
  · intro x
    have e : edgeValue (D.fullEntry x) l = h.2.data.g x := (D.joint_diagonal h x).limUnder_eq
    rw [e]
    exact h.2.data.g_pos E x
  intro x y a
  have e : edgeValue (D.cavityEntry x y) l = h.2.data.h x y := (D.joint_cavity h a).limUnder_eq
  rw [e]
  exact (h.2.data.limit_h a).2

end GaussianWave.TypedTree

end

/-! Complex-linear pairing with arbitrary real labels on finitely
supported sources. No summability hypothesis on the labels is needed. -/
noncomputable section
namespace GaussianWave.Pairing
open TypedTree Set Polynomial
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (φ : V → ℝ) {l : ℝ}
    {u v : Waves V}

def Short (u : Waves V) : Prop := ∃ s : Finset V, ∀ x ∉ s, u x = 0

def pair (u : Waves V) := ∑' x, u x * (φ x : ℂ)

theorem Short.add (a : Short u) (b : Short v) : Short (u+v) := by
  obtain ⟨s,h⟩ := a
  obtain ⟨t,j⟩ := b
  refine ⟨s ∪ t,?_⟩
  intro x n
  change u x + v x = 0
  rw [h x (fun y => n (Finset.mem_union_left _ y)),
    j x (fun y => n (Finset.mem_union_right _ y)),add_zero]

theorem Short.smul (a : Short u) (c : ℂ) : Short (c • u) := by
  obtain ⟨s,h⟩ := a
  exact ⟨s,fun x n => show c * u x = 0 by rw [h x n,mul_zero]⟩

theorem Short.converges (a : Short u) : Summable (fun x => u x * (φ x : ℂ)) := by
  obtain ⟨s,h⟩ := a
  exact summable_of_ne_finset_zero (s := s) (fun x n => by rw [h x n,zero_mul])

theorem pair_add (a : Short u) (b : Short v) : pair φ (u+v) = pair φ u + pair φ v := by
  unfold pair
  rw [← (a.converges φ).tsum_add (b.converges φ)]
  exact tsum_congr fun x => show (u x + v x) * _ = _ by rw [add_mul]

theorem pair_smul (u : Waves V) (c : ℂ) : pair φ (c • u) = c * pair φ u := by
  unfold pair
  rw [← tsum_mul_left]
  exact tsum_congr fun x => show c * u x * _ = _ by rw [mul_assoc]

theorem short_single (x : V) : Short (unitVector x) :=
  ⟨{x},fun y n => by rw [unitVector_apply,if_neg (by simpa using n)]⟩

theorem pair_single (x : V) : pair φ (unitVector x) = (φ x : ℂ) := by
  rw [pair,tsum_eq_single x (fun y n => by simp [unitVector_apply,n])]
  simp [unitVector_apply]

theorem pair_sum {J : Type} (s : Finset J) (f : J → Waves V) (h : ∀ i, Short (f i)) :
    Short (∑ i ∈ s, f i) ∧ pair φ (∑ i ∈ s, f i) = ∑ i ∈ s, pair φ (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨∅,fun _ _ => rfl⟩,by simp [pair]⟩
  | @insert i s n ih =>
    rw [Finset.sum_insert n,Finset.sum_insert n,pair_add φ (h i) ih.1,ih.2]
    exact ⟨(h i).add ih.1,rfl⟩

theorem source_sum (a : Short u) : ∃ s : Finset V, u = ∑ x ∈ s, u x • unitVector x := by
  obtain ⟨s,h⟩ := a
  refine ⟨s,lp.ext ?_⟩
  funext x
  rw [lp.coeFn_sum,Finset.sum_apply]
  change u x = ∑ y ∈ s, u y * unitVector y x
  by_cases b : x ∈ s
  · simp [unitVector_apply,mul_ite,b]
  simp [unitVector_apply,mul_ite,b,h x b]

end GaussianWave.Pairing

end

/-! The adjacency and every complex polynomial in it are intertwined
by pairing with any solution, including nonsummable solutions. -/
noncomputable section
namespace GaussianWave.Pairing
open TypedTree Set Polynomial
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (φ : V → ℝ) {l : ℝ}
    {u v : Waves V}

def Solution (l : ℝ) := ∀ x, (∑ i, φ (D.nbr x i)) = l * φ x

theorem nbr_count (x y : V) :
    (∑ i, unitVector (D.nbr x i) y) = if D.graph.Adj x y then 1 else 0 := by
  split
  · rename_i a
    obtain ⟨i,rfl⟩ := D.nbr_onto a
    simp [unitVector_apply,(D.nbr_inj x).eq_iff]
  rename_i a
  exact Finset.sum_eq_zero fun i _ => by
    rw [unitVector_apply,if_neg (fun h : y = D.nbr x i => a (h.symm ▸ D.nbr_adj x i))]

theorem adjacency_single (x : V) :
    D.A (unitVector x) = ∑ i, unitVector (D.nbr x i) := by
  apply lp.ext
  funext y
  rw [lp.coeFn_sum,Finset.sum_apply]
  change (univ.indicator (D.op 0 (univ.indicator (unitVector x)))) y =
    ∑ i, unitVector (D.nbr x i) y
  simp only [indicator_univ,op,zero_mul,sub_zero]
  rw [nbr_count]
  have a := nbr_count D y x
  simp only [unitVector_apply,eq_comm (a := x)] at a
  simp only [unitVector_apply]
  rw [D.graph.adj_comm (u := y) (v := x)] at a
  exact a

theorem adjacent_short (b : Short u) : Short (D.A u) := by
  obtain ⟨s,e⟩ := source_sum b
  have w (x : V) : Short (D.A (unitVector x)) := by
    rw [adjacency_single]
    exact (pair_sum (fun _ => 0) _ _ (fun _ => short_single _)).1
  rw [e,map_sum]
  simp_rw [map_smul]
  exact (pair_sum (fun _ => 0) _ _ (fun x => (w x).smul _)).1

variable {D φ} (j : Solution D φ l)
include j

theorem Solution.adjacent (b : Short u) :
    pair φ (D.A u) = (l:ℂ) * pair φ u := by
  obtain ⟨s,e⟩ := source_sum b
  have w (x : V) : Short (D.A (unitVector x)) := adjacent_short D (short_single _)
  rw [e,map_sum]
  simp_rw [map_smul]
  rw [(pair_sum φ _ _ (fun x => (w x).smul _)).2,
    (pair_sum φ _ _ (fun x => (short_single x).smul _)).2,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [pair_smul,pair_smul,adjacency_single,
    (pair_sum φ _ _ (fun _ => short_single _)).2]
  simp_rw [pair_single,← Complex.ofReal_sum,j x,Complex.ofReal_mul]
  ring

theorem Solution.polynomial (b : Short u) (p : ℂ[X]) :
    Short (aeval D.A p u) ∧ pair φ (aeval D.A p u) = p.eval (l:ℂ) * pair φ u := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C,ContinuousLinearMap.algebraMap_apply,eval_C,pair_smul]
    exact ⟨b.smul _,rfl⟩
  | add p q ih jh =>
    rw [map_add,ContinuousLinearMap.add_apply,eval_add,pair_add _ ih.1 jh.1,ih.2,jh.2,add_mul]
    exact ⟨ih.1.add jh.1,rfl⟩
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ X,map_mul,aeval_X,ContinuousLinearMap.mul_apply,
      eval_mul,eval_X,j.adjacent ih.1,ih.2,mul_assoc]
    exact ⟨adjacent_short D ih.1,rfl⟩

end GaussianWave.Pairing

end

/-! The common-denominator space inside complex ℓ². Denominators must
be nonvanishing on the actual operator spectrum. -/
noncomputable section
namespace GaussianWave.Pairing
open TypedTree Set Polynomial
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (φ : V → ℝ) {l : ℝ}
    {u v : Waves V}

def Admissible (q : ℂ[X]) := ∀ z ∈ spectrum ℂ D.A, q.eval z ≠ 0

theorem invertible {q : ℂ[X]} (h : Admissible D q) : IsUnit (aeval D.A q) := by
  haveI : Nontrivial (Waves V →L[ℂ] Waves V) := by
    obtain ⟨x⟩ := D.tree.isConnected.nonempty
    refine ⟨0,1,fun e => ?_⟩
    have t := congrArg (fun f : Waves V →L[ℂ] Waves V => (f (unitVector x)) x) e
    change (0:ℂ) = unitVector x x at t
    simp [unitVector_apply] at t
  rw [← spectrum.zero_notMem_iff ℂ,spectrum.map_polynomial_aeval]
  rintro ⟨z,m,t⟩
  exact h z m t

theorem short_polynomial (j : Short u) (q : ℂ[X]) : Short (aeval D.A q u) := by
  have p : Solution D (fun _ => 0) 0 := by intro x; simp
  exact (p.polynomial j q).1

theorem product_apply (p q : ℂ[X]) (u : Waves V) :
    aeval D.A (p*q) u = aeval D.A p (aeval D.A q u) := by
  rw [map_mul,ContinuousLinearMap.mul_apply]

variable {D}

theorem Admissible.mul {p q : ℂ[X]} (a : Admissible D p) (b : Admissible D q) :
    Admissible D (p*q) := fun z h => by
  rw [eval_mul]
  exact mul_ne_zero (a _ h) (b _ h)

variable (D)

theorem one_good : Admissible D 1 := fun _ _ => by simp

def domain : Submodule ℂ (Waves V) where
  carrier := {u | ∃ q, Admissible D q ∧ Short (aeval D.A q u)}
  zero_mem' := ⟨1,one_good D,by rw [map_zero]; exact ⟨∅,fun _ _ => rfl⟩⟩
  add_mem' := by
    rintro u v ⟨q,a,b⟩ ⟨p,c,d⟩
    refine ⟨p*q,c.mul a,?_⟩
    rw [map_add,product_apply,mul_comm p q,product_apply]
    exact (short_polynomial D b p).add (short_polynomial D d q)
  smul_mem' := by
    rintro c u ⟨p,a,b⟩
    exact ⟨p,a,by rw [map_smul]; exact b.smul c⟩

def fraction (q : ℂ[X]) (u : Waves V) := Ring.inverse (aeval D.A q) u

theorem clear_denominator {q : ℂ[X]} (h : Admissible D q) (u : Waves V) :
    aeval D.A q (fraction D q u) = u := by
  rw [fraction,← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ (invertible D h)]
  rfl

theorem in_domain (u : Waves V) : u ∈ domain D ↔
    ∃ q v, Admissible D q ∧ Short v ∧ fraction D q v = u := by
  constructor
  · rintro ⟨q,a,b⟩
    refine ⟨q,_,a,b,?_⟩
    rw [fraction,← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel _ (invertible D a)]
    rfl
  rintro ⟨q,v,a,b,rfl⟩
  exact ⟨q,a,by rw [clear_denominator D a]; exact b⟩

theorem finite_mem (a : Short u) : u ∈ domain D :=
  ⟨1,one_good D,by rw [map_one]; exact a⟩

end GaussianWave.Pairing

end

/-! Independence of the representation, linearity, and intertwining. -/
noncomputable section
namespace GaussianWave.Pairing
open TypedTree Set Polynomial
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (φ : V → ℝ) {l : ℝ}
    {u v : Waves V}

def cleared (l : ℝ) (u : Waves V) (q : ℂ[X]) :=
  pair φ (aeval D.A q u) / q.eval (l:ℂ)

theorem witness (u : domain D) : ∃ q, Admissible D q ∧ Short (aeval D.A q u.val) := u.property

def value (l : ℝ) (u : domain D) := cleared D φ l u.val (witness D u).choose

variable {D φ} (M : Solution D φ l) (L : (l:ℂ) ∈ spectrum ℂ D.A)
include M L

theorem independent {p q : ℂ[X]} (a : Admissible D p) (b : Admissible D q)
    (c : Short (aeval D.A p u)) (d : Short (aeval D.A q u)) :
    cleared D φ l u p = cleared D φ l u q := by
  rw [cleared,cleared,div_eq_div_iff (a _ L) (b _ L),mul_comm _ (q.eval _),mul_comm _ (p.eval _),
    ← (M.polynomial c q).2,← (M.polynomial d p).2,← product_apply,← product_apply,mul_comm]

theorem via (u : domain D) {q : ℂ[X]} (a : Admissible D q)
    (c : Short (aeval D.A q u.val)) :
    value D φ l u = pair φ (aeval D.A q u.val) / q.eval (l:ℂ) :=
  independent M L (witness D u).choose_spec.1 a (witness D u).choose_spec.2 c

def extend (M : Solution D φ l) (L : (l:ℂ) ∈ spectrum ℂ D.A) : domain D →ₗ[ℂ] ℂ where
  toFun := value D φ l
  map_add' u v := by
    obtain ⟨q,a,b⟩ := witness D u
    obtain ⟨p,c,d⟩ := witness D v
    have t : Short (aeval D.A (p*q) u.val) := by
      rw [product_apply]; exact short_polynomial D b p
    have s : Short (aeval D.A (p*q) v.val) := by
      rw [mul_comm,product_apply]; exact short_polynomial D d q
    have j : Short (aeval D.A (p*q) (u+v).val) := by
      rw [Submodule.coe_add,map_add]; exact t.add s
    rw [via M L _ (c.mul a) j,via M L _ (c.mul a) t,via M L _ (c.mul a) s,
      Submodule.coe_add,map_add,pair_add φ t s,add_div]
  map_smul' r u := by
    obtain ⟨q,a,b⟩ := witness D u
    have j : Short (aeval D.A q (r • u).val) := by
      rw [Submodule.coe_smul_of_tower,map_smul]; exact b.smul r
    rw [via M L _ a j,via M L _ a b,Submodule.coe_smul_of_tower,map_smul,pair_smul,
      RingHom.id_apply,smul_eq_mul,mul_div_assoc]

theorem extend_short (a : Short u) : extend M L ⟨u,finite_mem D a⟩ = pair φ u := by
  change value D φ l _ = _
  rw [via M L _ (one_good D) (by rw [map_one]; exact a),map_one,eval_one,div_one]
  rfl

theorem extend_fraction {q : ℂ[X]} (a : Admissible D q) (b : Short u) :
    extend M L ⟨fraction D q u,(in_domain D _).mpr ⟨q,u,a,b,rfl⟩⟩ =
      pair φ u / q.eval (l:ℂ) := by
  have e := clear_denominator D a u
  change value D φ l _ = _
  rw [via M L _ a (show Short (aeval D.A q (fraction D q u)) by rwa [e])]
  simp only [e]

omit M L in
theorem adj_commute (q : ℂ[X]) (u : Waves V) :
    aeval D.A q (D.A u) = D.A (aeval D.A q u) := by
  have e := product_apply D q X u
  rw [aeval_X,mul_comm,product_apply,aeval_X] at e
  exact e.symm

omit M L in
theorem adj_mem (u : domain D) : D.A u.val ∈ domain D := by
  obtain ⟨p,a,b⟩ := witness D u
  exact ⟨p,a,by rw [adj_commute]; exact adjacent_short D b⟩

theorem intertwines (u : domain D) :
    extend M L ⟨D.A u.val,adj_mem u⟩ = (l:ℂ) * extend M L u := by
  obtain ⟨p,a,b⟩ := witness D u
  have t : Short (aeval D.A p (D.A u.val)) := by rw [adj_commute]; exact adjacent_short D b
  change value D φ l _ = _ * value D φ l u
  rw [via M L _ a t,via M L _ a b]
  simp only [adj_commute,M.adjacent b,mul_div_assoc]

end GaussianWave.Pairing

end

/-! The sign for the manuscript's complex-linear convention is −iη. -/
noncomputable section
namespace GaussianWave.Pairing
open TypedTree Set Polynomial
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (φ : V → ℝ) {l : ℝ}
    {u v : Waves V}

def green (z : ℂ) (u : Waves V) := -resolvent D.A z u

variable {z : ℂ}

theorem green_solve (p : 0 < z.im) (u : Waves V) :
    D.A (green D z u) - z • green D z u = u := by
  have h := Ring.mul_inverse_cancel _ (spectrum.notMem_iff.mp (D.outside_spectrum univ p))
  have e := congrArg (fun L : Waves V →L[ℂ] Waves V => L u) h
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.algebraMap_apply,ContinuousLinearMap.one_apply] at e
  rw [green,map_neg,smul_neg,neg_sub_neg]
  exact e

theorem resolvent_denominator (p : 0 < z.im) : Admissible D (X - C z) := by
  intro w hw
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun e => D.outside_spectrum univ p (e ▸ hw))

theorem clears_green (p : 0 < z.im) (u : Waves V) :
    aeval D.A (X - C z) (green D z u) = u := by
  rw [map_sub,aeval_X,aeval_C,ContinuousLinearMap.sub_apply,ContinuousLinearMap.algebraMap_apply]
  exact green_solve D p u

theorem green_mem (p : 0 < z.im) (a : Short u) : green D z u ∈ domain D :=
  ⟨_,resolvent_denominator D p,by rwa [clears_green D p]⟩

variable {D φ} (M : Solution D φ l) (L : (l:ℂ) ∈ spectrum ℂ D.A)
include M L

theorem extend_resolvent (p : 0 < z.im) (a : Short u) :
    extend M L ⟨green D z u,green_mem D p a⟩ = pair φ u / ((l:ℂ)-z) := by
  change value D φ l _ = _
  rw [via M L _ (resolvent_denominator D p) (show Short (aeval D.A (X - C z) (green D z u))
    by rwa [clears_green D p])]
  simp only [clears_green D p,eval_sub,eval_X,eval_C]

variable {η : ℝ} (b : 0 < η)

theorem recover_source (b : 0 < η) (a : Short u) :
    (-Complex.I * η) * extend M L ⟨green D (spectralPoint l η) u,
      green_mem D (by simpa using b) a⟩ = pair φ u := by
  have p : 0 < (spectralPoint l η).im := by simpa using b
  have n : (l:ℂ) - spectralPoint l η ≠ 0 :=
    sub_ne_zero.mpr (fun e => D.outside_spectrum univ p (e ▸ L))
  rw [extend_resolvent M L p a,show -Complex.I * (η:ℂ) = (l:ℂ) - spectralPoint l η by
    unfold spectralPoint; ring,mul_div_cancel₀ _ n]

theorem recover_label (b : 0 < η) (x : V) :
    (-Complex.I * η) * extend M L ⟨D.column univ (spectralPoint l η) x,
      green_mem D (z := spectralPoint l η) (by simpa using b) (short_single x)⟩ = (φ x : ℂ) :=
  (recover_source M L b (short_single x)).trans (pair_single φ x)

end GaussianWave.Pairing

end
