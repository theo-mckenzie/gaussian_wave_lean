import GaussianWave.WaveConstruction
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Green's identity on the infinite typed tree

The adjacency operator is symmetric for the complex bilinear pairing.
We justify the double sum using square summability and the degree bound.
This gives the resolvent reciprocity and deletion identities without an
assumed matrix inverse formula.
-/

noncomputable section
namespace GaussianWave
open SimpleGraph SimpleGraph.Walk Filter Set

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {x y z : V} {f g : V → ℂ}

def SquareSum (u : V → ℂ) := Summable (fun x => ‖u x‖ ^ 2)

theorem square_mul (a b : ℂ) : ‖a*b‖ ≤ ‖a‖^2 + ‖b‖^2 := by
  rw [norm_mul]
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem SquareSum.mul (hf : SquareSum f) (hg : SquareSum g) :
    Summable (fun x => f x * g x) :=
  Summable.of_norm_bounded (Summable.add hf hg) fun _ => square_mul _ _

namespace TypedTree
variable (D : TypedTree B V)

def op (w : ℂ) (u : V → ℂ) (x : V) := (∑ i, u (D.nbr x i)) - w * u x

theorem sum_neighbors {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    (x : V) (p : V → R) :
    (∑' y, (D.graph.neighborSet x).indicator p y) = ∑ i, p (D.nbr x i) := by
  rw [← tsum_subtype]
  exact ((D.slots (x := x) rfl).tsum_eq (fun y => p y.val)).symm.trans (tsum_fintype _)

def edgeMass (f : V → ℂ) (p : V × V) : ℝ :=
  (D.graph.neighborSet p.1).indicator (fun _ => ‖f p.1‖^2) p.2

theorem mass_summable (hf : SquareSum f) : Summable (D.edgeMass f) := by
  have hn : 0 ≤ D.edgeMass f :=
    fun p => indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [summable_prod_of_nonneg hn]
  constructor
  · intro x
    haveI := Fintype.ofEquiv _ (D.slots (x := x) rfl)
    exact summable_subtype_iff_indicator.mp Summable.of_finite
  · simp only [edgeMass, sum_neighbors, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    let m := Finset.univ.sup B.deg
    apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      _ (Summable.mul_left (m:ℝ) hf)
    intro x
    have h : B.deg (D.ty x) ≤ m := Finset.le_sup (Finset.mem_univ _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)

def arc (f g : V → ℂ) (p : V × V) :=
  (D.graph.neighborSet p.1).indicator (fun y => f p.1 * g y) p.2

theorem arc_summable (hf : SquareSum f) (hg : SquareSum g) : Summable (D.arc f g) := by
  have h := (D.mass_summable hf).add
    ((Equiv.prodComm V V).summable_iff.mpr (D.mass_summable hg))
  apply Summable.of_norm_bounded h
  rintro ⟨x,y⟩
  change ‖D.arc f g (x,y)‖ ≤ D.edgeMass f (x,y) + D.edgeMass g (y,x)
  by_cases ha : D.graph.Adj x y
  · simp only [arc, edgeMass, indicator_of_mem (show y ∈ D.graph.neighborSet x from ha),
      indicator_of_mem (show x ∈ D.graph.neighborSet y from ha.symm)]
    exact square_mul _ _
  · have he : x ∉ D.graph.neighborSet y := fun e => ha (D.graph.symm e)
    simp only [arc, edgeMass, indicator_of_notMem (show y ∉ D.graph.neighborSet x from ha),
      indicator_of_notMem he, norm_zero, add_zero, le_refl]

theorem arc_flip (f g : V → ℂ) (x y : V) : D.arc f g (x,y) = D.arc g f (y,x) := by
  by_cases ha : D.graph.Adj x y
  · simp only [arc, indicator_of_mem (show y ∈ D.graph.neighborSet x from ha),
      indicator_of_mem (show x ∈ D.graph.neighborSet y from ha.symm), mul_comm]
  · have he : x ∉ D.graph.neighborSet y := fun e => ha (D.graph.symm e)
    simp only [arc, indicator_of_notMem (show y ∉ D.graph.neighborSet x from ha),
      indicator_of_notMem he]

theorem pair_op (hf : SquareSum f) (hg : SquareSum g) (w : ℂ) :
    (∑' x, f x * D.op w g x) =
      (∑' p, D.arc f g p) - w * ∑' x, f x * g x := by
  have ha := D.arc_summable hf hg
  have e (x) : f x * D.op w g x = (∑' y, D.arc f g (x,y)) - w * (f x * g x) := by
    rw [op, mul_sub, Finset.mul_sum, mul_left_comm (f x) w]
    simp only [arc, D.sum_neighbors]
  simp_rw [e]
  rw [ha.tsum_prod, ha.prod.tsum_sub ((hf.mul hg).mul_left w), tsum_mul_left]

theorem green_identity (hf : SquareSum f) (hg : SquareSum g) (w : ℂ) :
    (∑' x, f x * D.op w g x) = (∑' x, g x * D.op w f x) := by
  rw [D.pair_op hf hg, D.pair_op hg hf]
  have e : (∑' p, D.arc f g p) = ∑' p, D.arc g f p := by
    rw [← (Equiv.prodComm V V).tsum_eq (D.arc g f)]
    exact tsum_congr fun p => D.arc_flip _ _ _ _
  simp_rw [e, mul_comm (f _) (g _)]

end TypedTree
end GaussianWave

end

/-!
# Green columns and deleted cones

A column is a square-summable solution of the point-source equation.
A cone column solves the equation on its cone, with zero extension
elsewhere. The equation at the deleted vertex is proven separately.
-/

noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Filter Set
open scoped Classical

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
    {x y z u v : V} {w : ℂ} {f g : V → ℂ}
    (D : TypedTree B V)

def cone (x y : V) := {z | x ∉ (D.path y z).support}

theorem cone_root (h : D.graph.Adj x y) : y ∈ D.cone x y := by
  simp [cone, D.path_self, h.ne]

theorem cone_deleted (x y : V) : x ∉ D.cone x y :=
  fun h => h (D.path y x).end_mem_support

theorem cone_neighbor (h : D.graph.Adj x y) (ha : D.graph.Adj x u) (hne : u ≠ y) :
    u ∉ D.cone x y := by
  have e : D.path y u = cons h.symm (cons ha nil) :=
    D.path_eq ((IsPath.nil.cons (by simpa using ha.ne)).cons (by simp [h.ne.symm, hne.symm]))
  simp [cone, e]

theorem cone_extend (h : D.graph.Adj u v) (hn : v ≠ x) (hu : u ∈ D.cone x y) :
    v ∈ D.cone x y := by
  have sub := D.path_subset ((D.path y u).append (cons h nil))
  intro hx
  have ha := sub hx
  rw [mem_support_append_iff] at ha
  rcases ha with h₁ | h₂
  · exact hu h₁
  · have e : x ≠ u := fun e => hu (e.symm ▸ (D.path y u).end_mem_support)
    simp [e, hn.symm] at h₂

structure FullColumn (w : ℂ) (x : V) (f : V → ℂ) : Prop where
  square : SquareSum f
  point : ∀ z, D.op w f z = if z = x then 1 else 0

structure ConeColumn (w : ℂ) (x y : V) (f : V → ℂ) : Prop where
  square : SquareSum f
  outside : ∀ z ∉ D.cone x y, f z = 0
  point : ∀ z ∈ D.cone x y, D.op w f z = if z = y then 1 else 0

variable {D}

theorem FullColumn.test (H : D.FullColumn w x f) (g : V → ℂ) :
    (∑' z, g z * D.op w f z) = g x := by
  rw [tsum_eq_single x, H.point, if_pos rfl, mul_one]
  intro z hz
  rw [H.point, if_neg hz, mul_zero]

theorem FullColumn.symmetric (H : D.FullColumn w x f) (J : D.FullColumn w y g) : f y = g x := by
  rw [← J.test f, ← H.test g]
  exact D.green_identity H.square J.square w

theorem ConeColumn.deleted (H : D.ConeColumn w x y f) (h : D.graph.Adj x y) :
    D.op w f x = f y := by
  obtain ⟨i, hi⟩ := D.nbr_onto h
  rw [op, H.outside _ (D.cone_deleted _ _), mul_zero, sub_zero, Finset.sum_eq_single_of_mem i
    (Finset.mem_univ _), hi]
  intro j _ hj
  apply H.outside
  exact D.cone_neighbor h (D.nbr_adj _ _) (fun he => hj (D.nbr_inj _ (he.trans hi.symm)))

theorem ConeColumn.elsewhere (H : D.ConeColumn w x y f)
    (hz : z ≠ x) (hy : z ≠ y) : D.op w f z = 0 := by
  by_cases hc : z ∈ D.cone x y
  · rw [H.point z hc, if_neg hy]
  rw [op, H.outside z hc, mul_zero, sub_zero]
  exact Finset.sum_eq_zero fun i _ => H.outside _
    (fun hn => hc (D.cone_extend (D.nbr_adj z i).symm hz hn))

theorem ConeColumn.test (H : D.ConeColumn w x y f) (h : D.graph.Adj x y) (g : V → ℂ) :
    (∑' z, g z * D.op w f z) = g y + f y * g x := by
  rw [tsum_eq_sum (s := {x,y}), Finset.sum_pair h.ne, H.deleted h,
    H.point y (D.cone_root h), if_pos rfl, mul_one, mul_comm, add_comm]
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  rw [H.elsewhere hz.1 hz.2, mul_zero]

/-- Cut-vertex identity on the full tree, including the deleted coordinate. -/
theorem ConeColumn.cut (H : D.ConeColumn w x y f) (h : D.graph.Adj x y)
    (J : D.FullColumn w z g) : f z = g y + f y * g x := by
  rw [← J.test f, ← H.test h g]
  exact D.green_identity H.square J.square w

theorem ConeColumn.factor (H : D.ConeColumn w x y f) (h : D.graph.Adj x y)
    (J : D.FullColumn w z g) (hz : z ∉ D.cone x y) : g y = -f y * g x := by
  have he := H.cut h J
  rw [H.outside _ hz] at he
  linear_combination -he

theorem ConeColumn.diagonal (H : D.ConeColumn w x y f) (h : D.graph.Adj x y)
    (J : D.FullColumn w y g) : f y = g y + f y * g x :=
  H.cut h J

structure Resolvents (D : TypedTree B V) (w : ℂ) (G : V → V → ℂ) (F : V → V → V → ℂ) : Prop where
  full : ∀ x, D.FullColumn w x (G x)
  cut : ∀ x y, D.graph.Adj x y → D.ConeColumn w x y (F x y)

namespace Resolvents
variable {G : V → V → ℂ} {F : V → V → V → ℂ} (R : D.Resolvents w G F)
include R

theorem along (h : D.graph.Adj x y) (he : D.path y z = cons h.symm (D.path x z)) :
    G z y = -F x y y * G z x :=
  (R.cut x y h).factor h (R.full z) (by simp [cone, he, start_mem_support])

theorem adjacent (h : D.graph.Adj x y) : G x y = -F x y y * G x x :=
  (R.cut x y h).factor h (R.full x) (D.cone_deleted _ _)

theorem diagonal (x : V) :
    G x x * (-w - ∑ i, F x (D.nbr x i) (D.nbr x i)) = 1 := by
  have e := (R.full x).point x
  rw [op, if_pos rfl] at e
  simp_rw [fun i => R.adjacent (D.nbr_adj x i), ← Finset.sum_mul,
    Finset.sum_neg_distrib] at e
  linear_combination e

theorem deleted (x : V) (i : Fin (B.deg (D.ty x))) :
    F (D.nbr x i) x x * (-w - ∑ j ∈ Finset.univ.erase i, F x (D.nbr x j) (D.nbr x j)) = 1 := by
  let L := -w - ∑ j, F x (D.nbr x j) (D.nbr x j)
  let c := F x (D.nbr x i) (D.nbr x i)
  let b := F (D.nbr x i) x x
  have h := D.nbr_adj x i
  have e := (R.cut _ _ h.symm).diagonal h.symm (R.full x)
  rw [R.adjacent h] at e
  have q : b * (L + c) = 1 := by
    have r : G x x * L = 1 := R.diagonal x
    change b = G x x + b * (-c * G x x) at e
    linear_combination L * e + (1-b*c) * r
  have t : L + c = -w - ∑ j ∈ Finset.univ.erase i, F x (D.nbr x j) (D.nbr x j) := by
    unfold L c
    rw [← Finset.add_sum_erase _ (fun j => F x (D.nbr x j) (D.nbr x j)) (Finset.mem_univ i)]
    ring
  rw [t] at q
  exact q

end Resolvents
end GaussianWave.TypedTree

end

/-!
# Type invariance of full and cavity diagonal values

These are consequences of the equations and the graph symmetries, even
before passing to boundary values.
-/

noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Filter Set
open scoped Classical

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
    {x y z u v : V} {w : ℂ} {f g : V → ℂ}
    (D : TypedTree B V)

theorem op_map (w : ℂ) (e : D.graph ≃g D.graph) (f : V → ℂ) (x : V) :
    D.op w (f ∘ e) x = D.op w f (e x) := by
  unfold op
  apply congrArg (fun z => z - w * f (e x))
  let a := D.slots (x := x) rfl
  let b := D.slots (x := e x) rfl
  apply Fintype.sum_equiv (a.trans ((e.mapNeighborSet x).trans b.symm))
  intro i
  change f (e (a i).val) = f (b (b.symm ((e.mapNeighborSet x) (a i)))).val
  rw [Equiv.apply_symm_apply]
  rfl

theorem cone_map (e : D.graph ≃g D.graph) (x y z : V) :
    e z ∈ D.cone (e x) (e y) ↔ z ∈ D.cone x y := by
  have h : D.path (e y) (e z) = (D.path y z).map e.toHom :=
    D.path_eq (map_isPath_of_injective (f := e.toHom) e.injective (D.simple _ _))
  simp only [cone, mem_setOf_eq, h, Walk.support_map, List.mem_map]
  apply not_congr
  constructor
  · rintro ⟨u, hu, he⟩
    exact (e.injective he) ▸ hu
  · intro hx
    exact ⟨x, hx, rfl⟩

variable {D}

theorem FullColumn.pull (e : D.graph ≃g D.graph) (H : D.FullColumn w (e x) f) :
    D.FullColumn w x (f ∘ e) where
  square := Summable.comp_injective H.square e.injective
  point z := by
    rw [op_map, H.point]
    simp only [e.injective.eq_iff]

theorem ConeColumn.pull (e : D.graph ≃g D.graph) (H : D.ConeColumn w (e x) (e y) f) :
    D.ConeColumn w x y (f ∘ e) where
  square := Summable.comp_injective H.square e.injective
  outside z hz := H.outside _ (mt (D.cone_map e _ _ _).mp hz)
  point z hz := by
    rw [op_map, H.point _ ((D.cone_map e _ _ _).mpr hz)]
    simp only [e.injective.eq_iff]

theorem ConeColumn.unique_diagonal (hf : D.ConeColumn w x y f) (hg : D.ConeColumn w x y g)
    (h : D.graph.Adj x y) : f y = g y := by
  have he := D.green_identity hf.square hg.square w
  rw [hg.test h, hf.test h, hf.outside _ (D.cone_deleted _ _),
    hg.outside _ (D.cone_deleted _ _), mul_zero, mul_zero, add_zero, add_zero] at he
  exact he

namespace Resolvents
variable {G : V → V → ℂ} {F : V → V → V → ℂ} (R : D.Resolvents w G F)
include R

theorem diagonal_type (h : D.ty x = D.ty y) : G x x = G y y := by
  obtain ⟨e, _, he⟩ := D.move_star h (x := x) (y := y) rfl
  have hr : e x = y := he none
  have hG : D.FullColumn w (e x) (G y) := by rw [hr]; exact R.full y
  have eq := (R.full x).symmetric (hG.pull e)
  simpa only [Function.comp_apply, hr] using eq

theorem cavity_type (h : D.graph.Adj x y) (h' : D.graph.Adj u v)
    (hx : D.ty x = D.ty u) (hy : D.ty y = D.ty v) : F x y y = F u v v := by
  obtain ⟨e, _, he, he'⟩ := D.move_edge h h' hx.symm hy.symm
  have hc : D.ConeColumn w (e x) (e y) (F u v) := by rw [he, he']; exact R.cut u v h'
  have eq := (R.cut x y h).unique_diagonal (hc.pull e) h
  simpa only [Function.comp_apply, he'] using eq

end Resolvents
end GaussianWave.TypedTree

end

/-!
# Regular energy in terms of boundary limits of the Green columns

At positive imaginary part we use square-summable full and cone columns
solving the point-source equations. Only diagonal limits and positivity
of the cavity limits are specified. The full and deleted scalar equations
at the boundary follow by finite sums and uniqueness of limits.
-/

noncomputable section
namespace GaussianWave
open SimpleGraph SimpleGraph.Walk Filter Set Topology
open scoped Classical

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {x y z : V} {a b : T} {l : ℝ} {D : TypedTree B V}

def spectralPoint (l t : ℝ) : ℂ := l + t * Complex.I

theorem spectral_boundary (l : ℝ) : Tendsto (spectralPoint l) (𝓝[>] 0) (𝓝 (l:ℂ)) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa [spectralPoint] using (h.ofReal.mul_const Complex.I).const_add (l:ℂ)

structure RegularEnergy (D : TypedTree B V) (l : ℝ) where
  G : ℝ → V → V → ℂ
  F : ℝ → V → V → V → ℂ
  columns : ∀ t, 0 < t → D.Resolvents (spectralPoint l t) (G t) (F t)
  diagonal : ∀ x, ∃ g, Tendsto (fun t => G t x x) (𝓝[>] 0) (𝓝 g)
  cavity : ∀ x y, D.graph.Adj x y →
    ∃ h : ℂ, Tendsto (fun t => F t x y y) (𝓝[>] 0) (𝓝 h) ∧ 0 < h.im

namespace RegularEnergy
variable (R : RegularEnergy D l)

def g (x : V) := limUnder (𝓝[>] (0:ℝ)) (fun t => R.G t x x)
def h (x y : V) := limUnder (𝓝[>] (0:ℝ)) (fun t => R.F t x y y)
def K (x y : V) := limUnder (𝓝[>] (0:ℝ)) (fun t => (R.G t x y).im)

theorem limit_g (x : V) : Tendsto (fun t => R.G t x x) (𝓝[>] 0) (𝓝 (R.g x)) := by
  obtain ⟨g, hg⟩ := R.diagonal x
  rw [RegularEnergy.g, hg.limUnder_eq]
  exact hg

theorem limit_h (ha : D.graph.Adj x y) :
    Tendsto (fun t => R.F t x y y) (𝓝[>] 0) (𝓝 (R.h x y)) ∧ 0 < (R.h x y).im := by
  obtain ⟨v, h, hp⟩ := R.cavity x y ha
  rw [RegularEnergy.h, h.limUnder_eq]
  exact ⟨h, hp⟩

theorem g_type (hx : D.ty x = D.ty y) : R.g x = R.g y := by
  apply tendsto_nhds_unique_of_eventuallyEq (R.limit_g x) (R.limit_g y)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (R.columns t ht).diagonal_type hx

theorem h_type {u v : V} (ha : D.graph.Adj x y) (hb : D.graph.Adj u v)
    (hx : D.ty x = D.ty u) (hy : D.ty y = D.ty v) : R.h x y = R.h u v := by
  apply tendsto_nhds_unique_of_eventuallyEq (R.limit_h ha).1 (R.limit_h hb).1
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (R.columns t ht).cavity_type ha hb hx hy

theorem degree_diagonal (x : V) :
    R.g x * (-(l:ℂ) - ∑ i, R.h x (D.nbr x i)) = 1 := by
  have s := tendsto_finset_sum Finset.univ (fun i _ => (R.limit_h (D.nbr_adj x i)).1)
  apply tendsto_nhds_unique_of_eventuallyEq ((R.limit_g x).mul
    ((spectral_boundary l).neg.sub s)) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (R.columns t ht).diagonal x

theorem degree_deleted (x : V) (i : Fin (B.deg (D.ty x))) :
    R.h (D.nbr x i) x * (-(l:ℂ) - ∑ j ∈ Finset.univ.erase i, R.h x (D.nbr x j)) = 1 := by
  have s := tendsto_finset_sum (Finset.univ.erase i) (fun j _ => (R.limit_h (D.nbr_adj x j)).1)
  apply tendsto_nhds_unique_of_eventuallyEq (((R.limit_h (D.nbr_adj x i).symm).1).mul
    ((spectral_boundary l).neg.sub s)) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (R.columns t ht).deleted x i

/-- Unused type pairs may be assigned any value. -/
def typedH (a b : T) : ℂ :=
  if he : ∃ p : V × V, D.graph.Adj p.1 p.2 ∧ D.ty p.1 = a ∧ D.ty p.2 = b
  then R.h he.choose.1 he.choose.2 else 0

theorem typedH_eq (ha : D.graph.Adj x y) (hx : D.ty x = a) (hy : D.ty y = b) :
    R.typedH a b = R.h x y := by
  have he : ∃ p : V × V, D.graph.Adj p.1 p.2 ∧ D.ty p.1 = a ∧ D.ty p.2 = b := ⟨(x,y), ha, hx, hy⟩
  rw [typedH, dif_pos he]
  exact R.h_type he.choose_spec.1 ha (he.choose_spec.2.1.trans hx.symm)
    (he.choose_spec.2.2.trans hy.symm)

variable (E : Expanding B)

theorem typed_diagonal (x : V) :
    R.g x * (-(l:ℂ) - ∑ i, R.typedH (D.ty x) (B.dst (D.ty x) i)) = 1 := by
  simp_rw [fun i => R.typedH_eq (D.nbr_adj x i) rfl (D.nbr_ty x i)]
  exact R.degree_diagonal x

theorem typed_deleted (x : V) (i : Fin (B.deg (D.ty x))) :
    R.typedH (B.dst (D.ty x) i) (D.ty x) *
    (-(l:ℂ) - ∑ j ∈ Finset.univ.erase i, R.typedH (D.ty x) (B.dst (D.ty x) j)) = 1 := by
  simp_rw [fun j => R.typedH_eq (D.nbr_adj x j) rfl (D.nbr_ty x j),
    R.typedH_eq (D.nbr_adj x i).symm (D.nbr_ty x i) rfl]
  exact R.degree_deleted x i

def boundary : Boundary B l where
  g a := R.g (D.root E a)
  h := R.typedH
  positive a i := by
    let v := D.root E a
    have h := D.root_type E a
    have ha : D.graph.Adj v (D.site h (some i)) := (D.slots h i).property
    rw [R.typedH_eq ha h (D.slot_type h i)]
    exact (R.limit_h ha).2
  diagonal a := by
    have h := R.typed_diagonal (D.root E a)
    generalize hv : D.root E a = v at h ⊢
    have ht : D.ty v = a := hv ▸ D.root_type E a
    subst a
    exact h
  deleted a := by
    obtain ⟨x,hx⟩ := D.types_onto E a
    subst a
    exact R.typed_deleted x

theorem boundary_g (x : V) : (R.boundary E).g (D.ty x) = R.g x :=
  R.g_type (D.root_type E _)

theorem boundary_h (ha : D.graph.Adj x y) : (R.boundary E).h (D.ty x) (D.ty y) = R.h x y :=
  R.typedH_eq ha rfl rfl

end RegularEnergy
end GaussianWave

end

/-!
# The star comparison at regular energies

K is literally the boundary limit of the imaginary part of the
resolvent entry. The proof establishes existence of each off-diagonal
limit, constructs the wave, proves admissibility, and characterizes
equality at radius zero.
-/

noncomputable section
namespace GaussianWave
open SimpleGraph SimpleGraph.Walk Filter Set Topology MeasureTheory ProbabilityTheory

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
    {D : TypedTree B V} {l : ℝ} {x y : V}

namespace RegularEnergy
variable (R : RegularEnergy D l) (E : Expanding B)

theorem path_limit (p : D.graph.Walk x y) (hp : p.IsPath) :
    Tendsto (fun t => R.G t y x) (𝓝[>] 0) (𝓝 (D.green (R.boundary E) y x)) := by
  induction p with
  | @nil u =>
    rw [D.green_self, TypedTree.diagonal, R.boundary_g]
    exact R.limit_g _
  | @cons u v z ha q ih =>
    have e : D.path u z = cons ha (D.path v z) := by
      rw [D.path_eq hp, D.path_eq hp.of_cons]
    rw [D.green_symm, D.green_branch _ ha e, D.green_symm _ v z,
      TypedTree.cavity, R.boundary_h E ha.symm]
    apply ((R.limit_h ha.symm).1.neg.mul (ih hp.of_cons)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((R.columns t ht).along ha.symm e).symm

theorem green_limit (x y : V) :
    Tendsto (fun t => R.G t x y) (𝓝[>] 0) (𝓝 (D.green (R.boundary E) x y)) :=
  R.path_limit E (D.path y x) (D.simple y x)

theorem kernel_eq : R.K = D.kernel (R.boundary E) := by
  funext x y
  exact (Complex.continuous_im.continuousAt.tendsto.comp (R.green_limit E x y)).limUnder_eq

include E in
theorem covariance_limit (x y : V) :
    Tendsto (fun t => (R.G t x y).im) (𝓝[>] 0) (𝓝 (R.K x y)) := by
  rw [R.kernel_eq E]
  exact Complex.continuous_im.continuousAt.tendsto.comp (R.green_limit E x y)

def wave := D.wave (R.boundary E)

theorem wave_eigen : (R.wave E).Eigen R.K := by
  rw [R.kernel_eq E]
  exact D.wave_eigen _

theorem wave_gaussian : (R.wave E).Gaussian := D.wave_gaussian _

theorem wave_finite (F : Frames B l) : (R.wave E).FiniteStars F := D.wave_finite _ E F

theorem star_comparison (X : Process D) (F : Frames B l) (M : X.Eigen R.K) (H : X.FiniteStars F) :
    X.delta E F ≤ (R.wave E).delta E F ∧
      (X.delta E F = (R.wave E).delta E F ↔ X.SameStars (R.wave E)) := by
  rw [R.kernel_eq E] at M
  exact GaussianWave.star_comparison D (R.boundary E) E F X M H

theorem comparison_against (X Y : Process D) (F : Frames B l)
    (M : X.Eigen R.K) (N : Y.Eigen R.K) (G : Y.Gaussian) (H : X.FiniteStars F) :
    X.delta E F ≤ Y.delta E F ∧ (X.delta E F = Y.delta E F ↔ X.SameStars Y) := by
  rw [R.kernel_eq E] at M N
  exact X.star_comparison Y E F (D.kernel_star _) M N G H

end RegularEnergy

/-- Section 5, including existence of an admissible maximizer.
All equality statements concern the distributions of individual stars. -/
theorem section_five (E : Expanding B) (R : RegularEnergy D l) :
    (R.wave E).Gaussian ∧ (R.wave E).Eigen R.K ∧ (R.wave E).FiniteStars (E.frames l) ∧
      ∀ X : Process D, X.Eigen R.K → X.FiniteStars (E.frames l) →
      X.delta E (E.frames l) ≤ (R.wave E).delta E (E.frames l) ∧
      (X.delta E (E.frames l) = (R.wave E).delta E (E.frames l) ↔
        ∀ x : V, X.starLaw (x := x) rfl = (R.wave E).starLaw (x := x) rfl) :=
  ⟨R.wave_gaussian E, R.wave_eigen E, R.wave_finite E _, fun X =>
    R.star_comparison E X (E.frames l)⟩

end GaussianWave

end

/-!
# The bounded adjacency of a typed tree or a restriction

The Cauchy–Schwarz estimate on neighbor lists and the degree bound
give a map ℓ² → ℓ². The bilinear Green identity yields symmetry,
and Hellinger–Toeplitz gives boundedness.
-/

noncomputable section
namespace GaussianWave
open Filter Set Topology
open scoped ComplexConjugate Classical InnerProductSpace
abbrev Waves (V : Type*) := lp (fun _ : V => ℂ) 2
variable {V : Type*} {f g : V → ℂ}

theorem square_iff : SquareSum f ↔ Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  norm_num [SquareSum, Real.rpow_two]

theorem square_waves (u : Waves V) : SquareSum u := square_iff.mpr (lp.memℓp u)

theorem SquareSum.conj (hf : SquareSum f) : SquareSum (fun x => conj (f x)) := by
  simpa only [SquareSum, Complex.norm_conj] using hf

theorem SquareSum.indicator (hf : SquareSum f) (S : Set V) : SquareSum (S.indicator f) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hf
  intro x
  by_cases h : x ∈ S
  · rw [indicator_of_mem h]
  · simp [h]

namespace TypedTree
variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} (D : TypedTree B V)

theorem neighbor_square (hf : SquareSum f) : SquareSum (D.op 0 f) := by
  let m := Finset.univ.sup B.deg
  have ht := ((Equiv.prodComm V V).summable_iff.mpr (D.mass_summable hf)).prod
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (ht.mul_left (m : ℝ))
  intro x
  change ‖D.op 0 f x‖ ^ 2 ≤ (m:ℝ) * ∑' y, D.edgeMass f (y,x)
  have e (y) : D.edgeMass f (y,x) = (D.graph.neighborSet x).indicator
      (fun z => ‖f z‖^2) y := by
    unfold edgeMass
    simp only [Set.indicator, SimpleGraph.mem_neighborSet]
    rw [D.graph.adj_comm]
  simp only [op, zero_mul, sub_zero, e, D.sum_neighbors]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
    (fun i => ‖f (D.nbr x i)‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at c
  have h : B.deg (D.ty x) ≤ m := Finset.le_sup (Finset.mem_univ _)
  exact c.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

def adjacencyₗ (S : Set V) : Waves V →ₗ[ℂ] Waves V where
  toFun u := ⟨S.indicator (D.op 0 (S.indicator u)),
    square_iff.mp ((D.neighbor_square ((square_waves u).indicator S)).indicator S)⟩
  map_add' f g := by
    apply lp.ext
    funext x
    change S.indicator (D.op 0 (S.indicator fun z => f z + g z)) x =
      S.indicator (D.op 0 (S.indicator f)) x + S.indicator (D.op 0 (S.indicator g)) x
    by_cases hx : x ∈ S <;> simp [hx, Set.indicator_add, op, Finset.sum_add_distrib]
  map_smul' c f := by
    apply lp.ext
    funext x
    change S.indicator (D.op 0 (S.indicator fun z => c * f z)) x =
      c * S.indicator (D.op 0 (S.indicator f)) x
    by_cases hx : x ∈ S <;> simp [hx, Set.indicator_const_mul, op, Finset.mul_sum]

theorem symmetric (S : Set V) : (D.adjacencyₗ S).IsSymmetric := by
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hf := ((square_waves f).indicator S).conj
  have hg := (square_waves g).indicator S
  refine Eq.trans ?_ ((D.green_identity hg hf 0).trans ?_)
  · apply tsum_congr
    intro x
    change g x * conj (S.indicator (D.op 0 (S.indicator f)) x) = _
    by_cases hx : x ∈ S <;> simp [hx, op]
  · apply tsum_congr
    intro x
    change _ = S.indicator (D.op 0 (S.indicator g)) x * conj (f x)
    by_cases hx : x ∈ S <;> simp [hx, mul_comm]

def adjacency (S : Set V) : Waves V →L[ℂ] Waves V :=
  ⟨D.adjacencyₗ S, (D.symmetric S).continuous⟩

theorem self_adjoint (S : Set V) : IsSelfAdjoint (D.adjacency S) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (D.symmetric S)

set_option maxHeartbeats 800000 in
theorem outside_spectrum (S : Set V) {w : ℂ} (hw : 0 < w.im) :
    w ∉ spectrum ℂ (D.adjacency S) :=
  fun h => hw.ne' ((D.self_adjoint S).im_eq_zero_of_mem_spectrum h)
end TypedTree
end GaussianWave

end

/-!
# Full and restricted resolvents as actual operator inverses

Mathlib's resolvent uses zI−A. Negation gives the convention (A−zI)⁻¹
used for the Gaussian wave. We work on all of ℓ², extending the
adjacency of an induced subgraph by zero on its complement.
-/

noncomputable section
namespace GaussianWave.TypedTree
open Filter Set Topology
open scoped ComplexConjugate Classical InnerProductSpace
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} (D : TypedTree B V)
  (S : Set V) {w : ℂ} {x y : V}

def unitVector (x : V) : Waves V := lp.single 2 x 1

theorem unitVector_apply (x z : V) : unitVector x z = if z = x then 1 else 0 := by
  rw [unitVector, lp.single_apply, Pi.single_apply]

def column (w : ℂ) (x : V) : Waves V := -resolvent (D.adjacency S) w (unitVector x)

theorem solve (hw : w ∉ spectrum ℂ (D.adjacency S)) (x : V) :
    D.adjacency S (D.column S w x) - w • (D.column S w x) = unitVector x := by
  have h := Ring.mul_inverse_cancel _ (spectrum.notMem_iff.mp hw)
  have e := congrArg (fun L : Waves V →L[ℂ] Waves V => L (unitVector x)) h
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.algebraMap_apply, ContinuousLinearMap.one_apply] at e
  rw [column, map_neg, smul_neg, neg_sub_neg]
  exact e

theorem solve_point (hw : 0 < w.im) (x z : V) :
    S.indicator (D.op 0 (S.indicator (D.column S w x))) z - w * D.column S w x z =
      if z = x then 1 else 0 := by
  rw [← unitVector_apply, ← D.solve S (D.outside_spectrum S hw) x]
  rfl

theorem column_support (hw : 0 < w.im) (hx : x ∈ S) :
    S.indicator (D.column S w x) = D.column S w x := by
  funext z
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
  have hw' : w ≠ 0 := by rintro rfl; exact lt_irrefl _ hw
  have e := D.solve_point S hw x z
  have h : z ≠ x := fun h => hz (h.symm ▸ hx)
  rw [indicator_of_notMem hz, if_neg h, zero_sub, neg_eq_zero, mul_eq_zero] at e
  rw [indicator_of_notMem hz, e.resolve_left hw']

theorem column_point (hw : 0 < w.im) (hx : x ∈ S) (z : V) (hz : z ∈ S) :
    D.op w (D.column S w x) z = if z = x then 1 else 0 := by
  have e := D.solve_point S hw x z
  rw [indicator_of_mem hz, D.column_support S hw hx, op, zero_mul, sub_zero] at e
  exact e

theorem columns (hw : 0 < w.im) :
    D.Resolvents w (fun x => D.column univ w x)
      (fun x y => D.column (D.cone x y) w y) where
  full x := ⟨square_waves _, fun z => D.column_point univ hw (mem_univ x) z (mem_univ z)⟩
  cut x y h := by
    refine ⟨square_waves _, ?_, D.column_point _ hw (D.cone_root h)⟩
    intro z hz
    exact (congrFun (D.column_support _ hw (D.cone_root h)) z).symm.trans
      (indicator_of_notMem hz _)

theorem ward (hw : w ∉ spectrum ℂ (D.adjacency S)) (x : V) :
    (D.column S w x x).im = w.im * ‖D.column S w x‖ ^ 2 := by
  let u := D.column S w x
  have e := congrArg (fun v => ⟪u, v⟫_ℂ) (D.solve S hw x)
  change ⟪u, D.adjacency S u - w • u⟫_ℂ = ⟪u, lp.single 2 x 1⟫_ℂ at e
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, lp.inner_single_right] at e
  have z : (⟪u, D.adjacency S u⟫_ℂ).im = 0 := (D.symmetric S).im_inner_self_apply u
  change ⟪u, D.adjacency S u⟫_ℂ - w * ((‖u‖:ℂ)^2) = 1 * conj (u x) at e
  have h := congrArg Complex.im e
  simp only [Complex.sub_im, z, zero_sub, one_mul, Complex.conj_im, neg_inj,
    ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add] at h
  exact h.symm

theorem diagonal_positive (hw : 0 < w.im) (x : V) :
    0 < (D.column S w x x).im := by
  have ho := D.outside_spectrum S hw
  have hn : D.column S w x ≠ 0 := by
    intro h
    have p := D.solve S ho x
    rw [h, map_zero, smul_zero, sub_zero] at p
    have r := congrArg (fun f : Waves V => f x) p
    change (0:ℂ) = unitVector x x at r
    simp [unitVector_apply] at r
  rw [D.ward S ho]
  exact mul_pos hw (pow_pos (norm_pos_iff.mpr hn) _)

theorem column_continuous (hw : w ∉ spectrum ℂ (D.adjacency S)) (x : V) :
    ContinuousAt (fun z => D.column S z x) w := by
  have hu := spectrum.notMem_iff.mp hw
  have h : ContinuousAt (fun z : ℂ => algebraMap ℂ (Waves V →L[ℂ] Waves V) z -
      D.adjacency S) w :=
    (continuous_algebraMap ℂ (Waves V →L[ℂ] Waves V)).continuousAt.sub continuousAt_const
  have hi : ContinuousAt Ring.inverse (algebraMap ℂ (Waves V →L[ℂ] Waves V) w - D.adjacency S) :=
    NormedRing.inverse_continuousAt hu.unit
  have r : ContinuousAt (fun z : ℂ => resolvent (D.adjacency S) z) w :=
    hi.comp (f := fun z : ℂ => algebraMap ℂ (Waves V →L[ℂ] Waves V) z - D.adjacency S) h
  exact (r.clm_apply continuousAt_const).neg

end GaussianWave.TypedTree

end

/-!
# The regular spectrum and the comparison with no Green data supplied

The only conditions at λ are the diagonal boundary limits and positivity
of directed cavity limits. Spectrum membership follows from the Ward
identity and continuity of inversion away from the spectrum.
-/

noncomputable section
namespace GaussianWave
open Filter Set Topology
open scoped Classical

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {l : ℝ} {D : TypedTree B V}

@[simp] theorem spectral_im (l t : ℝ) : (spectralPoint l t).im = t := by simp [spectralPoint]

theorem RegularEnergy.g_pos (R : RegularEnergy D l) (E : Expanding B) (x : V) : 0 < (R.g x).im := by
  let L := (R.boundary E).data (D.ty x)
  rw [← R.boundary_g E]
  change 0 < L.g.im
  rw [L.mass]
  have hn : L.g ≠ 0 := left_ne_zero_of_mul_eq_one L.diagonal
  have hi : Nonempty (Fin (B.deg (D.ty x))) := ⟨⟨0, lt_of_lt_of_le (by decide) (E.min_degree _)⟩⟩
  exact mul_pos (Complex.normSq_pos.mpr hn)
    (Finset.sum_pos (fun i _ => L.pos i) Finset.univ_nonempty)

namespace TypedTree
variable (D)

/-- Conditions on the actual resolvents of the full and restricted operators. -/
structure HasBoundaryLimits (l : ℝ) : Prop where
  diagonal : ∀ x, ∃ g, Tendsto (fun t => D.column univ (spectralPoint l t) x x) (𝓝[>] 0) (𝓝 g)
  cavity : ∀ x y, D.graph.Adj x y →
    ∃ h : ℂ, Tendsto (fun t => D.column (D.cone x y) (spectralPoint l t) y y)
      (𝓝[>] 0) (𝓝 h) ∧ 0 < h.im

def IsRegular (l : ℝ) := (l:ℂ) ∈ spectrum ℂ (D.adjacency univ) ∧ D.HasBoundaryLimits l

def covariance (l : ℝ) (x y : V) := limUnder (𝓝[>] (0:ℝ))
  (fun t => (D.column univ (spectralPoint l t) x y).im)

variable {D}

def HasBoundaryLimits.data (H : D.HasBoundaryLimits l) : RegularEnergy D l where
  G t x := D.column univ (spectralPoint l t) x
  F t x y := D.column (D.cone x y) (spectralPoint l t) y
  columns t ht := D.columns (by simpa using ht)
  diagonal := H.diagonal
  cavity := H.cavity

theorem HasBoundaryLimits.spectral (H : D.HasBoundaryLimits l) (E : Expanding B) :
    (l:ℂ) ∈ spectrum ℂ (D.adjacency univ) := by
  obtain ⟨x⟩ := D.tree.isConnected.nonempty
  by_contra ho
  have hc := (D.column_continuous univ ho x).tendsto.comp (spectral_boundary l)
  have ht : Tendsto (fun t => (D.column univ (spectralPoint l t) x x).im)
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have e := h.mul (hc.norm.pow 2)
    rw [zero_mul] at e
    apply e.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hw : 0 < (spectralPoint l t).im := by simpa using ht
    simpa using (D.ward univ (D.outside_spectrum _ hw) x).symm
  have hi : Tendsto (fun t => (D.column univ (spectralPoint l t) x x).im)
      (𝓝[>] 0) (𝓝 (H.data.g x).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp (H.data.limit_g x)
  exact (H.data.g_pos E x).ne' (tendsto_nhds_unique hi ht)

theorem regular_iff (E : Expanding B) : D.IsRegular l ↔ D.HasBoundaryLimits l :=
  ⟨And.right, fun h => ⟨h.spectral E, h⟩⟩

end TypedTree

/-- Star comparison in the operator formulation of the regular spectrum.
The wave is constructed in the proof, and no cavity equation is assumed. -/
theorem section_five_of_regular (E : Expanding B) (h : D.IsRegular l) :
    ∃ Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧ Y.FiniteStars (E.frames l) ∧
      ∀ X : Process D, X.Eigen (D.covariance l) → X.FiniteStars (E.frames l) →
      X.delta E (E.frames l) ≤ Y.delta E (E.frames l) ∧
      (X.delta E (E.frames l) = Y.delta E (E.frames l) ↔ X.SameStars Y) :=
  ⟨h.2.data.wave E, section_five E h.2.data⟩

end GaussianWave

end

/-!
# Identification of the reference wave among Gaussian laws

The hypothesis of joint Gaussianity is essential to the identification
proven here. The entropy comparison only tests star distributions.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
  {l : ℝ} {K : V → V → ℝ} {C : Boundary B l}

namespace Process
variable (X Y : Process D) (E : Expanding B)

include E in
theorem finite_cov (H : D.StarKernel C K) (M : X.Eigen K)
    {n : ℕ} (v : Fin n → V) : CenteredCov (X.μ.map (restrictLabels v))
      (Matrix.of fun i j => K (v i) (v j)) := by
  have hm := (measurable_restrictLabels v).aemeasurable (μ := X.μ)
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hm).mpr
      (X.square E H M _)
  · rw [integral_map hm (measurable_pi_apply i).aestronglyMeasurable]
    exact M.centered _
  · rw [integral_map hm ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
    exact M.kernel _ _

include E in
theorem gaussian_unique (H : D.StarKernel C K) (M : X.Eigen K) (N : Y.Eigen K)
    (G : X.Gaussian) (G' : Y.Gaussian) : X = Y := by
  have h : X.μ = Y.μ := by
    apply law_ext
    intro n v
    haveI := G v
    haveI := G' v
    apply ext_labels
    intro u
    rw [(X.finite_cov E H M v).gaussian_projection, (Y.finite_cov E H N v).gaussian_projection]
  exact eq_of_law h
end Process

namespace TypedTree.IsRegular
variable (h : D.IsRegular l) (E : Expanding B)
include h E

theorem star_kernel : D.StarKernel (h.2.data.boundary E) (D.covariance l) := by
  change D.StarKernel _ h.2.data.K
  rw [h.2.data.kernel_eq E]
  exact D.kernel_star _

theorem unique_wave : ∃! Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) := by
  obtain ⟨Y, G, M, _, _⟩ := section_five_of_regular E h
  exact ⟨Y, ⟨G,M⟩, fun X hx => X.gaussian_unique Y E (h.star_kernel E) hx.2 M hx.1 G⟩

theorem equation (X : Process D) (M : X.Eigen (D.covariance l)) :
    ∀ᵐ z ∂X.μ, ∀ x, (∑ i, z (D.nbr x i)) = l * z x :=
  X.equation_everywhere E (h.star_kernel E) M

theorem comparison (X Y : Process D) (F : Frames B l)
    (M : X.Eigen (D.covariance l)) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
    (H : X.FiniteStars F) :
    X.delta E F ≤ Y.delta E F ∧ (X.delta E F = Y.delta E F ↔ X.SameStars Y) :=
  X.star_comparison Y E F (h.star_kernel E) M N G H

end TypedTree.IsRegular
end GaussianWave

end
