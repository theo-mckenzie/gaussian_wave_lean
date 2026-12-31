import GaussianWave.RegionEntropy
import GaussianWave.PairingExploration
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# A global covering from the typed tree to any paired graph

The finite graph can have parallel edges and loops. Local bijections
are to numbered incidences, so a loop is counted twice.
-/

noncomputable section
namespace GaussianWave.Types.Parts
open Fintype Config Counting
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I} (P : B.Parts)
    (D : TypedTree B V)

abbrev Out (v : P.Site) := Σ b, Fin (B.degTo v.1 b)
def send (v : P.Site) (i : P.Out v) : P.Port := ⟨v,i⟩

theorem count_slot (B : Types I) (a b : I) : card {i // B.dst a i = b} = B.degTo a b :=
  Fintype.card_subtype _

def identify (v : P.Site) : Fin (B.deg v.1) ≃ P.Out v :=
  (Equiv.sigmaFiberEquiv (B.dst v.1)).symm.trans
    (Equiv.sigmaCongrRight (fun b => Fintype.equivFinOfCardEq (count_slot B v.1 b)))

theorem identify_type (v : P.Site) (i : Fin (B.deg v.1)) :
    (P.identify v i).1 = B.dst v.1 i := rfl

structure Chart (x : V) where
  atSite : P.Site
  typed : D.ty x = atSite.1
  ports : D.graph.neighborSet x ≃ P.Out atSite
  port_type : ∀ i, (ports i).1 = D.ty i.val

variable {P D} {x y : V}

def chart (P : B.Parts) (D : TypedTree B V) (v : P.Site) (e : D.ty x = v.1) : P.Chart D x where
  atSite := v
  typed := e
  ports := (D.slots e).symm.trans (P.identify v)
  port_type := by
    intro i
    obtain ⟨j,rfl⟩ := (D.slots e).surjective i
    rw [Equiv.trans_apply,Equiv.symm_apply_apply,P.identify_type,D.slot_type]

def Chart.port (X : P.Chart D x) (a : D.graph.Adj x y) := P.send X.atSite (X.ports ⟨y,a⟩)

theorem Chart.point {v : P.Site} (e : D.ty x = v.1) (i : D.graph.neighborSet x)
    (u : P.Out v) (h : u.1 = D.ty i.val) :
    ∃ X : P.Chart D x, P.send X.atSite (X.ports i) = P.send v u := by
  let A := P.chart D v e
  let w : P.Out v := A.ports i
  have r : w.1 = u.1 := (A.port_type i).trans h.symm
  have m (j : P.Out v) : (Equiv.swap w u j).1 = j.1 := by
    rw [Equiv.swap_apply_def]
    split
    · subst j; exact r.symm
    · split
      · subst j; exact r
      · rfl
  refine ⟨⟨v,e,A.ports.trans (Equiv.swap w u),fun j => (m _).trans (A.port_type j)⟩,?_⟩
  exact congrArg (P.send v) (Equiv.swap_apply_left w u)

def Link (Q : Pairing P.Port) (a : D.graph.Adj x y) (X : P.Chart D x) (Y : P.Chart D y) :=
  Q.mate (X.port a) = Y.port a.symm

theorem across {Q : Pairing P.Port} (q : Q.Respects P.color (Equiv.prodComm I I))
    (a : D.graph.Adj x y) (X : P.Chart D x) : ∃ Y, Link Q a X Y := by
  let j := Q.mate (X.port a)
  have t := q (X.port a)
  have f : j.1.1 = (X.ports ⟨y,a⟩).1 := congrArg Prod.fst t
  have g : j.2.1 = X.atSite.1 := congrArg Prod.snd t
  obtain ⟨Y,r⟩ := Chart.point (P := P) ((X.port_type ⟨y,a⟩).symm.trans f.symm)
    (⟨x,a.symm⟩ : D.graph.neighborSet y) j.2 (g.trans X.typed.symm)
  exact ⟨Y,r.symm⟩

structure Cover (P : B.Parts) (D : TypedTree B V) (Q : Pairing P.Port) where
  chart : ∀ x, P.Chart D x
  linked : ∀ {x y} (a : D.graph.Adj x y), Link Q a (chart x) (chart y)

def Cover.map {Q : Pairing P.Port} (L : P.Cover D Q) (x : V) := (L.chart x).atSite

theorem covering {Q : Pairing P.Port} (q : Q.Respects P.color (Equiv.prodComm I I))
    (v : P.Site) (h : D.ty x = v.1) : ∃ L : P.Cover D Q, L.map x = v := by
  obtain ⟨C,e,g⟩ := Tree.extension (X := P.Chart D) D.tree (fun a => Link Q a)
    (fun _ _ _ p => (congrArg Q.mate p.symm).trans (Q.back _))
    (fun a X => across q a X) x (P.chart D v h)
  exact ⟨⟨C,g⟩,congrArg Chart.atSite e⟩

end GaussianWave.Types.Parts

end

/-!
# Pullback of a point source on a collision-free neighborhood

The image under the covering of a simple path is nonbacktracking,
even when its endpoints happen to coincide in the finite graph.
-/

noncomputable section
namespace GaussianWave.Types.Parts.Cover
open Config SimpleGraph SimpleGraph.Walk
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I} {P : B.Parts}
    {D : TypedTree B V} {Q : Pairing P.Port} (L : P.Cover D Q)
    {x y z : V}

def port (a : D.graph.Adj x y) := (L.chart x).port a

theorem local_inj (a : D.graph.Adj x y) (b : D.graph.Adj x z)
    (e : L.port a = L.port b) : y = z := by
  have t := (Sigma.mk.inj e).2
  exact congrArg Subtype.val ((L.chart x).ports.injective (eq_of_heq t))

theorem back (a : D.graph.Adj x y) : Q.mate (L.port a) = L.port a.symm := L.linked a

theorem at_owner (a : D.graph.Adj x y) : P.numbering.owner (L.port a) = L.map x := rfl

theorem read (a : D.graph.Adj x y) :
    P.numbering.get (L.map x) (P.address (L.port a)) = some (L.port a) :=
  P.port_read _

theorem path_collision (p : D.graph.Walk x y) (hp : p.IsPath)
    (d : x ≠ y) (S : Finset P.Site) (u : L.map y ∈ S) (o : Option P.Port)
    (f : ∀ z, ∀ a : D.graph.Adj x z, z ∈ p.support → some (L.port a) ≠ o) :
    ∃ w, P.numbering.Collision Q p.length w S (L.map x) o := by
  letI : DecidableEq P.Site := fun _ _ => Classical.propDecidable _
  induction p generalizing S o with
  | nil => exact False.elim (d rfl)
  | @cons x z y a p ih =>
    have b := f z a (by simp)
    have t := (cons_isPath_iff a p).mp hp
    let i := L.port a
    by_cases q : L.map z ∈ S
    · refine ⟨fun _ => P.address i,i,L.read a,b,Or.inl ?_⟩
      rwa [show Q.mate i = L.port a.symm from L.back a,L.at_owner]
    have m : z ≠ y := fun e => q (e.symm ▸ u)
    have r : ∀ v, ∀ e : D.graph.Adj z v, v ∈ p.support →
        some (L.port e) ≠ some (L.port a.symm) := by
      intro v e g h
      obtain rfl := L.local_inj e a.symm (Option.some.inj h)
      exact t.2 g
    obtain ⟨w,g⟩ := ih t.1 m (insert (L.map z) S) (Finset.mem_insert_of_mem u) _ r
    refine ⟨Fin.cons (α := fun _ => B.Address) (P.address i) w, i, L.read a, b, Or.inr ?_⟩
    rw [show Q.mate i = L.port a.symm from L.back a,L.at_owner]
    simpa only [Fin.cons_succ] using g

theorem no_return {n : ℕ} (h : ¬P.numbering.Bad Q (L.map x) n)
    (u : y ∈ D.ball x n) (e : L.map y = L.map x) : y = x := by
  by_contra d
  obtain ⟨w,g⟩ := L.path_collision (D.path x y) (D.simple x y) (Ne.symm d) {L.map x}
    (Finset.mem_singleton.mpr e) none (by simp)
  exact h ⟨⟨⟨_,Nat.lt_succ_of_le u⟩,w⟩,g⟩

end GaussianWave.Types.Parts.Cover

end

/-!
# Finite real adjacency with multiplicities

The adjacency matrix is defined on sites, using the involution on
numbered ports. Symmetry follows by edge reversal on the full port set.
-/

noncomputable section
namespace GaussianWave.Types
open Config Matrix Fintype
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}

def maxDegree (B : Types I) := Finset.univ.sup B.deg

theorem degree_le (i : I) : B.deg i ≤ B.maxDegree :=
  Finset.le_sup (f := B.deg) (Finset.mem_univ i)

namespace Parts
variable (P : B.Parts) (Q : Pairing P.Port)

def peer (v : P.Site) (i : P.Out v) := (Q.mate (P.send v i)).1

def matrix : Matrix P.Site P.Site ℝ :=
  Matrix.of (fun v w => ∑ i : P.Out v, if P.peer Q v i = w then (1:ℝ) else 0)

theorem action (z : P.Site → ℝ) (v : P.Site) :
    (P.matrix Q *ᵥ z) v = ∑ i, z (P.peer Q v i) := by
  change (∑ w, (∑ i, if P.peer Q v i = w then (1:ℝ) else 0) * z w) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem sum_ports (g : P.Port → ℝ) (v : P.Site) :
    (∑ j, if j.1 = v then g j else (0:ℝ)) = ∑ i, g (P.send v i) := by
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single v]
  · simp [send]
  · intro i _ h; simp [h]
  · simp

theorem matrix_entry (v w : P.Site) :
    P.matrix Q v w = ∑ j : P.Port, if j.1 = v ∧ (Q.mate j).1 = w then (1:ℝ) else 0 := by
  simp_rw [ite_and]
  rw [P.sum_ports (fun j => if (Q.mate j).1 = w then (1:ℝ) else 0)]
  rfl

theorem symmetric : (P.matrix Q).IsSymm := by
  ext v w
  rw [transpose_apply,P.matrix_entry,P.matrix_entry]
  let e : Equiv.Perm P.Port := ⟨Q.mate,Q.mate,Q.back,Q.back⟩
  rw [← Equiv.sum_comp e (fun j : P.Port =>
    if j.1 = w ∧ (Q.mate j).1 = v then (1:ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  change (if (Q.mate i).1 = w ∧ (Q.mate (Q.mate i)).1 = v then (1:ℝ) else 0) = _
  simp only [Q.back _,and_comm]

theorem hermitian : (P.matrix Q).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
  exact P.symmetric Q

theorem out_degree (v : P.Site) : card (P.Out v) = B.deg v.1 :=
  (card_congr (P.identify v)).symm.trans (card_fin _)

theorem row_bound {z : P.Site → ℝ} {L : ℝ} (a : 0 ≤ L) (b : ∀ v, |z v| ≤ L) (v : P.Site) :
    |(P.matrix Q *ᵥ z) v| ≤ B.maxDegree * L := by
  rw [P.action]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun _ _ => b _)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,P.out_degree]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree_le _)) a

theorem power_step (n : ℕ) (x y : P.Site) :
    (P.matrix Q ^ (n+1)) x y = ∑ i, (P.matrix Q ^ n) (P.peer Q x i) y := by
  rw [pow_succ']
  exact P.action Q (fun v => (P.matrix Q ^ n) v y) x

theorem power_bound (n : ℕ) (v w : P.Site) :
    |(P.matrix Q ^ n) v w| ≤ (B.maxDegree : ℝ)^n := by
  induction n generalizing v with
  | zero => rw [pow_zero,pow_zero,one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact P.row_bound Q (by positivity) (z := fun i => (P.matrix Q ^ n) i w) ih v

end Parts
end GaussianWave.Types

end

/-!
# Agreement of finite return counts with the infinite-tree operator

On clean roots the comparison holds simultaneously through the tested
depth. The infinite side uses the same bounded self-adjoint operator on
complex square-summable functions as the regularity definition.
-/

noncomputable section
namespace GaussianWave
open Fintype Config TypedTree
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {Q : Pairing P.Port}

namespace TypedTree
variable (D)

def powerEntry (n : ℕ) (x y : V) : ℂ :=
  ((D.adjacency Set.univ ^ n) (unitVector y)) x

theorem power_zero (x y : V) : D.powerEntry 0 x y = if x = y then 1 else 0 := by
  rw [powerEntry,pow_zero]
  exact unitVector_apply y x

theorem power_step (n : ℕ) (x y : V) :
    D.powerEntry (n+1) x y = ∑ i, D.powerEntry n (D.nbr x i) y := by
  rw [powerEntry,pow_succ',ContinuousLinearMap.mul_apply]
  change (Set.univ.indicator (D.op 0 (Set.univ.indicator _))) x = _
  simp only [Set.indicator_univ,op,zero_mul,sub_zero]
  rfl

theorem power_bound (n : ℕ) (x y : V) :
    ‖D.powerEntry n x y‖ ≤ (B.maxDegree : ℝ)^n := by
  induction n generalizing x with
  | zero => rw [power_zero,pow_zero]; split <;> simp
  | succ n ih =>
    rw [power_step,pow_succ']
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun _ _ => ih _)).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_fin]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Types.degree_le _)) (by positivity)

def rootMoment (E : Expanding B) (n : ℕ) (a : I) :=
  (D.powerEntry n (D.root E a) (D.root E a)).re

def traceMoment (E : Expanding B) (n : ℕ) := ∑ a, B.w a * D.rootMoment E n a

end TypedTree

namespace Types.Parts.Cover
variable (L : P.Cover D Q)

def localSlots (x : V) : Fin (B.deg (D.ty x)) ≃ P.Out (L.map x) :=
  (D.slots rfl).trans (L.chart x).ports

theorem peer_at (x : V) (i : Fin (B.deg (D.ty x))) :
    P.peer Q (L.map x) (L.localSlots x i) = L.map (D.nbr x i) :=
  congrArg Sigma.fst (L.back (D.nbr_adj x i))

theorem pull (n : ℕ) (x y : V)
    (a : ∀ z ∈ D.ball x n, L.map z = L.map y → z = y) :
    ((P.matrix Q ^ n) (L.map x) (L.map y) : ℂ) = D.powerEntry n x y := by
  induction n generalizing x with
  | zero =>
    rw [D.power_zero,pow_zero,Matrix.one_apply]
    by_cases r : x = y
    · simp [r]
    · have h : L.map x ≠ L.map y := fun e => r (a x (D.depth_zero.mpr rfl).le e)
      simp [r,h]
  | succ n ih =>
    rw [D.power_step,P.power_step,← (L.localSlots x).sum_comp
      (fun i => (P.matrix Q ^ n) (P.peer Q (L.map x) i) (L.map y)),Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [L.peer_at]
    exact ih _ (fun z h => a z (D.ball_move (D.nbr_adj x i) n h))

theorem diagonal {x : V} {d n : ℕ} (h : ¬P.numbering.Bad Q (L.map x) d) (u : n ≤ d) :
    ((P.matrix Q ^ n) (L.map x) (L.map x) : ℂ) = D.powerEntry n x x :=
  L.pull n x x (fun _ a => L.no_return h (D.ball_mono x u a))

end Types.Parts.Cover

namespace Types.Parts
variable (P) (D) (E : Expanding B)

theorem clean_moment (g : Counting.Shuffle P.color) (v : P.Site) {n d : ℕ}
    (h : ¬P.numbering.Bad (P.draw g) v d) (u : n ≤ d) :
    (P.matrix (P.draw g) ^ n) v v = D.rootMoment E n v.1 := by
  obtain ⟨L,e⟩ := P.covering (Q := P.draw g) (D := D) (P.typed g) v (D.root_type E v.1)
  have a := L.diagonal (x := D.root E v.1) (by rwa [e]) u
  rw [e] at a
  exact congrArg Complex.re a

end Types.Parts
end GaussianWave

end

/-!
# Convergence of normalized traces of powers

The finite empirical moment is the normalized trace of the actual real
adjacency matrix. The limit is the type-weighted diagonal of the power
of the infinite adjacency operator. Both mean absolute error convergence
and convergence in probability are proven.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology
open scoped Classical

theorem Counting.inProb_of_L1 {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {P : ∀ n, Law (Ω n)}
    {X : ∀ n, Ω n → ℝ} {x : ℝ}
    (b : Tendsto (fun n => (P n).mean (fun i => |X n i - x|)) atTop (𝓝 0)) :
    InProb P X x := by
  intro W w
  obtain ⟨ε,h,u⟩ := Metric.mem_nhds_iff.mp w
  have t := b.div_const ε
  rw [zero_div] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
  · exact fun n => (P n).prob_nonneg _
  · intro n
    rw [le_div_iff₀ h,mul_comm]
    apply (P n).markov (fun _ => abs_nonneg _)
    intro i e
    by_contra! q
    exact e (u (by rw [Metric.mem_ball,Real.dist_eq]; exact q))

namespace Types.Parts
local instance (priority := 2000) shFinite {A C : Type} [Fintype A] (c : A → C) :
    Fintype (Shuffle c) := by infer_instance

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (P : B.Parts) (D : TypedTree B V) (E : Expanding B)

def roots := Law.uniform (show 0 < card P.Site by rw [P.sites]; exact P.size)

theorem average_types (f : I → ℝ) :
    P.roots.mean (fun v => f v.1) = ∑ a, B.w a * f a := by
  rw [roots,Law.mean_uniform,P.sites]
  have e : (∑ v : P.Site, f v.1) = ∑ a, (P.n a : ℝ) * f a := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_fin]
  rw [e,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [P.ratio]
  have a : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  field_simp

def empiricalMoment (n : ℕ) (g : Shuffle P.color) :=
  Matrix.trace (P.matrix (P.draw g) ^ n) / (P.N : ℝ)

theorem average_moment (n : ℕ) (g : Shuffle P.color) :
    P.empiricalMoment n g = P.roots.mean (fun v => (P.matrix (P.draw g) ^ n) v v) := by
  rw [roots,Law.mean_uniform,P.sites]
  rfl

theorem moment_error (n : ℕ) (g : Shuffle P.color) :
    |P.empiricalMoment n g - D.traceMoment E n| ≤
      (2 * (B.maxDegree : ℝ)^n) * P.collisionRate n g := by
  let f (v : P.Site) := (P.matrix (P.draw g) ^ n) v v
  let u := fun v : P.Site => D.rootMoment E n v.1
  let p := fun v => P.numbering.Bad (P.draw g) v n
  let C := 2 * (B.maxDegree : ℝ)^n
  have e : P.collisionRate n g = P.roots.prob p := by
    rw [roots,Law.prob_uniform]
    rfl
  have a : P.roots.mean u = D.traceMoment E n := P.average_types _
  rw [e,P.average_moment,← a,← map_sub,Law.prob,← smul_eq_mul,← map_smul]
  apply (P.roots.avg_abs _).trans
  apply P.roots.mono
  intro i
  change |f i - u i| ≤ C * (if p i then 1 else 0)
  split
  · rw [mul_one]
    have b : |u i| ≤ (B.maxDegree : ℝ)^n := (Complex.abs_re_le_norm _).trans (D.power_bound _ _ _)
    apply (abs_sub _ _).trans
    exact (add_le_add (P.power_bound _ _ _ _) b).trans (by rw [← two_mul])
  · rename_i r
    have y : f i = u i := P.clean_moment D E g i r le_rfl
    simp [y]

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
include grow

theorem moments_L1 (d : ℕ) :
    Tendsto (fun n => (draws (Z n).color).mean
      (fun g => |(Z n).empiricalMoment d g - D.traceMoment E d|)) atTop (𝓝 0) := by
  have a := (mean_local Z grow d).const_mul (2 * (B.maxDegree : ℝ)^d)
  rw [mul_zero] at a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
  · exact fun _ => Law.mean_nonneg _ (fun _ => abs_nonneg _)
  · intro n
    dsimp only
    rw [← smul_eq_mul (2 * (B.maxDegree : ℝ)^d),← map_smul]
    exact Law.mono _ ((Z n).moment_error D E d)

theorem moments_in_probability (d : ℕ) :
    InProb (fun n => draws (Z n).color) (fun n => (Z n).empiricalMoment d) (D.traceMoment E d) :=
  inProb_of_L1 (moments_L1 D E Z grow d)

end Types.Parts
end GaussianWave

end

/-!
# Finite eigenvalues, with multiplicities
-/

noncomputable section
namespace GaussianWave
open Config Counting Fintype Matrix
open scoped Classical

theorem unitary_power {ι : Type} [Fintype ι] [DecidableEq ι] (U : unitaryGroup ι ℝ)
    (D : Matrix ι ι ℝ) (n : ℕ) :
    ((U : Matrix ι ι ℝ) * D * star (U : Matrix ι ι ℝ)) ^ n =
      (U : Matrix ι ι ℝ) * D^n * star (U : Matrix ι ι ℝ) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,mul_one]; exact (unitary.coe_mul_star_self U).symm
  | succ n ih =>
    rw [pow_succ,pow_succ,ih]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (star (U : Matrix ι ι ℝ)),unitary.coe_star_mul_self,mul_one]

theorem trace_spectrum {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.IsHermitian) (n : ℕ) :
    (M^n).trace = ∑ i, (h.eigenvalues i)^n := by
  let U := h.eigenvectorUnitary
  have a := congrArg (fun N : Matrix ι ι ℝ => (N^n).trace) h.spectral_theorem
  dsimp only at a
  rw [unitary_power,trace_mul_comm,← Matrix.mul_assoc,unitary.coe_star_mul_self,
    one_mul,diagonal_pow,trace_diagonal] at a
  exact a

namespace Types.Parts
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (P : B.Parts) (Q : Pairing P.Port)

def eigen := (P.hermitian Q).eigenvalues
def vec (i : P.Site) := ((P.hermitian Q).eigenvectorBasis i).ofLp

theorem eigensystem (i : P.Site) :
    P.matrix Q *ᵥ P.vec Q i = P.eigen Q i • P.vec Q i :=
  (P.hermitian Q).mulVec_eigenvectorBasis i

theorem eigen_bound (i : P.Site) : |P.eigen Q i| ≤ B.maxDegree := by
  let x := P.vec Q i
  obtain ⟨j,_,m⟩ := Finset.exists_max_image Finset.univ (fun v => |x v|) ⟨i,Finset.mem_univ _⟩
  have b (v) : |x v| ≤ |x j| := m v (Finset.mem_univ _)
  have a : 0 < |x j| := by
    by_contra! h
    have q : x = 0 := funext fun v => abs_nonpos_iff.mp ((b v).trans h)
    exact (P.hermitian Q).eigenvectorBasis.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero _).mp q)
  have r := P.row_bound Q a.le b j
  unfold x at r
  rw [P.eigensystem,Pi.smul_apply,smul_eq_mul,abs_mul] at r
  exact (mul_le_mul_iff_left₀ a).mp r

def spectralAverage (g : Shuffle P.color) (f : ℝ → ℝ) :=
  P.roots.mean (fun i => f (P.eigen (P.draw g) i))

theorem spectral_power (g : Shuffle P.color) (n : ℕ) :
    P.spectralAverage g (fun x => x^n) = P.empiricalMoment n g := by
  rw [spectralAverage,roots,Law.mean_uniform,P.sites,empiricalMoment,trace_spectrum (P.hermitian _)]
  rfl

end Types.Parts
end GaussianWave

end

/-!
# The tree spectral functional

Use the real continuous functional calculus of the actual self-adjoint
operator on complex ℓ². Evaluation is the root average of its diagonal.
-/

noncomputable section
namespace GaussianWave.TypedTree
open Fintype Counting Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B)

abbrev A := D.adjacency Set.univ
def radius := max (B.maxDegree : ℝ) ‖D.A‖
def interval := Icc (-D.radius) D.radius

theorem contains : spectrum ℝ D.A ⊆ D.interval := by
  obtain ⟨v⟩ := D.tree.isConnected.nonempty
  letI : Nontrivial (Waves V) := ⟨⟨unitVector v,0,fun e => by
    have a := unitVector_apply v v
    rw [e,if_pos rfl] at a
    exact zero_ne_one a⟩⟩
  intro z h
  exact abs_le.mp (by rw [← Real.norm_eq_abs]; exact
    (spectrum.norm_le_norm_of_mem h).trans (le_max_right _ _))

theorem finite_contains (P : B.Parts) (Q : Config.Pairing P.Port) (i : P.Site) :
    P.eigen Q i ∈ D.interval :=
  abs_le.mp ((P.eigen_bound Q i).trans (le_max_left _ _))

def sourceForm (x : V) : (Waves V →L[ℂ] Waves V) →ₗ[ℝ] ℝ where
  toFun T := ((T (unitVector x)) x).re
  map_add' _ _ := rfl
  map_smul' c T := by
    change (c • ((T (unitVector x)) x)).re = c * _
    rw [Complex.smul_re,smul_eq_mul]

theorem sourceForm_bound (T : Waves V →L[ℂ] Waves V) (x : V) :
    |sourceForm x T| ≤ ‖T‖ := by
  apply (Complex.abs_re_le_norm _).trans
  apply (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ _).trans
  have a := T.le_opNorm (unitVector x)
  rw [unitVector,lp.norm_single (by norm_num),norm_one,mul_one] at a
  exact a

def rootWeights : Law I := ⟨B.w,fun i => (B.positive i).le,B.normalized⟩

def spectralValue (f : ℝ → ℝ) :=
  (rootWeights (B := B)).mean (fun i => sourceForm (D.root E i) (cfc f D.A))

theorem spectral_power (n : ℕ) :
    D.spectralValue E (fun x => x^n) = D.traceMoment E n := by
  rw [spectralValue,cfc_pow_id D.A n (D.self_adjoint _)]
  rfl

theorem spectral_add (f g : ℝ → ℝ) (a : Continuous f) (b : Continuous g) :
    D.spectralValue E (fun x => f x + g x) = D.spectralValue E f + D.spectralValue E g := by
  unfold spectralValue
  rw [cfc_add _ _ _ a.continuousOn b.continuousOn,← map_add]
  simp only [map_add,Pi.add_def]

theorem spectral_scale (c : ℝ) (f : ℝ → ℝ) (h : Continuous f) :
    D.spectralValue E (fun x => c * f x) = c * D.spectralValue E f := by
  unfold spectralValue
  rw [cfc_const_mul c _ _ h.continuousOn,← smul_eq_mul,← map_smul]
  simp only [map_smul,Pi.smul_def]

theorem spectral_near {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g)
    {ε : ℝ} (u : 0 ≤ ε) (p : ∀ x ∈ D.interval, |f x - g x| ≤ ε) :
    |D.spectralValue E f - D.spectralValue E g| ≤ ε := by
  have w : ‖cfc f D.A - cfc g D.A‖ ≤ ε := by
    rw [← cfc_sub _ _ _ a.continuousOn b.continuousOn]
    exact norm_cfc_le u (fun x h => by rw [Real.norm_eq_abs]; exact p _ (D.contains h))
  rw [spectralValue,spectralValue,← map_sub]
  apply (Law.avg_abs _ _).trans
  rw [← (rootWeights (B := B)).avg_const ε]
  apply Law.mono
  intro i
  rw [Pi.sub_apply,← map_sub]
  exact (sourceForm_bound _ _).trans w

end GaussianWave.TypedTree

end

/-!
# Mean convergence for polynomial spectral tests
-/

noncomputable section
namespace GaussianWave.Types.Parts
open Fintype Counting Config Config.Numbering Filter Topology Polynomial
open scoped Classical

attribute [local instance 2000] shFinite

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (P : B.Parts) (D : TypedTree B V) (E : Expanding B)

def deviation (f : ℝ → ℝ) :=
  (draws P.color).mean (fun g => |P.spectralAverage g f - D.spectralValue E f|)

theorem deviation_nonneg (f : ℝ → ℝ) : 0 ≤ P.deviation D E f :=
  Law.mean_nonneg _ (fun _ => abs_nonneg _)

theorem spectral_add (g : Shuffle P.color) (f h : ℝ → ℝ) :
    P.spectralAverage g (fun x => f x + h x) = P.spectralAverage g f + P.spectralAverage g h := by
  unfold spectralAverage
  rw [← map_add]
  rfl

theorem spectral_scale (g : Shuffle P.color) (c : ℝ) (f : ℝ → ℝ) :
    P.spectralAverage g (fun x => c * f x) = c * P.spectralAverage g f := by
  unfold spectralAverage
  rw [← smul_eq_mul,← map_smul]
  rfl

theorem deviation_sum (f h : ℝ → ℝ) (a : Continuous f) (b : Continuous h) :
    P.deviation D E (fun x => f x + h x) ≤ P.deviation D E f + P.deviation D E h := by
  unfold deviation
  rw [← map_add]
  apply Law.mono
  intro g
  rw [P.spectral_add,D.spectral_add E _ _ a b,Pi.add_apply,add_sub_add_comm]
  exact abs_add_le _ _

theorem deviation_scale (c : ℝ) (f : ℝ → ℝ) (h : Continuous f) :
    P.deviation D E (fun x => c * f x) = |c| * P.deviation D E f := by
  unfold deviation
  rw [← smul_eq_mul,← map_smul]
  congr 1
  funext g
  rw [P.spectral_scale,D.spectral_scale E _ _ h,← mul_sub,abs_mul,Pi.smul_apply,smul_eq_mul]

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
include grow

theorem polynomial_L1 (p : ℝ[X]) :
    Tendsto (fun n => (Z n).deviation D E (fun x => p.eval x)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    simp only [eval_add]
    have e := a.add b
    rw [zero_add] at e
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
      (fun _ => deviation_nonneg _ _ _ _)
      (fun _ => deviation_sum _ _ _ _ _ p.continuous q.continuous)
  | monomial d c =>
    simp only [eval_monomial]
    have a := (moments_L1 D E Z grow d).const_mul |c|
    rw [mul_zero] at a
    apply a.congr'
    filter_upwards with n
    rw [deviation_scale _ _ _ _ _ (by fun_prop)]
    simp only [deviation,spectral_power,TypedTree.spectral_power]

end GaussianWave.Types.Parts

end

/-!
# Convergence of continuous spectral tests

Every continuous real test of the finite eigenvalues converges in
mean absolute error and in probability to the root spectral functional
of the infinite tree.
-/

noncomputable section
namespace GaussianWave.Types.Parts
open Fintype Counting Config Config.Numbering Filter Topology Polynomial
open scoped Classical

attribute [local instance 2000] shFinite

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (P : B.Parts) (D : TypedTree B V) (E : Expanding B)

theorem spectral_near {f h : ℝ → ℝ} {ε : ℝ} (p : ∀ x ∈ D.interval, |f x - h x| ≤ ε)
    (g : Shuffle P.color) : |P.spectralAverage g f - P.spectralAverage g h| ≤ ε := by
  unfold spectralAverage
  rw [← map_sub]
  apply (Law.avg_abs _ _).trans
  rw [← P.roots.avg_const ε]
  exact Law.mono _ (fun i => p _ (D.finite_contains P _ i))

theorem deviation_near {f h : ℝ → ℝ} (a : Continuous f) (b : Continuous h)
    {ε : ℝ} (u : 0 ≤ ε) (p : ∀ x ∈ D.interval, |f x - h x| ≤ ε) :
    P.deviation D E h ≤ P.deviation D E f + 2 * ε := by
  unfold deviation
  rw [← (draws P.color).avg_const (2*ε),← map_add]
  apply Law.mono
  intro g
  rw [Pi.add_apply]
  have e := P.spectral_near D p g
  have r := D.spectral_near E a b u p
  obtain ⟨x,y⟩ := abs_le.mp e
  obtain ⟨z,w⟩ := abs_le.mp r
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (P.spectralAverage g f - D.spectralValue E f),
    neg_le_abs (P.spectralAverage g f - D.spectralValue E f)]

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
include grow

theorem spectral_L1 (f : ℝ → ℝ) (h : Continuous f) :
    Tendsto (fun n => (Z n).deviation D E f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨p,u⟩ := exists_polynomial_near_of_continuousOn _ _ f
    (h.continuousOn (s := D.interval)) (ε/4) (by positivity)
  filter_upwards [(polynomial_L1 D E Z grow p).eventually
    (gt_mem_nhds (half_pos e))] with n a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((Z n).deviation_nonneg D E f)]
  have g := (Z n).deviation_near D E p.continuous h
    (show 0 ≤ ε/4 by positivity) (fun x r => (u x r).le)
  linarith

theorem spectral_in_probability (f : ℝ → ℝ) (h : Continuous f) :
    InProb (fun n => draws (Z n).color)
      (fun n g => (Z n).spectralAverage g f) (D.spectralValue E f) :=
  inProb_of_L1 (spectral_L1 D E Z grow f h)

theorem spectral_expectation (f : ℝ → ℝ) (h : Continuous f) :
    Tendsto (fun n => (draws (Z n).color).mean (fun g => (Z n).spectralAverage g f))
      atTop (𝓝 (D.spectralValue E f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [(spectral_L1 D E Z grow f h).eventually (gt_mem_nhds e)] with n a
  rw [Real.dist_eq,← (draws (Z n).color).avg_const (D.spectralValue E f),← map_sub]
  exact lt_of_le_of_lt (Law.avg_abs _ _) a

end GaussianWave.Types.Parts

end

/-!
# Finite matrix functions in an orthonormal eigenbasis
-/

noncomputable section
namespace GaussianWave.Eigenbasis
open Fintype Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (h : M.IsHermitian)

def apply (f : ℝ → ℝ) : Matrix ι ι ℝ :=
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  U * diagonal (fun i => f (h.eigenvalues i)) * star U

theorem one : apply h (fun _ => 1) = 1 := by
  simp only [apply,diagonal_one,mul_one]
  exact unitary.coe_mul_star_self _

theorem variable_eq : apply h (fun x => x) = M := h.spectral_theorem.symm

theorem times (f g : ℝ → ℝ) :
    apply h f * apply h g = apply h (fun x => f x * g x) := by
  simp only [apply,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (star _),unitary.coe_star_mul_self,mul_one,
    Matrix.mul_assoc _ (diagonal _) (diagonal _),diagonal_mul_diagonal]

theorem plus (f g : ℝ → ℝ) :
    apply h f + apply h g = apply h (fun x => f x + g x) := by
  simp only [apply,← Matrix.add_mul,← Matrix.mul_add,diagonal_add]

theorem minus (f g : ℝ → ℝ) :
    apply h f - apply h g = apply h (fun x => f x - g x) := by
  simp only [apply,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]

theorem scale (a : ℝ) (f : ℝ → ℝ) :
    a • apply h f = apply h (fun x => a * f x) := by
  simp only [apply]
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]
  rfl

theorem constant (a : ℝ) : apply h (fun _ => a) = a • (1 : Matrix ι ι ℝ) := by
  have g := scale h a (fun _ => 1)
  rw [one] at g
  simpa using g.symm

theorem inverse (f : ℝ → ℝ) (q : ∀ i, f (h.eigenvalues i) ≠ 0) :
    (apply h f)⁻¹ = apply h (fun x => (f x)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [times,← one h]
  simp only [apply,inv_mul_cancel₀ (q _)]

theorem det (f : ℝ → ℝ) : (apply h f).det = ∏ i, f (h.eigenvalues i) := by
  simp only [apply,det_mul,det_diagonal]
  rw [mul_comm,← mul_assoc,← det_mul,unitary.coe_star_mul_self,det_one,one_mul]

theorem pos (f : ℝ → ℝ) (q : ∀ i, 0 < f (h.eigenvalues i)) : (apply h f).PosDef := by
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have a : U * star U = 1 := unitary.coe_mul_star_self _
  apply (Matrix.PosDef.diagonal q).mul_mul_conjTranspose_same (B := U)
  intro x y e
  have b := congrArg (fun z => z ᵥ* star U) e
  simpa only [vecMul_vecMul,a,vecMul_one] using b

end GaussianWave.Eigenbasis

end
