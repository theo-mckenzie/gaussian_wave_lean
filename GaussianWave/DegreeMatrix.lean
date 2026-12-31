import GaussianWave.LocalConvergence
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Order.OrderIsoNat

/-! Paths are stored with their last outgoing port first. A step
extends the path, except that the precise reverse port pops its head. -/
noncomputable section
namespace GaussianWave.Types.Parts.Unfolding
open Config SimpleGraph SimpleGraph.Walk
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I} {P : B.Parts}
    (Q : Pairing P.Port) (o : P.Site)

def last : List P.Port → P.Site
  | [] => o
  | a :: _ => (Q.mate a).1

def valid : List P.Port → Prop
  | [] => True
  | a :: xs => valid xs ∧ a.1 = last Q o xs ∧ xs.head? ≠ some (Q.mate a)

abbrev Vertex := {xs // valid Q o xs}

def root : Vertex Q o := ⟨[],trivial⟩
def endpoint (x : Vertex Q o) := last Q o x.val
def depth (x : Vertex Q o) := x.val.length

def Step (x : Vertex Q o) (a : P.Port) (y : Vertex Q o) :=
  y.val = a :: x.val ∨ x.val = Q.mate a :: y.val

variable {Q o} {x y z : Vertex Q o} {a b : P.Port}
theorem Step.symm (e : Step Q o x a y) : Step Q o y (Q.mate a) x := by
  rw [Step,Q.back]
  exact Or.symm e

theorem Step.start (e : Step Q o x a y) : a.1 = endpoint Q o x := by
  rcases e with h|h
  · have s := y.property
    rw [h,valid] at s
    exact s.2.1
  rw [endpoint,h,last,Q.back]

theorem Step.finish (e : Step Q o x a y) : (Q.mate a).1 = endpoint Q o y :=
  e.symm.start

theorem Step.unique (e : Step Q o x a y) (f : Step Q o x a z) : y = z := by
  apply Subtype.ext
  rcases e with h|h <;> rcases f with t|t
  · exact h.trans t.symm
  · have u := y.property
    rw [h,valid] at u
    exact (u.2.2 (by rw [t]; rfl)).elim
  · have u := z.property
    rw [t,valid] at u
    exact (u.2.2 (by rw [h]; rfl)).elim
  exact (List.cons.inj (h.symm.trans t)).2

theorem Step.port (e : Step Q o x a y) (f : Step Q o x b y) : a = b := by
  rcases e with h|h <;> rcases f with t|t
  · exact (List.cons.inj (h.symm.trans t)).1
  · have p := congrArg List.length h
    have q := congrArg List.length t
    simp only [List.length_cons] at p q
    omega
  · have p := congrArg List.length h
    have q := congrArg List.length t
    simp only [List.length_cons] at p q
    omega
  exact Q.back.injective (List.cons.inj (h.symm.trans t)).1

theorem step_exists (x : Vertex Q o) (a : P.Port) (e : a.1 = endpoint Q o x) :
    ∃ y, Step Q o x a y := by
  by_cases s : x.val.head? = some (Q.mate a)
  · obtain ⟨xs,h⟩ := x
    cases xs with
    | nil => contradiction
    | cons b ys =>
      change some b = some (Q.mate a) at s
      exact ⟨⟨ys, (show valid Q o ys ∧ _ from h).1⟩, Or.inr (by simp [Option.some.inj s])⟩
  exact ⟨⟨a :: x.val,x.property,e,s⟩,Or.inl rfl⟩

variable (Q o)
def graph : SimpleGraph (Vertex Q o) where
  Adj x y := ∃ a, Step Q o x a y
  symm := by rintro x y ⟨a,h⟩; exact ⟨_,h.symm⟩
  loopless := by
    rintro x ⟨a,h|h⟩ <;>
      have p := congrArg List.length h <;> simp only [List.length_cons] at p <;> omega

theorem reachable (x : Vertex Q o) : (graph Q o).Reachable x (root Q o) := by
  obtain ⟨xs,h⟩ := x
  induction xs with
  | nil => exact Reachable.rfl
  | cons a xs ih =>
    rw [valid] at h
    let y : Vertex Q o := ⟨xs,h.1⟩
    have e : (graph Q o).Adj y ⟨a::xs,h⟩ := ⟨a,Or.inl rfl⟩
    exact e.symm.reachable.trans (ih h.1)

theorem acyclic : (graph Q o).IsAcyclic := by
  intro x p hc
  have hn : p.support.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr (start_mem_support _)⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image _ (depth Q o) hn
  have hm := List.mem_toFinset.mp hr
  let q := p.rotate hm
  have hq : q.IsCycle := hc.rotate hm
  have lower {u} (ha : (graph Q o).Adj r u) (hu : u ∈ q.support) :
      u.val = r.val.tail := by
    have he : u ∈ p.support := by
      rw [← mem_verts_toSubgraph, ← p.toSubgraph_rotate hm]
      exact q.mem_verts_toSubgraph.mpr hu
    have le : u.val.length ≤ r.val.length := hmax u (List.mem_toFinset.mpr he)
    obtain ⟨a,e|e⟩ := ha
    · rw [e,List.length_cons] at le
      omega
    rw [e,List.tail_cons]
  exact hq.snd_ne_penultimate (Subtype.ext
    ((lower (adj_snd hq.not_nil) (q.getVert_mem_support 1)).trans
      (lower (adj_penultimate hq.not_nil).symm (q.getVert_mem_support _)).symm))

theorem isTree : (graph Q o).IsTree := by
  letI : Nonempty (Vertex Q o) := ⟨root Q o⟩
  exact ⟨⟨fun x y => (reachable Q o x).trans (reachable Q o y).symm⟩, acyclic Q o⟩

end GaussianWave.Types.Parts.Unfolding

end

/-! Integer sizes from detailed balance. Propagate rational proportions
along paths and clear the denominators simultaneously. -/
noncomputable section
namespace GaussianWave.Types
open Config Counting Fintype Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I} (E : Expanding B)

include E in
theorem proportions (a i : I) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ B.w a * p = B.w i * q := by
  induction E.connected a i with
  | refl => exact ⟨1,1,by decide,by decide,rfl⟩
  | @tail i j _ t ih =>
    obtain ⟨p,q,u,v,h⟩ := ih
    obtain ⟨s,hs⟩ := t
    have m : (B.slots i j).Nonempty := ⟨s,(B.mem_slots i j s).mpr hs⟩
    have r : B.w i * B.degTo i j = B.w j * B.degTo j i := B.balance i j
    refine ⟨p * B.degTo i j, q * B.degTo j i,
      Nat.mul_pos u (Finset.card_pos.mpr m),
      Nat.mul_pos v (Finset.card_pos.mpr (B.block_nonempty i j m)),?_⟩
    rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc,h,mul_right_comm,r,mul_right_comm,mul_assoc]

include E in
theorem integral_weights :
    ∃ N : ℕ, 0 < N ∧ ∃ n : I → ℕ, ∀ i, (n i : ℝ) = N * B.w i := by
  obtain ⟨a,_⟩ := E.branch
  choose p q u v h using proportions E a
  let L := ∏ i, q i
  have l : 0 < L := Finset.prod_pos fun i _ => v i
  choose k f using fun i => show ∃ d, L = q i * d from
    Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  let n (i : I) := p i * k i
  let N := ∑ i, n i
  have e (i : I) : B.w a * (n i : ℝ) = B.w i * L := by
    unfold n
    rw [Nat.cast_mul,← mul_assoc,h i,mul_assoc,← Nat.cast_mul,← f]
  have t : B.w a * (N : ℝ) = L := by
    unfold N
    rw [Nat.cast_sum,Finset.mul_sum]
    simp_rw [e]
    rw [← Finset.sum_mul,B.normalized,one_mul]
  refine ⟨N,?_,n,fun i => ?_⟩
  · by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,mul_zero] at t
    exact (Nat.cast_pos.mpr l : (0:ℝ) < L).ne t
  apply mul_left_cancel₀ (B.positive a).ne'
  rw [e,← mul_assoc,t,mul_comm]

include E in
theorem growing_sizes : ∃ Z : ℕ → B.Parts, StrictMono fun i => (Z i).N := by
  obtain ⟨N,p,n,u⟩ := integral_weights E
  let Z (i : ℕ) : B.Parts :=
    { N := 2 * (i+1) * N
      n := fun j => 2 * (i+1) * n j
      size := Nat.mul_pos (by omega) p
      ratio := by intro j; rw [Nat.cast_mul,Nat.cast_mul (2 * (i+1)),u,mul_assoc]
      even := by intro j; exact ((even_two.mul_right _).mul_right _).mul_right _ }
  refine ⟨Z,fun i j h => ?_⟩
  exact Nat.mul_lt_mul_of_pos_right (by omega : 2 * (i+1) < 2 * (j+1)) p

end GaussianWave.Types

end

/-! The endpoint map is a typed covering and each edge uses a unique port.
This also constructs the universal cover for any expanding degree matrix. -/
noncomputable section
namespace GaussianWave.Types.Parts.Unfolding
open Config SimpleGraph SimpleGraph.Walk
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I} {P : B.Parts}
    (Q : Pairing P.Port) (o : P.Site)

def follow (x : Vertex Q o) (i : P.Out (endpoint Q o x)) : Vertex Q o :=
  (step_exists x (P.send _ i) rfl).choose

theorem follows (x : Vertex Q o) (i : P.Out (endpoint Q o x)) :
    Step Q o x (P.send _ i) (follow Q o x i) :=
  (step_exists x (P.send _ i) rfl).choose_spec

theorem unique_local (x : Vertex Q o) : Function.Injective (follow Q o x) := by
  intro i j h
  have e := follows Q o x i
  rw [h] at e
  have b := e.port (follows Q o x j)
  exact eq_of_heq (Sigma.mk.inj b).2

theorem onto_local (x y : Vertex Q o) (h : (graph Q o).Adj x y) :
    ∃ i, follow Q o x i = y := by
  obtain ⟨⟨s,t⟩,e⟩ := h
  have q : s = endpoint Q o x := e.start
  subst s
  exact ⟨t,(follows Q o x t).unique e⟩

def edges (x : Vertex Q o) : P.Out (endpoint Q o x) ≃ (graph Q o).neighborSet x :=
  Equiv.ofBijective (fun i => ⟨follow Q o x i,_,follows Q o x i⟩)
    ⟨fun _ _ h => unique_local Q o x (congrArg Subtype.val h),by
      rintro ⟨y,h⟩
      obtain ⟨i,e⟩ := onto_local Q o x y h
      exact ⟨i,Subtype.ext e⟩⟩

variable (q : Q.Respects P.color (Equiv.prodComm I I))
include q in
theorem edge_type (x : Vertex Q o) (i : P.Out (endpoint Q o x)) :
    (endpoint Q o ((edges Q o x) i).val).1 = i.1 := by
  change (endpoint Q o (follow Q o x i)).1 = i.1
  rw [← (follows Q o x i).finish]
  exact congrArg Prod.fst (q (P.send _ i))

def slots (x : Vertex Q o) {a : I} (e : (endpoint Q o x).1 = a) :
    Fin (B.deg a) ≃ (graph Q o).neighborSet x :=
  (finCongr (congrArg B.deg e.symm)).trans ((P.identify _).trans (edges Q o x))

def tree (q : Q.Respects P.color (Equiv.prodComm I I)) : TypedTree B (Vertex Q o) where
  graph := graph Q o
  tree := isTree Q o
  ty x := (endpoint Q o x).1
  slots {x _} e := slots Q o x e
  slot_type := by
    intro x i e k
    subst i
    exact (edge_type Q o q x _).trans (P.identify_type _ k)

def atNode (x : Vertex Q o) : P.Chart (tree Q o q) x where
  atSite := endpoint Q o x
  typed := rfl
  ports := (edges Q o x).symm
  port_type := by
    intro y
    obtain ⟨i,rfl⟩ := (edges Q o x).surjective y
    exact (congrArg Sigma.fst ((edges Q o x).symm_apply_apply i)).trans
      (edge_type Q o q x i).symm

theorem chart_step {x y : Vertex Q o} (a : (tree Q o q).graph.Adj x y) :
    Step Q o x ((atNode Q o q x).port a) y := by
  let z : (graph Q o).neighborSet x := ⟨y,a⟩
  have h := follows Q o x ((edges Q o x).symm z)
  have w : follow Q o x ((edges Q o x).symm z) = y :=
    congrArg Subtype.val ((edges Q o x).apply_symm_apply z)
  rw [w] at h
  exact h

def projection : P.Cover (tree Q o q) Q where
  chart := atNode Q o q
  linked a := (chart_step Q o q a).symm.port (chart_step Q o q a.symm)

theorem projection_vertex (x : Vertex Q o) : (projection Q o q).map x = endpoint Q o x := rfl

theorem projection_root : (projection Q o q).map (root Q o) = o := rfl

theorem root_type : (tree Q o q).ty (root Q o) = o.1 := rfl

end GaussianWave.Types.Parts.Unfolding

namespace GaussianWave.Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Parts.Unfolding

theorem universal_exists (E : Expanding B) (i : I) :
    ∃ (V : Type) (D : TypedTree B V) (o : V), D.ty o = i := by
  obtain ⟨Z,_⟩ := growing_sizes E
  let P := Z 0
  have h : 0 < P.n i := by
    apply (Nat.cast_pos (α := ℝ)).mp
    rw [P.ratio]
    exact mul_pos (Nat.cast_pos.mpr P.size) (B.positive i)
  let v : P.Site := ⟨i,0,h⟩
  exact ⟨_,tree P.template v P.balanced.respects,_,root_type P.template v P.balanced.respects⟩

end GaussianWave.Types

end

/-! Uniqueness of the typed universal cover. A prescribed correspondence
of the incident slots at a root extends to the full tree. -/
noncomputable section
namespace GaussianWave
open SimpleGraph
namespace Tree
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem iso_of_local (tree : G.IsTree) (target : H.IsTree) (f : V → W)
    (adj : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y))
    (lift : ∀ x y, H.Adj (f x) y → ∃ z, G.Adj x z ∧ f z = y)
    (inj : ∀ {x y z}, G.Adj x y → G.Adj x z → f y = f z → y = z) :
    ∃ e : G ≃g H, ∀ x, e x = f x := by
  obtain ⟨r⟩ := tree.isConnected.nonempty
  let Y (x : W) := {v // f v = x}
  let R : ∀ {x y}, H.Adj x y → Y x → Y y → Prop := fun _ a b => G.Adj a.val b.val
  have step {x y} (h : H.Adj x y) (a : Y x) : ∃ b : Y y, R h a b := by
    obtain ⟨z, hz, he⟩ := lift a.val y (by rw [a.property]; exact h)
    exact ⟨⟨z, he⟩, hz⟩
  obtain ⟨s, hs, hrel⟩ := extension (X := Y) target R (fun _ _ _ e => G.symm e)
    step (f r) (⟨r, rfl⟩ : Y (f r))
  let g (x : W) := (s x).val
  have hg {x y} (h : H.Adj x y) : G.Adj (g x) (g y) := hrel h
  have right : Function.RightInverse g f := fun x => (s x).property
  have left : Function.LeftInverse g f := by
    apply everywhere tree (fun x => g (f x) = x) r
    · exact congrArg Subtype.val hs
    · intro x y h hx
      have e := hg (adj h)
      rw [hx] at e
      exact inj e h (right _)
  let e : V ≃ W := ⟨f, g, left, right⟩
  have iff_adj {x y} : H.Adj (e x) (e y) ↔ G.Adj x y := by
    refine ⟨fun h => ?_, fun h => adj h⟩
    have h' : G.Adj (g (f x)) (g (f y)) := hg h
    rwa [left x, left y] at h'
  exact ⟨⟨e, iff_adj⟩, fun _ => rfl⟩

end Tree

namespace TypedTree
variable {I V W : Type*} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (C : TypedTree B W) {a : I} {x y : V}

structure Correspondence (x : V) where
  image : W
  same : C.ty image = D.ty x
  perm : D.graph.neighborSet x ≃ C.graph.neighborSet image
  types : ∀ n, C.ty (perm n).val = D.ty n.val

def align {y : W} (hx : D.ty x = a) (hy : C.ty y = a) : D.Correspondence C x where
  image := y
  same := hy.trans hx.symm
  perm := (D.slots hx).symm.trans (C.slots hy)
  types n := by
    obtain ⟨i, rfl⟩ := (D.slots hx).surjective n
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, D.slot_type,C.slot_type]

/-- A prescribed incident edge may be matched to any edge of the same endpoint types. -/
theorem align_pair {y : W} (he : C.ty y = D.ty x)
    (u : D.graph.neighborSet x) (v : C.graph.neighborSet y)
    (h : C.ty v.val = D.ty u.val) :
    ∃ A : D.Correspondence C x, A.image = y ∧ (A.perm u).val = v.val := by
  classical
  let A := D.align C (x := x) rfl he
  let w : C.graph.neighborSet y := A.perm u
  have e : C.ty w.val = C.ty v.val := (A.types u).trans h.symm
  have same (n : C.graph.neighborSet y) : C.ty (Equiv.swap w v n).val = C.ty n.val := by
    by_cases h₁ : n = w
    · rw [h₁, Equiv.swap_apply_left]; exact e.symm
    by_cases h₂ : n = v
    · rw [h₂, Equiv.swap_apply_right]; exact e
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  refine ⟨⟨y, he, A.perm.trans (Equiv.swap w v), fun n =>
    (same _).trans (A.types n)⟩, rfl, ?_⟩
  exact congrArg Subtype.val (Equiv.swap_apply_left w v)

def fits (h : D.graph.Adj x y) (A : D.Correspondence C x) (B' : D.Correspondence C y) :=
  (A.perm ⟨y, h⟩).val = B'.image ∧ (B'.perm ⟨x, h.symm⟩).val = A.image

theorem along (h : D.graph.Adj x y) (A : D.Correspondence C x) : ∃ B', D.fits C h A B' := by
  let v := A.perm ⟨y, h⟩
  have hv : C.graph.Adj A.image v.val := v.property
  obtain ⟨B', hb, he⟩ := D.align_pair C (x := y) (y := v.val) (A.types ⟨y,h⟩)
    ⟨x, h.symm⟩ ⟨A.image, hv.symm⟩ A.same
  exact ⟨B', hb.symm, he⟩

theorem extend_to (A : D.Correspondence C x) :
    ∃ e : D.graph ≃g C.graph, (∀ v, C.ty (e v) = D.ty v) ∧ e x = A.image ∧
      ∀ u : D.graph.neighborSet x, e u.val = (A.perm u).val := by
  obtain ⟨p, hp, h⟩ := Tree.extension (X := D.Correspondence C) D.tree (D.fits C)
    (fun _ _ _ h => h.symm) (D.along C) x A
  let f (v : V) := (p v).image
  have val (v : V) (u : D.graph.neighborSet v) : ((p v).perm u).val = f u.val :=
    (h (show D.graph.Adj v u.val from u.property)).1
  have adj {v w : V} (hw : D.graph.Adj v w) : C.graph.Adj (f v) (f w) := by
    rw [← val v ⟨w, hw⟩]
    exact ((p v).perm ⟨w, hw⟩).property
  have lift (v : V) (w : W) (hw : C.graph.Adj (f v) w) : ∃ u, D.graph.Adj v u ∧ f u = w := by
    obtain ⟨u, hu⟩ := (p v).perm.surjective ⟨w, hw⟩
    exact ⟨u.val, u.property, (val v u).symm.trans (congrArg Subtype.val hu)⟩
  have inj {v w z : V} (hw : D.graph.Adj v w) (hz : D.graph.Adj v z) (he : f w = f z) :
      w = z := by
    have eq : (p v).perm ⟨w, hw⟩ = (p v).perm ⟨z, hz⟩ := Subtype.ext
      ((val v ⟨w,hw⟩).trans (he.trans (val v ⟨z,hz⟩).symm))
    exact congrArg Subtype.val ((p v).perm.injective eq)
  obtain ⟨e, he⟩ := Tree.iso_of_local D.tree C.tree f adj lift inj
  refine ⟨e, fun v => ?_, ?_, fun u => ?_⟩
  · rw [he]; exact (p v).same
  · rw [he]; exact congrArg Correspondence.image hp
  · rw [he, ← val x u, hp]

theorem rooted_iso (w : W) (h : C.ty w = D.ty x) :
    ∃ e : D.graph ≃g C.graph, (∀ v, C.ty (e v) = D.ty v) ∧ e x = w := by
  obtain ⟨e,s,t,_⟩ := D.extend_to C (D.align C rfl h)
  exact ⟨e,s,t⟩

theorem iso (E : Expanding B) : ∃ e : D.graph ≃g C.graph, ∀ v, C.ty (e v) = D.ty v := by
  obtain ⟨x⟩ := D.tree.isConnected.nonempty
  obtain ⟨w,h⟩ := C.types_onto E (D.ty x)
  obtain ⟨e,t,_⟩ := D.rooted_iso C w h
  exact ⟨e,t⟩

end TypedTree
end GaussianWave

end

/-! Directed slots describe exactly the symmetric adjacency matrices
with even diagonal. Connectedness forces the common fiber size. -/
noncomputable section
namespace GaussianWave.Types
open Config Counting Fintype Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I} (E : Expanding B)

namespace Base
variable (B)
def tag (a : B.Dart) : I × I := (a.1,a.2.1)

theorem tag_count (i j : I) : count (tag B) (i,j) = B.degTo i j := by
  let f : Fin (B.degTo i j) ≃ {a // tag B a = (i,j)} :=
    { toFun := fun k => ⟨⟨i,j,k⟩,rfl⟩
      invFun := fun a => Fin.cast (congrArg (fun t => B.degTo t.1 t.2) a.property) a.val.2.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨s,t,k⟩,h⟩
        change (s,t) = (i,j) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        rfl }
  exact same_card.trans ((card_congr f).symm.trans (card_fin _))

variable {B} (R : B.Base)
theorem rev_tag (a : B.Dart) : tag B (R.rev a) = (tag B a).swap :=
  Prod.ext (R.reverse a) (R.reverse_dest a)

include R in
theorem symmetric (i j : I) : B.degTo i j = B.degTo j i := by
  let f (s t : I) (a : {a // tag B a = (s,t)}) : {a // tag B a = (t,s)} :=
    ⟨R.rev a.val,by rw [rev_tag,a.property];rfl⟩
  let g : {a // tag B a = (i,j)} ≃ {a // tag B a = (j,i)} :=
    ⟨f i j,f j i,fun a => Subtype.ext (R.edge.back _),fun a => Subtype.ext (R.edge.back _)⟩
  rw [← tag_count,← tag_count]
  exact same_card.trans ((card_congr g).trans same_card)

include R in
theorem diagonal (i : I) : Even (B.degTo i i) := by
  let A := {a // tag B a = (i,i)}
  let q : Pairing A :=
    { mate := fun a => ⟨R.rev a.val,by rw [rev_tag,a.property];rfl⟩
      back := fun a => Subtype.ext (R.edge.back _)
      free := fun a h => R.rev_free _ (congrArg Subtype.val h) }
  have t : B.degTo i i = card A := (tag_count B i i).symm.trans same_card
  rw [t,← card_congr q.layout,card_prod,card_bool]
  exact even_two.mul_left _

theorem exists_iff : Nonempty B.Base ↔
    (∀ i j, B.degTo i j = B.degTo j i) ∧ (∀ i, Even (B.degTo i i)) := by
  constructor
  · rintro ⟨R⟩
    exact ⟨R.symmetric,R.diagonal⟩
  rintro ⟨h,e⟩
  have u : Balanced (tag B) (Equiv.prodComm I I) := by
    refine ⟨fun _ => rfl,?_,?_⟩
    · rintro ⟨i,j⟩
      change count (tag B) (i,j) = count (tag B) (j,i)
      rw [tag_count,tag_count,h]
    · rintro ⟨i,j⟩ a
      have : j = i := congrArg Prod.fst a
      rw [this,tag_count]
      exact e i
  exact ⟨⟨u.pairing,fun a => congrArg Prod.fst (u.respects a)⟩⟩

include E R

theorem uniform (i j : I) : B.w i = B.w j := by
  induction E.connected i j with
  | refl => rfl
  | @tail a b _ h ih =>
    obtain ⟨k,t⟩ := h
    have m : 0 < B.degTo a b := Finset.card_pos.mpr ⟨k,(B.mem_slots _ _ _).mpr t⟩
    have v : B.w a * B.degTo a b = B.w b * B.degTo b a := B.balance a b
    rw [R.symmetric b a] at v
    exact ih.trans (mul_right_cancel₀ (Nat.cast_pos.mpr m).ne' v)

theorem fibers (P : B.Parts) : P.equalFibers := by
  intro i j
  apply Nat.cast_injective (R := ℝ)
  rw [P.ratio,P.ratio,R.uniform E i j]

end Base
end GaussianWave.Types

end

/-! Input interface for an expanding integer degree matrix.
The enumeration of slots is constructed, including zero entries. -/
noncomputable section
namespace GaussianWave
open Fintype Matrix
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]

structure DegreeMatrix (I : Type) [Fintype I] [DecidableEq I] where
  d : Matrix I I ℕ
  q : I → ℝ
  positive : ∀ i, 0 < q i
  normalized : ∑ i, q i = 1
  balance : ∀ i j, q i * d i j = q j * d j i
  connected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < d a b) i j
  minimum : ∀ i, 2 ≤ ∑ j, d i j
  branch : ∃ i, 3 ≤ ∑ j, d i j

namespace DegreeMatrix
variable (M : DegreeMatrix I)
def enumerate (i : I) : Fin (∑ j, M.d i j) ≃ Σ j, Fin (M.d i j) :=
  Fintype.equivOfCardEq (by rw [card_fin,card_sigma]; simp)

def dst (i : I) (k : Fin (∑ j, M.d i j)) := (M.enumerate i k).1

theorem enumerate_count (i j : I) :
    (Finset.univ.filter (fun k => M.dst i k = j)).card = M.d i j := by
  let f : Fin (M.d i j) ≃ {k // M.dst i k = j} :=
    { toFun := fun t => ⟨(M.enumerate i).symm ⟨j,t⟩,by simp [dst]⟩
      invFun := fun k => Fin.cast (congrArg (M.d i) k.property) ((M.enumerate i) k.val).2
      left_inv := by
        intro k
        apply Fin.ext
        exact congrArg (fun z : Σ a, Fin (M.d i a) => z.2.val)
          ((M.enumerate i).apply_symm_apply ⟨j,k⟩)
      right_inv := by
        rintro ⟨k,h⟩
        apply Subtype.ext
        apply (M.enumerate i).injective
        simp only [Equiv.apply_symm_apply]
        unfold dst at h
        subst j
        rfl }
  rw [← Fintype.card_subtype]
  exact (card_congr f).symm.trans (card_fin _)

def types : Types I where
  deg i := ∑ j, M.d i j
  dst := M.dst
  w := M.q
  positive := M.positive
  normalized := M.normalized
  balance i j := by rw [M.enumerate_count,M.enumerate_count]; exact M.balance i j

theorem count (i j : I) : M.types.degTo i j = M.d i j := M.enumerate_count i j

theorem positive_iff (i j : I) : 0 < M.d i j ↔ M.types.adj i j := by
  rw [← M.count,Types.degTo,Finset.card_pos]
  exact exists_congr fun k => M.types.mem_slots i j k

theorem expanding : Expanding M.types where
  min_degree := M.minimum
  branch := M.branch
  connected i j := by
    induction M.connected i j with
    | refl => exact .refl
    | tail _ h ih => exact .tail ih ((M.positive_iff _ _).mp h)

theorem unique_weights (w : I → ℝ) (n : ∑ i, w i = 1)
    (b : ∀ i j, w i * M.d i j = w j * M.d j i) : w = M.q := by
  obtain ⟨o,ho⟩ := M.branch
  clear ho
  have e (i : I) : M.q o * w i = w o * M.q i := by
    induction M.connected i o with
    | refl => exact mul_comm _ _
    | @tail j k _ h ih =>
      apply mul_right_cancel₀ (Nat.cast_pos.mpr (show 0 < M.d k j from by
        have u := M.balance j k
        have t : 0 < M.d j k := h
        by_contra! a
        rw [Nat.eq_zero_of_le_zero a,Nat.cast_zero,mul_zero] at u
        exact (mul_pos (M.positive j) (Nat.cast_pos.mpr t)).ne' u)).ne'
      rw [mul_right_comm,← M.balance,mul_right_comm,ih,mul_right_comm,← b,mul_right_comm]
  have h : M.q o = w o := by
    simpa only [← Finset.mul_sum,n,M.normalized,mul_one] using
      (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => e i))
  exact funext fun i => mul_left_cancel₀ (M.positive o).ne' ((e i).trans (by rw [h]))

theorem base_iff : Nonempty M.types.Base ↔ M.d.IsSymm ∧ ∀ i, Even (M.d i i) := by
  rw [Types.Base.exists_iff]
  simp only [M.count]
  exact and_congr (by
    constructor
    · intro h
      exact Matrix.ext fun i j => h j i
    · intro h i j
      exact congrArg (fun A => A j i) h) Iff.rfl

def admissible (N : ℕ) := 0 < N ∧ ∃ n : I → ℕ,
  (∀ i, (n i : ℝ) = N * M.q i) ∧ (∀ i, Even (n i * M.d i i))

theorem parts_iff (N : ℕ) :
    M.admissible N ↔ ∃ P : M.types.Parts, P.N = N := by
  constructor
  · rintro ⟨p,n,r,e⟩
    exact ⟨⟨N,n,p,r,fun i => by rw [M.count]; exact e i⟩,rfl⟩
  rintro ⟨P,rfl⟩
  exact ⟨P.size,P.n,P.ratio,fun i => by rw [← M.count]; exact P.even i⟩

theorem large (m : ℕ) : ∃ N ≥ m, M.admissible N := by
  obtain ⟨Z,g⟩ := Types.growing_sizes M.expanding
  exact ⟨_,g.id_le m,(M.parts_iff _).mpr ⟨Z m,rfl⟩⟩

theorem cover (i : I) : ∃ (V : Type) (D : TypedTree M.types V) (o : V), D.ty o = i :=
  Types.universal_exists M.expanding i

end DegreeMatrix
end GaussianWave

end

/-! Enumerate every admissible size exactly once. This identifies limits
indexed by a strictly increasing sequence with the full size filter. -/
noncomputable section
namespace GaussianWave.Types
open Config Counting Fintype Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I} (E : Expanding B)

namespace Parts
theorem ext_size {P Q : B.Parts} (e : P.N = Q.N) : P = Q := by
  have f : P.n = Q.n := by
    funext i
    apply Nat.cast_injective (R := ℝ)
    rw [P.ratio,Q.ratio,e]
  cases P
  cases Q
  simp only at f e
  subst_vars
  rfl

def sizes (B : Types I) := {n : ℕ | ∃ Q : B.Parts, Q.N = n}

include E in
theorem sizes_infinite : (sizes B).Infinite := by
  obtain ⟨Z,g⟩ := growing_sizes E
  refine (Set.infinite_range_of_injective g.injective).mono ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨Z n,rfl⟩

def sizeOrder (E : Expanding B) : ℕ ≃o sizes B := by
  letI := (sizes_infinite E).to_subtype
  exact Nat.Subtype.orderIsoOfNat (sizes B)

def enumerate (E : Expanding B) (n : ℕ) : B.Parts := ((sizeOrder E n).property).choose

theorem size_n (n : ℕ) : (enumerate E n).N = (sizeOrder E n).val :=
  ((sizeOrder E n).property).choose_spec

theorem increasing : StrictMono fun n => (enumerate E n).N := by
  intro i j h
  simp only [size_n]
  exact (sizeOrder E).strictMono h

theorem covers : Function.Surjective (enumerate E) := by
  intro P
  obtain ⟨n,h⟩ := (sizeOrder E).surjective ⟨P.N,P,rfl⟩
  exact ⟨n,ext_size ((size_n E n).trans (congrArg Subtype.val h))⟩

def large (B : Types I) := comap (N (B := B)) atTop

theorem along_all : map (enumerate E) atTop = large B := by
  ext S
  change (∀ᶠ i in atTop, enumerate E i ∈ S) ↔ S ∈ comap N atTop
  constructor
  · intro h
    obtain ⟨i,f⟩ := eventually_atTop.1 h
    refine ⟨_,Ici_mem_atTop (enumerate E i).N,?_⟩
    intro Q t
    obtain ⟨j,rfl⟩ := covers E Q
    exact f j ((increasing E).le_iff_le.mp t)
  have a : Tendsto (enumerate E) atTop (large B) :=
    tendsto_comap_iff.mpr (increasing E).tendsto_atTop
  exact fun h => a h

theorem all_limit {A : Type} {F : Filter A} {f : B.Parts → A} :
    Tendsto (fun n => f (enumerate E n)) atTop F ↔ Tendsto f (large B) F := by
  rw [← along_all E]
  exact tendsto_map'_iff.symm

end Parts
end GaussianWave.Types

end

/-! Matrix laws along the filter of all admissible sizes. The alternative
ensembles require no assumptions on the existence or choice of a subsequence. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant

namespace EverySize
variable (Λ : Set ℝ) (c : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (j : ℕ) {ε δ : ℝ} (p : 0 < ε)
include c r p
theorem configuration_basis (d : 0 < δ) :
    Tendsto (fun P : B.Parts => P.graphProb (draws P.color)
      (P.basisFailure D E Λ j ε δ)) (large B) (𝓝 0) :=
  (all_limit E).mp (basis_transfer D E (enumerate E) _ Λ c r j p d
    ((Ensemble.configuration B).model _ (fun _ => trivial) (increasing E)))

theorem simple_basis (d : 0 < δ) :
    Tendsto (fun P : B.Parts => P.uniformSimple (P.basisFailure D E Λ j ε δ))
      (large B) (𝓝 0) :=
  (all_limit E).mp (simple_eigenbases D E _ (increasing E) Λ c r j p d)

theorem lift_basis (d : 0 < δ) (R : B.Base) (i : I) :
    Tendsto (fun P : B.Parts => P.uniformLift R (R.fibers E P) i
      (P.basisFailure D E Λ j ε δ)) (large B) (𝓝 0) :=
  (all_limit E).mp (lift_eigenbases D E _ (increasing E) Λ c r j p d R
    (fun n => R.fibers E (enumerate E n)) i)

theorem configuration_gaussian :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) →
      Tendsto (fun P : B.Parts => P.chance (P.superFailure D E j Λ h ε (τ P.N)))
        (large B) (𝓝 0) := by
  obtain ⟨h₀,u,b⟩ := iterated_superpositions D E j Λ c r _ (growing _ (increasing E)) p
  exact ⟨h₀,u,fun h a v τ t => (all_limit E).mp
    (b h a v _ (t.comp (increasing E).tendsto_atTop))⟩

theorem simple_gaussian :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) →
      Tendsto (fun P : B.Parts => P.simpleMean (P.matrixRisk D E j Λ h ε (τ P.N)))
        (large B) (𝓝 0) := by
  obtain ⟨h₀,u,b⟩ := simple_superpositions D E j Λ ε _ (growing _ (increasing E)) c r p
  exact ⟨h₀,u,fun h a v τ t => (all_limit E).mp
    (b h a v _ (t.comp (increasing E).tendsto_atTop))⟩

theorem lift_gaussian (R : B.Base) (i : I) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) →
      Tendsto (fun P : B.Parts => P.liftRisk D E j Λ h ε (τ P.N) R (R.fibers E P) i)
        (large B) (𝓝 0) := by
  obtain ⟨h₀,u,b⟩ := lift_superpositions D E j Λ ε _ (growing _ (increasing E)) c r R
    (fun n => R.fibers E (enumerate E n)) i p
  exact ⟨h₀,u,fun h a v τ t => (all_limit E).mp
    (b h a v _ (t.comp (increasing E).tendsto_atTop))⟩

end EverySize
end Types.Parts
end GaussianWave

end
