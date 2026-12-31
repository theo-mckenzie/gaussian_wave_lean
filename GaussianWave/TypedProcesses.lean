import GaussianWave.HeatEndpoints
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Two lifting facts on trees

A symmetric local compatibility condition with at least one choice
across each edge can be satisfied globally, starting at any prescribed
value. In particular, a locally bijective endomorphism of a tree is an
automorphism. No finiteness or countability condition on vertices is used.
-/

noncomputable section
namespace GaussianWave.Tree
open SimpleGraph SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {X : V → Type*}

def follow (step : ∀ {x y}, G.Adj x y → X x → X y) {u v : V}
    (p : G.Walk u v) (a : X v) : X u :=
  Walk.rec (motive := fun x y _ => X y → X x)
    (fun z => z) (fun h _ ih z => step h.symm (ih z)) p a

theorem extension (tree : G.IsTree) (R : ∀ {x y}, G.Adj x y → X x → X y → Prop)
    (symm : ∀ {x y} (h : G.Adj x y) (a : X x) (b : X y), R h a b → R h.symm b a)
    (step : ∀ {x y} (h : G.Adj x y) (a : X x), ∃ b : X y, R h a b)
    (r : V) (a : X r) :
    ∃ f : ∀ v, X v, f r = a ∧ ∀ {x y} (h : G.Adj x y), R h (f x) (f y) := by
  classical
  let p (v : V) := (tree.existsUnique_path v r).exists.choose
  have hp (v : V) : (p v).IsPath := (tree.existsUnique_path v r).exists.choose_spec
  have unique (v : V) {q : G.Walk v r} (hq : q.IsPath) : p v = q :=
    (tree.existsUnique_path v r).unique (hp v) hq
  let next : ∀ {x y}, G.Adj x y → X x → X y := fun h b => (step h b).choose
  refine ⟨fun v => follow next (p v) a, ?_, ?_⟩
  · dsimp only
    rw [unique r (q := nil) IsPath.nil]
    rfl
  · intro x y h
    dsimp only
    by_cases hy : y ∈ (p x).support
    · obtain ⟨q, s, hq, hs, eq⟩ := (hp x).mem_support_iff_exists_append.mp hy
      have e : q = cons h nil :=
        (tree.existsUnique_path x y).unique hq (IsPath.nil.cons (by simpa using h.ne))
      rw [eq, e, cons_append, nil_append, ← unique _ hs]
      exact symm h.symm _ _ (step h.symm (follow next (p y) a)).choose_spec
    · rw [unique y (q := cons h.symm (p x)) ((hp x).cons hy)]
      exact (step h (follow next (p x) a)).choose_spec

theorem everywhere (tree : G.IsTree) (P : V → Prop) (r : V) (hr : P r)
    (step : ∀ {x y}, G.Adj x y → P x → P y) : ∀ v, P v := by
  have lift {x y} (p : G.Walk x y) : P y → P x := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hp => step h.symm (ih hp)
  exact fun v => lift (tree.existsUnique_path v r).exists.choose hr

/-- A map f on a tree lifting each incident edge uniquely is an isomorphism. -/
theorem auto_of_local (tree : G.IsTree) (f : V → V)
    (adj : ∀ {x y}, G.Adj x y → G.Adj (f x) (f y))
    (lift : ∀ x y, G.Adj (f x) y → ∃ z, G.Adj x z ∧ f z = y)
    (inj : ∀ {x y z}, G.Adj x y → G.Adj x z → f y = f z → y = z) :
    ∃ e : G ≃g G, ∀ x, e x = f x := by
  obtain ⟨r⟩ := tree.isConnected.nonempty
  let Y (x : V) := {v // f v = x}
  let R : ∀ {x y}, G.Adj x y → Y x → Y y → Prop := fun _ a b => G.Adj a.val b.val
  have step {x y} (h : G.Adj x y) (a : Y x) : ∃ b : Y y, R h a b := by
    obtain ⟨z, hz, he⟩ := lift a.val y (by rw [a.property]; exact h)
    exact ⟨⟨z, he⟩, hz⟩
  obtain ⟨s, hs, hrel⟩ := extension (X := Y) tree R (fun _ _ _ e => G.symm e)
    step (f r) (⟨r, rfl⟩ : Y (f r))
  let g (x : V) := (s x).val
  have hg {x y} (h : G.Adj x y) : G.Adj (g x) (g y) := hrel h
  have right : Function.RightInverse g f := fun x => (s x).property
  have left : Function.LeftInverse g f := by
    apply everywhere tree (fun x => g (f x) = x) r
    · exact congrArg Subtype.val hs
    · intro x y h hx
      have e := hg (adj h)
      rw [hx] at e
      exact inj e h (right _)
  let e : V ≃ V := ⟨f, g, left, right⟩
  have iff_adj {x y} : G.Adj (e x) (e y) ↔ G.Adj x y := by
    refine ⟨fun h => ?_, fun h => adj h⟩
    have h' : G.Adj (g (f x)) (g (f y)) := hg h
    rwa [left x, left y] at h'
  exact ⟨⟨e, iff_adj⟩, fun _ => rfl⟩

end GaussianWave.Tree

end

/-!
# The universal cover with prescribed type counts

The fields encode precisely a tree, vertex types and a numbering of the
incident neighbours by the slots of that type. Homogeneity of rooted
stars and oriented edges follows from the tree property.
-/

noncomputable section
namespace GaussianWave
open SimpleGraph

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}

structure TypedTree (B : Types T) (V : Type*) where
  graph : SimpleGraph V
  tree : graph.IsTree
  ty : V → T
  slots : ∀ {x a}, ty x = a → (Fin (B.deg a) ≃ graph.neighborSet x)
  slot_type : ∀ {x a} (hx : ty x = a) (i : Fin (B.deg a)), ty (slots hx i).val = B.dst a i

namespace TypedTree

variable (D : TypedTree B V) {a b : T} {x y z : V}

theorem types_onto (E : Expanding B) : Function.Surjective D.ty := by
  obtain ⟨v⟩ := D.tree.isConnected.nonempty
  intro a
  have r := E.connected (D.ty v) a
  induction r with
  | refl => exact ⟨v, rfl⟩
  | @tail u w _ h ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨i, hi⟩ := h
    exact ⟨_, (D.slot_type hx i).trans hi⟩

def site (hx : D.ty x = a) : Site (B.deg a) → V
  | none => x
  | some i => (D.slots hx i).val

structure MatchAt (x : V) where
  image : V
  same : D.ty image = D.ty x
  perm : D.graph.neighborSet x ≃ D.graph.neighborSet image
  types : ∀ n, D.ty (perm n).val = D.ty n.val

def matching (hx : D.ty x = a) (hy : D.ty y = a) : D.MatchAt x where
  image := y
  same := hy.trans hx.symm
  perm := (D.slots hx).symm.trans (D.slots hy)
  types n := by
    obtain ⟨i, rfl⟩ := (D.slots hx).surjective n
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, D.slot_type]

/-- A prescribed incident edge may be matched to any edge of the same endpoint types. -/
theorem match_pair (he : D.ty y = D.ty x)
    (u : D.graph.neighborSet x) (v : D.graph.neighborSet y)
    (h : D.ty v.val = D.ty u.val) :
    ∃ A : D.MatchAt x, A.image = y ∧ (A.perm u).val = v.val := by
  classical
  let A := D.matching (x := x) rfl he
  let w : D.graph.neighborSet y := A.perm u
  have e : D.ty w.val = D.ty v.val := (A.types u).trans h.symm
  have same (n : D.graph.neighborSet y) : D.ty (Equiv.swap w v n).val = D.ty n.val := by
    by_cases h₁ : n = w
    · rw [h₁, Equiv.swap_apply_left]; exact e.symm
    by_cases h₂ : n = v
    · rw [h₂, Equiv.swap_apply_right]; exact e
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  refine ⟨⟨y, he, A.perm.trans (Equiv.swap w v), fun n =>
    (same _).trans (A.types n)⟩, rfl, ?_⟩
  exact congrArg Subtype.val (Equiv.swap_apply_left w v)

def agrees (h : D.graph.Adj x y) (A : D.MatchAt x) (B' : D.MatchAt y) :=
  (A.perm ⟨y, h⟩).val = B'.image ∧ (B'.perm ⟨x, h.symm⟩).val = A.image

theorem across (h : D.graph.Adj x y) (A : D.MatchAt x) : ∃ B', D.agrees h A B' := by
  let v := A.perm ⟨y, h⟩
  have hv : D.graph.Adj A.image v.val := v.property
  obtain ⟨B', hb, he⟩ := D.match_pair (x := y) (y := v.val) (A.types ⟨y,h⟩)
    ⟨x, h.symm⟩ ⟨A.image, hv.symm⟩ A.same
  exact ⟨B', hb.symm, he⟩

def Preserves (e : D.graph ≃g D.graph) : Prop := ∀ v, D.ty (e v) = D.ty v

theorem extend (A : D.MatchAt x) :
    ∃ e : D.graph ≃g D.graph, D.Preserves e ∧ e x = A.image ∧
      ∀ u : D.graph.neighborSet x, e u.val = (A.perm u).val := by
  obtain ⟨p, hp, h⟩ := Tree.extension (X := D.MatchAt) D.tree D.agrees
    (fun _ _ _ h => h.symm) D.across x A
  let f (v : V) := (p v).image
  have val (v : V) (u : D.graph.neighborSet v) : ((p v).perm u).val = f u.val :=
    (h (show D.graph.Adj v u.val from u.property)).1
  have adj {v w : V} (hw : D.graph.Adj v w) : D.graph.Adj (f v) (f w) := by
    rw [← val v ⟨w, hw⟩]
    exact ((p v).perm ⟨w, hw⟩).property
  have lift (v w : V) (hw : D.graph.Adj (f v) w) : ∃ u, D.graph.Adj v u ∧ f u = w := by
    obtain ⟨u, hu⟩ := (p v).perm.surjective ⟨w, hw⟩
    exact ⟨u.val, u.property, (val v u).symm.trans (congrArg Subtype.val hu)⟩
  have inj {v w z : V} (hw : D.graph.Adj v w) (hz : D.graph.Adj v z) (he : f w = f z) :
      w = z := by
    have eq : (p v).perm ⟨w, hw⟩ = (p v).perm ⟨z, hz⟩ := Subtype.ext
      ((val v ⟨w,hw⟩).trans (he.trans (val v ⟨z,hz⟩).symm))
    exact congrArg Subtype.val ((p v).perm.injective eq)
  obtain ⟨e, he⟩ := Tree.auto_of_local D.tree f adj lift inj
  refine ⟨e, fun v => ?_, ?_, fun u => ?_⟩
  · rw [he]; exact (p v).same
  · rw [he]; exact congrArg MatchAt.image hp
  · rw [he, ← val x u, hp]

theorem move_star (hx : D.ty x = a) (hy : D.ty y = a) :
    ∃ e : D.graph ≃g D.graph, D.Preserves e ∧ ∀ i, e (D.site hx i) = D.site hy i := by
  obtain ⟨e, ht, hr, hn⟩ := D.extend (D.matching hx hy)
  refine ⟨e, ht, ?_⟩
  rintro (_ | i)
  · exact hr
  · simpa only [matching, Equiv.trans_apply, Equiv.symm_apply_apply] using hn (D.slots hx i)

theorem move_edge {x' y' : V} (h : D.graph.Adj x y) (h' : D.graph.Adj x' y')
    (hx : D.ty x' = D.ty x) (hy : D.ty y' = D.ty y) :
    ∃ e : D.graph ≃g D.graph, D.Preserves e ∧ e x = x' ∧ e y = y' := by
  obtain ⟨A, ha, hb⟩ := D.match_pair hx ⟨y,h⟩ ⟨y',h'⟩ hy
  obtain ⟨e, ht, hr, hn⟩ := D.extend A
  exact ⟨e, ht, hr.trans ha, (hn ⟨y,h⟩).trans hb⟩

end TypedTree
end GaussianWave

end

/-!
# A type-invariant real process on the tree and its star marginals

X is a probability law on real labelings with the product sigma-algebra.
Type invariance means invariance under every type-preserving graph
automorphism. Agreement at an edge is a theorem. Only the restriction
of the covariance kernel to stars is used in the comparison.
-/

noncomputable section
namespace GaussianWave
open SimpleGraph Matrix MeasureTheory ProbabilityTheory Filter Set

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
  {x y : V} {a b : T} {l : ℝ}

def restrictLabels {ι : Type*} (u : ι → V) (z : V → ℝ) := z ∘ u

theorem measurable_restrictLabels {ι : Type*} (u : ι → V) : Measurable (restrictLabels u) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

namespace TypedTree
variable (D : TypedTree B V)

/-- The only identification of the full covariance kernel needed here.
The right side is the explicit local Green formula in GreenMatrix.lean. -/
def StarKernel (C : Boundary B l) (K : V → V → ℝ) : Prop :=
  ∀ {x a} (hx : D.ty x = a) i j, K (D.site hx i) (D.site hx j) = (C.data a).K i j

def root (E : Expanding B) (a : T) := (D.types_onto E a).choose
theorem root_type (E : Expanding B) (a : T) : D.ty (D.root E a) = a :=
  (D.types_onto E a).choose_spec

theorem StarKernel.positive {D : TypedTree B V} {C : Boundary B l} {K : V → V → ℝ}
    (H : D.StarKernel C K) (E : Expanding B) (x : V) : 0 < K x x := by
  let S := (C.system (E.frames l)).star (D.ty x)
  have h := self_pos (S.root_ne ⟨0, lt_of_lt_of_le (by norm_num) (E.min_degree _)⟩)
  rw [S.green.root] at h
  have e : K x x = (C.data (D.ty x)).K none none := H (x := x) rfl none none
  rw [e, LocalGreen.root]
  exact h

def followSlots (v : V) : List ℕ → V
  | [] => v
  | i :: p =>
    let u := followSlots v p
    if h : i < B.deg (D.ty u) then (D.slots (x := u) rfl ⟨i,h⟩).val else u

include D in
theorem countable : Countable V := by
  obtain ⟨r⟩ := D.tree.isConnected.nonempty
  apply Function.Surjective.countable (f := D.followSlots r)
  apply Tree.everywhere D.tree (fun x => ∃ p, D.followSlots r p = x) r ⟨[], rfl⟩
  rintro x y h ⟨p, rfl⟩
  obtain ⟨i, hi⟩ := (D.slots (x := D.followSlots r p) rfl).surjective ⟨y,h⟩
  refine ⟨i.val :: p, ?_⟩
  rw [followSlots, dif_pos i.isLt]
  exact congrArg Subtype.val hi

end TypedTree

structure Process (D : TypedTree B V) where
  μ : Measure (V → ℝ)
  prob : IsProbabilityMeasure μ
  invariant : ∀ e : D.graph ≃g D.graph, D.Preserves e → μ.map (restrictLabels e) = μ

namespace Process
attribute [instance] prob

variable (X : Process D)

/-- A process is determined by its law. The remaining fields are proofs. -/
theorem eq_of_law {X Y : Process D} (e : X.μ = Y.μ) : X = Y := by
  cases X
  cases Y
  congr

/-- The two moment conditions in the definition of an eigenvector process. -/
structure Eigen (K : V → V → ℝ) : Prop where
  centered : ∀ v, (∫ z, z v ∂X.μ) = 0
  kernel : ∀ v w, (∫ z, z v * z w ∂X.μ) = K v w

def Gaussian : Prop :=
  ∀ {ι : Type} [Fintype ι] (u : ι → V), IsGaussian (X.μ.map (restrictLabels u))

def starLaw (hx : D.ty x = a) := X.μ.map (restrictLabels (D.site hx))

instance star_prob (hx : D.ty x = a) : IsProbabilityMeasure (X.starLaw hx) :=
  Measure.isProbabilityMeasure_map (measurable_restrictLabels _).aemeasurable

theorem same_star (hx : D.ty x = a) (hy : D.ty y = a) : X.starLaw hx = X.starLaw hy := by
  obtain ⟨e, ht, he⟩ := D.move_star hx hy
  have h := congrArg (Measure.map (restrictLabels (D.site hx))) (X.invariant e ht)
  rw [Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _)] at h
  have eq : restrictLabels (D.site hx) ∘ restrictLabels e = restrictLabels (D.site hy) := by
    funext z i
    exact congrArg z (he i)
  rw [eq] at h
  exact h.symm

theorem same_edge (hx : D.ty x = a) (hy : D.ty y = b)
    (i : Fin (B.deg a)) (j : Fin (B.deg b)) (hi : B.dst a i = b) (hj : B.dst b j = a) :
    IdentDistrib (rawPair i) (reversePair j) (X.starLaw hx) (X.starLaw hy) := by
  have h₁ : D.graph.Adj x (D.site hx (some i)) := (D.slots hx i).property
  have h₂ : D.graph.Adj y (D.site hy (some j)) := (D.slots hy j).property
  obtain ⟨e, ht, hu, hv⟩ := D.move_edge h₁ h₂.symm
    ((D.slot_type hy j).trans (hj.trans hx.symm)) (hy.trans (((D.slot_type hx i).trans hi).symm))
  have h := congrArg (Measure.map (rawPair i ∘ restrictLabels (D.site hx))) (X.invariant e ht)
  rw [Measure.map_map ((measurable_rawPair _).comp (measurable_restrictLabels _))
    (measurable_restrictLabels _)] at h
  have eq : (rawPair i ∘ restrictLabels (D.site hx)) ∘ restrictLabels e =
      reversePair j ∘ restrictLabels (D.site hy) := by
    funext z
    exact Prod.ext (congrArg z hu) (congrArg z hv)
  rw [eq] at h
  refine ⟨(measurable_rawPair _).aemeasurable, (measurable_reversePair _).aemeasurable, ?_⟩
  unfold starLaw
  rw [Measure.map_map (measurable_rawPair _) (measurable_restrictLabels _),
    Measure.map_map (measurable_reversePair _) (measurable_restrictLabels _)]
  exact h.symm

def stars (E : Expanding B) : RawFamily B where
  μ a := X.starLaw (D.root_type E a)
  prob _ := inferInstance
  agree a i b j hi hj := X.same_edge (D.root_type E a) (D.root_type E b) i j hi hj

theorem star_eq (E : Expanding B) (hx : D.ty x = a) :
    X.starLaw hx = (X.stars E).μ a := X.same_star hx (D.root_type E a)

variable {C : Boundary B l} {K : V → V → ℝ}

theorem square (E : Expanding B) (H : D.StarKernel C K) (M : X.Eigen K) (v : V) :
    MemLp (fun z => z v) 2 X.μ := by
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply v).aestronglyMeasurable]
  simp only [sq]
  by_contra h
  exact (H.positive E v).ne' ((M.kernel v v).symm.trans (integral_undef h))

theorem star_cov (E : Expanding B) (H : D.StarKernel C K) (M : X.Eigen K)
    (hx : D.ty x = a) : CenteredCov (X.starLaw hx) (C.data a).K := by
  have hm := (measurable_restrictLabels (D.site hx)).aemeasurable (μ := X.μ)
  unfold starLaw
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hm).mpr
      (X.square E H M _)
  · rw [integral_map hm (measurable_pi_apply i).aestronglyMeasurable]
    exact M.centered _
  · rw [integral_map hm ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
    exact (M.kernel _ _).trans (H hx i j)

theorem star_eigen (E : Expanding B) (H : D.StarKernel C K) (M : X.Eigen K) :
    (X.stars E).Eigen C := fun _ => X.star_cov E H M _

theorem equation (E : Expanding B) (H : D.StarKernel C K) (M : X.Eigen K)
    (hx : D.ty x = a) : ∀ᵐ z ∂X.μ, (∑ i, z (D.site hx (some i))) = l * z x :=
  ae_of_ae_map (measurable_restrictLabels _).aemeasurable
    ((C.data a).supported (X.star_cov E H M hx))

theorem equation_everywhere (E : Expanding B) (H : D.StarKernel C K) (M : X.Eigen K) :
    ∀ᵐ z ∂X.μ, ∀ x, (∑ i, z (D.site (x := x) rfl (some i))) = l * z x := by
  haveI := D.countable
  exact ae_all_iff.mpr fun _ => X.equation E H M rfl

end Process
end GaussianWave

end

/-!
# Section 5, star comparison for type-invariant eigenvector processes

The conclusion uses the distributions of the labels on every star of
the tree. The competitor and wave are laws on the full product space.
Neither the argument nor the conclusion identifies their joint laws
across different stars.
-/

noncomputable section
namespace GaussianWave
open SimpleGraph Matrix MeasureTheory ProbabilityTheory Filter Set

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
    {x y : V} {a b : T} {l : ℝ} {C : Boundary B l} {K : V → V → ℝ}

namespace Process

variable (X Y : Process D) (E : Expanding B) (F : Frames B l)

/-- Intrinsic star entropy is computed after orthonormal restriction. -/
def FiniteStars : Prop := ∀ x : V, FiniteEntropy
  ((X.starLaw (x := x) rfl).map (F (D.ty x)).Uᵀ.mulVec)

def delta := (X.stars E).delta F

def SameStars : Prop := ∀ x : V, X.starLaw (x := x) rfl = Y.starLaw (x := x) rfl

theorem finite_iff : X.FiniteStars F ↔ (X.stars E).FiniteStars F := by
  constructor
  · intro h a
    have all {x a} (hx : D.ty x = a) :
        FiniteEntropy ((X.starLaw hx).map (F a).Uᵀ.mulVec) := by
      subst a
      exact h x
    exact all (D.root_type E a)
  · intro h x
    rw [X.star_eq E]
    exact h _

theorem same_iff :
    X.SameStars Y ↔ ∀ a, (X.stars E).μ a = (Y.stars E).μ a := by
  constructor
  · intro h a
    have all {x a} (hx : D.ty x = a) : X.starLaw hx = Y.starLaw hx := by
      subst a
      exact h x
    exact all (D.root_type E a)
  · intro h x
    rw [X.star_eq E, Y.star_eq E]
    exact h _

theorem frame_change (H : D.StarKernel C K) (M : X.Eigen K) (F' : Frames B l)
    (h : X.FiniteStars F) : X.FiniteStars F' ∧ X.delta E F' = X.delta E F := by
  rw [X.finite_iff E F']
  exact (X.stars E).frame_change C F F' (X.star_eigen E H M) ((X.finite_iff E F).mp h)

include E in
theorem finite_edge (H : D.StarKernel C K) (M : X.Eigen K) (h : X.FiniteStars F)
    (hx : D.ty x = a) (i : Fin (B.deg a)) :
    FiniteEntropy ((X.starLaw hx).map (toPair ∘ rawPair i)) := by
  rw [X.star_eq E]
  exact (X.stars E).finite_edge C F (X.star_eigen E H M) ((X.finite_iff E F).mp h) a i

theorem gaussian_stars (N : Y.Gaussian) : ∀ a, IsGaussian ((Y.stars E).μ a) :=
  fun a => N (D.site (D.root_type E a))

theorem wave_stars (H : D.StarKernel C K) (N : Y.Eigen K) (G : Y.Gaussian) :
    Y.stars E = RawFamily.wave C F :=
  RawFamily.ext fun a => ((Y.stars E).gaussian_iff C F (Y.star_eigen E H N) a).mp
    (Y.gaussian_stars E G a)

include E in
theorem wave_finite (H : D.StarKernel C K) (N : Y.Eigen K) (G : Y.Gaussian) :
    Y.FiniteStars F := by
  rw [Y.finite_iff E F, Y.wave_stars E F H N G]
  exact RawFamily.wave_finite C F

/-- The star comparison proposition for two processes on the same typed tree.
Y is an arbitrary Gaussian eigenvector process with the given kernel.
No finite-entropy, edge-consistency or heating hypothesis about Y is required. -/
theorem star_comparison (H : D.StarKernel C K) (M : X.Eigen K)
    (N : Y.Eigen K) (G : Y.Gaussian) (h : X.FiniteStars F) :
    X.delta E F ≤ Y.delta E F ∧ (X.delta E F = Y.delta E F ↔ X.SameStars Y) := by
  rw [X.same_iff Y E]
  exact (X.stars E).comparison C F (Y.stars E) E (X.star_eigen E H M)
    (Y.star_eigen E H N) (Y.gaussian_stars E G) ((X.finite_iff E F).mp h)

/-- Version with the frames constructed explicitly, spelling out the
quantifier over all vertices in the equality characterization. -/
theorem maximum (H : D.StarKernel C K) (M : X.Eigen K) (N : Y.Eigen K)
    (G : Y.Gaussian) (h : X.FiniteStars (E.frames l)) :
    X.delta E (E.frames l) ≤ Y.delta E (E.frames l) ∧
    (X.delta E (E.frames l) = Y.delta E (E.frames l) ↔
      ∀ x : V, X.starLaw (x := x) rfl = Y.starLaw (x := x) rfl) :=
  X.star_comparison Y E (E.frames l) H M N G h

/-- The same upper bound and Gaussianity criterion without supplying
a second process, using the constructed family of wave stars. -/
theorem gaussian_iff (H : D.StarKernel C K) (M : X.Eigen K) (h : X.FiniteStars F) :
    X.delta E F ≤ (RawFamily.wave C F).delta F ∧
    (X.delta E F = (RawFamily.wave C F).delta F ↔
      ∀ x : V, IsGaussian (X.starLaw (x := x) rfl)) := by
  have m := X.star_eigen E H M
  have f := (X.finite_iff E F).mp h
  refine ⟨((X.stars E).maximum C F E m f).1, ?_⟩
  rw [delta, (X.stars E).equality_iff_gaussian C F E m f]
  constructor
  · intro g x
    rw [X.star_eq E]
    exact g _
  · intro g a
    have all {x a} (hx : D.ty x = a) : IsGaussian (X.starLaw hx) := by
      subst a
      exact g x
    exact all (D.root_type E a)

end Process
end GaussianWave

end

/-!
# The wave kernel from the scalar path expansion

Define G(x,y) as the diagonal Green value at x times the product of
negative forward cavities on the unique path. The real kernel is its
imaginary part. The star kernel interface is proven from this formula.
-/

noncomputable section
namespace GaussianWave
open SimpleGraph SimpleGraph.Walk

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {x y z : V} {a b : T} {l : ℝ}

namespace TypedTree
variable (D : TypedTree B V)

def path (x y : V) := (D.tree.existsUnique_path x y).exists.choose
theorem simple (x y : V) : (D.path x y).IsPath := (D.tree.existsUnique_path x y).exists.choose_spec

theorem path_eq {p : D.graph.Walk x y} (hp : p.IsPath) : D.path x y = p :=
  (D.tree.existsUnique_path x y).unique (D.simple x y) hp

theorem path_self (x : V) : D.path x x = nil := D.path_eq IsPath.nil

theorem path_adj (h : D.graph.Adj x y) : D.path x y = cons h nil :=
  D.path_eq (IsPath.nil.cons (by simpa using h.ne))

theorem path_step (h : D.graph.Adj x y) {z : V} :
    D.path x z = cons h (D.path y z) ∨ D.path y z = cons h.symm (D.path x z) := by
  by_cases hy : y ∈ (D.path x z).support
  · obtain ⟨q, r, hq, hr, e⟩ := (D.simple x z).mem_support_iff_exists_append.mp hy
    left
    rw [e, ← D.path_eq hq, ← D.path_eq hr, D.path_adj h, cons_append, nil_append]
  · exact Or.inr (D.path_eq ((D.simple x z).cons hy))

theorem available (h : D.graph.Adj x y) {a : T} (hx : D.ty x = a) :
    ∃ i, B.dst a i = D.ty y := by
  obtain ⟨i, hi⟩ := (D.slots hx).surjective ⟨y,h⟩
  exact ⟨i, (D.slot_type hx i).symm.trans (congrArg (fun n => D.ty n.val) hi)⟩

variable (C : Boundary B l)

def cavity (x y : V) := C.h (D.ty x) (D.ty y)
def diagonal (x : V) := C.g (D.ty x)

theorem cavity_pos (h : D.graph.Adj x y) : 0 < (D.cavity C x y).im := by
  obtain ⟨i, hi⟩ := D.available h rfl
  unfold cavity
  rw [← hi]
  exact C.positive _ _

theorem balance_green (h : D.graph.Adj x y) :
    D.diagonal C x * D.cavity C x y = D.diagonal C y * D.cavity C y x := by
  obtain ⟨i, hi⟩ := D.available h rfl
  obtain ⟨j, hj⟩ := D.available h.symm rfl
  exact C.across hi hj

theorem neighbor_diagonal (h : D.graph.Adj x y) :
    D.diagonal C y = D.cavity C x y + D.diagonal C x * D.cavity C x y * D.cavity C x y := by
  obtain ⟨i, hi⟩ := D.available h rfl
  obtain ⟨j, hj⟩ := D.available h.symm rfl
  exact C.other_diagonal hi hj

def transfer : {x y : V} → D.graph.Walk x y → ℂ
  | _, _, .nil => 1
  | x, _, .cons (v := v) _ p => -D.cavity C x v * transfer p

theorem transfer_append (p : D.graph.Walk x y) (q : D.graph.Walk y z) :
    D.transfer C (p.append q) = D.transfer C p * D.transfer C q := by
  induction p with
  | nil => rw [nil_append, transfer, one_mul]
  | cons h p ih => rw [cons_append, transfer, transfer, ih, mul_assoc]

theorem reverse_transfer (p : D.graph.Walk x y) :
    D.diagonal C x * D.transfer C p = D.diagonal C y * D.transfer C p.reverse := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    rw [reverse_cons, D.transfer_append, transfer, transfer, transfer]
    linear_combination -D.transfer C p * D.balance_green C h - D.cavity C v u * ih

def green (x y : V) := D.diagonal C x * D.transfer C (D.path x y)
def kernel (x y : V) := (D.green C x y).im

theorem green_symm (x y : V) : D.green C x y = D.green C y x := by
  rw [green, green, D.path_eq (D.simple x y).reverse]
  exact D.reverse_transfer C _

theorem kernel_symm (x y : V) : D.kernel C x y = D.kernel C y x :=
  congrArg Complex.im (D.green_symm C x y)

theorem green_self (x : V) : D.green C x x = D.diagonal C x := by
  rw [green, path_self, transfer, mul_one]

theorem green_adj (h : D.graph.Adj x y) :
    D.green C x y = -D.diagonal C x * D.cavity C x y := by
  rw [green, D.path_adj h, transfer, transfer]; ring

theorem green_branch (h : D.graph.Adj x y) (he : D.path x z = cons h (D.path y z)) :
    D.green C x z = -D.cavity C y x * D.green C y z := by
  rw [green, green, he, transfer]
  linear_combination -D.transfer C (D.path y z) * D.balance_green C h

theorem kernel_star : D.StarKernel C (D.kernel C) := by
  intro x a hx i j
  have ha (i) : D.graph.Adj x (D.site hx (some i)) := (D.slots hx i).property
  have hg : D.diagonal C x = (C.data a).g := by simp [diagonal, hx, Boundary.data]
  have hc (i) : D.cavity C x (D.site hx (some i)) = (C.data a).h i := by
    simp [cavity, hx, site, D.slot_type, Boundary.data]
  have edge (i) : D.kernel C x (D.site hx (some i)) = (C.data a).K none (some i) := by
    rw [kernel, D.green_adj C (ha i), hg, hc, LocalGreen.edge]
  cases i with
  | none =>
    cases j with
    | none => exact congrArg Complex.im ((D.green_self C x).trans hg) |>.trans (C.data a).root.symm
    | some j => exact edge j
  | some i =>
    cases j with
    | none => rw [D.kernel_symm, (C.data a).symmetry]; exact edge i
    | some j =>
      rw [LocalGreen.leaves]
      by_cases hij : i = j
      · subst j
        rw [kernel, D.green_self, D.neighbor_diagonal C (ha i), if_pos rfl, hc, hg]
      · have hn : D.site hx (some i) ≠ D.site hx (some j) :=
          fun h => hij ((D.slots hx).injective (Subtype.ext h))
        have e : D.path (D.site hx (some i)) (D.site hx (some j)) =
            cons (ha i).symm (D.path x (D.site hx (some j))) := by
          apply D.path_eq
          apply (D.simple _ _).cons
          rw [D.path_adj (ha j)]
          simp [hn, (ha i).ne.symm]
        rw [kernel, D.green_branch C (ha i).symm e, D.green_adj C (ha j), hg, hc, hc, if_neg hij]
        congr 1
        ring

theorem transfer_map {e : D.graph ≃g D.graph} (he : D.Preserves e)
    (p : D.graph.Walk x y) : D.transfer C (p.map e.toHom) = D.transfer C p := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    rw [map_cons, transfer, transfer, ih]
    change -C.h (D.ty (e u)) (D.ty (e v)) * _ = _
    rw [he, he]; rfl

theorem kernel_invariant {e : D.graph ≃g D.graph} (he : D.Preserves e) (x y : V) :
    D.kernel C (e x) (e y) = D.kernel C x y := by
  have h : D.path (e x) (e y) = (D.path x y).map e.toHom :=
    D.path_eq (map_isPath_of_injective (f := e.toHom) e.injective (D.simple _ _))
  rw [kernel, kernel, green, green, h, D.transfer_map C he, diagonal, he]
  rfl

end TypedTree

/-- With the path-product formula for the covariance, no additional
kernel identification or overlap hypotheses are needed. -/
theorem Process.star_comparison_path {D : TypedTree B V} (X Y : Process D)
    (E : Expanding B) (C : Boundary B l)
    (M : X.Eigen (D.kernel C)) (N : Y.Eigen (D.kernel C)) (G : Y.Gaussian)
    (h : X.FiniteStars (E.frames l)) :
    X.delta E (E.frames l) ≤ Y.delta E (E.frames l) ∧
      (X.delta E (E.frames l) = Y.delta E (E.frames l) ↔ X.SameStars Y) :=
  X.maximum Y E (D.kernel_star C) M N G h

end GaussianWave

end
