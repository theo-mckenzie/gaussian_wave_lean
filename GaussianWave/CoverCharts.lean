import GaussianWave.SpectralAverages

/-!
# Closing the gap after deleting one numbered edge
-/

noncomputable section
namespace GaussianWave
open Fintype Config Counting Config.Numbering
open scoped Classical

namespace Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}

def Valid (B : Types I) (a : I) (i : B.Address) := i.2.val < B.degTo a i.1

def Forward (B : Types I) (a : I) (b : I) (j : B.Address) :=
  j.2.val + (if b = j.1 then 1 else 0) < B.degTo a j.1

variable {a : I} {i j k p : B.Address}

theorem skip_eq (h : B.skip i j = some k) :
    k.1 = j.1 ∧ k.2.val = j.2.val + (if i.1 = j.1 ∧ i.2.val ≤ j.2.val then 1 else 0) := by
  unfold skip at h
  split at h
  · rename_i u
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨rfl,by rw [if_pos ⟨u.1,u.2⟩]⟩
    contradiction
  · rename_i u
    obtain rfl := Option.some.inj h
    exact ⟨rfl,by rw [if_neg (fun e => u ⟨e.1,e.2⟩),Nat.add_zero]⟩

theorem skip_injective (u : B.skip i j = some p) (v : B.skip i k = some p) : j = k := by
  obtain ⟨a,b⟩ := skip_eq u
  obtain ⟨c,d⟩ := skip_eq v
  have t := a.symm.trans c
  apply Prod.ext t
  apply Fin.ext
  rw [← t] at d
  by_cases r : i.1 = j.1
  · simp only [r,true_and] at b d
    split_ifs at b d <;> omega
  simp [r] at b d
  omega

theorem skip_valid (hi : B.Valid a i) (h : B.skip i j = some p) :
    B.Valid a p ↔ B.Forward a i.1 j := by
  obtain ⟨u,v⟩ := skip_eq h
  unfold Valid at hi ⊢
  unfold Forward
  rw [u,v]
  by_cases t : i.1 = j.1
  · rw [t] at hi
    simp only [t,true_and,if_true]
    split <;> omega
  simp [t]

theorem skip_exists (hi : B.Valid a i) (h : B.Forward a i.1 j) :
    ∃ p, B.skip i j = some p ∧ B.Valid a p := by
  suffices u : ∃ p, B.skip i j = some p by
    obtain ⟨p,w⟩ := u
    exact ⟨p,w,(skip_valid hi w).mpr h⟩
  unfold skip
  split
  · rename_i u
    have w := (show j.2.val + 1 < B.degTo a j.1 by simpa [Forward,u.1] using h).trans_le
      (B.le_bound _ _)
    rw [dif_pos w]
    exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

theorem skip_onto (h : p ≠ i) : ∃ j, B.skip i j = some p := by
  by_cases e : i.1 = p.1 ∧ i.2.val ≤ p.2.val
  · have t : i.2.val ≠ p.2.val := fun q => h (Prod.ext e.1 (Fin.ext q)).symm
    have r : p.2.val - 1 < B.bound := by omega
    let j : B.Address := (p.1,⟨p.2.val-1,r⟩)
    refine ⟨j,?_⟩
    have a : i.2 ≤ j.2 := show i.2.val ≤ p.2.val - 1 by omega
    have v : j.2.val+1 = p.2.val := show p.2.val-1+1 = _ by omega
    rw [skip,if_pos ⟨e.1,a⟩,dif_pos (v ▸ p.2.isLt)]
    exact congrArg some (Prod.ext rfl (Fin.ext v))
  exact ⟨p,by rw [skip,if_neg (fun s => e ⟨s.1,s.2⟩)]⟩

end Types
end GaussianWave

end

/-!
# Transporting numbered slots while preserving the order after deletion
-/

noncomputable section
namespace GaussianWave
open Fintype Config Counting Config.Numbering
open scoped Classical

namespace Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
variable {a : I} {i t j p q : B.Address}

def Relocate (i t p q : B.Address) :=
  (p = i ∧ q = t) ∨ ∃ j, B.skip i j = some p ∧ B.skip t j = some q

theorem Relocate.symm (h : Relocate i t p q) : Relocate t i q p := by
  rcases h with h|⟨j,e,f⟩
  · exact Or.inl h.symm
  exact Or.inr ⟨j,f,e⟩

theorem Relocate.same (h : Relocate i t p q) (e : i.1 = t.1) : p.1 = q.1 := by
  rcases h with ⟨rfl,rfl⟩|⟨j,u,v⟩
  · exact e
  exact (skip_eq u).1.trans (skip_eq v).1.symm

theorem Relocate.unique {r : B.Address} (h : Relocate i t p q) (g : Relocate i t p r) :
    q = r := by
  rcases h with ⟨rfl,rfl⟩|⟨j,u,v⟩ <;> rcases g with ⟨e,rfl⟩|⟨k,w,z⟩
  · rfl
  · exact False.elim (B.skip_distinct _ _ _ w rfl)
  · exact False.elim (B.skip_distinct _ _ _ u e)
  · obtain rfl := skip_injective u w
    exact Option.some.inj (v.symm.trans z)

theorem relocate_exists (hi : B.Valid a i) (ht : B.Valid a t) (e : i.1 = t.1)
    (hp : B.Valid a p) : ∃ q, B.Valid a q ∧ Relocate i t p q := by
  by_cases u : p = i
  · exact ⟨t,ht,Or.inl ⟨u,rfl⟩⟩
  obtain ⟨j,w⟩ := skip_onto u
  have v := (skip_valid hi w).mp hp
  rw [e] at v
  obtain ⟨q,z,y⟩ := skip_exists ht v
  exact ⟨q,y,Or.inr ⟨j,w,z⟩⟩

theorem Relocate.step (h : Relocate i t p q) (u : B.skip i j = some p) :
    B.skip t j = some q := by
  rcases h with ⟨e,_⟩|⟨k,w,z⟩
  · exact False.elim (B.skip_distinct _ _ _ u e)
  rw [skip_injective u w,z]

abbrev Place (B : Types I) (a : I) := {i : B.Address // B.Valid a i}

theorem relocate (i t : B.Place a) (e : i.val.1 = t.val.1) :
    ∃ f : Equiv.Perm (B.Place a), ∀ p, Relocate i.val t.val p.val (f p).val := by
  have ex (p : B.Place a) : ∃ q : B.Place a, Relocate i.val t.val p.val q.val := by
    obtain ⟨q,h,v⟩ := relocate_exists i.property t.property e p.property
    exact ⟨⟨q,h⟩,v⟩
  choose f h using ex
  have inj : Function.Injective f := by
    intro p q u
    have w := (h p).symm
    rw [u] at w
    exact Subtype.ext (w.unique (h q).symm)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),h⟩

end Types
end GaussianWave

end

/-!
# Local ordered charts of the cover
-/

noncomputable section
namespace GaussianWave
open Fintype Config Counting Config.Numbering
open scoped Classical

namespace Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Parts
variable {V : Type} {P : B.Parts} {D : TypedTree B V} {x y z : V}

def places (B : Types I) (a : I) : (Σ b, Fin (B.degTo a b)) ≃ B.Place a where
  toFun p := ⟨(p.1,⟨p.2.val,p.2.isLt.trans_le (B.le_bound _ _)⟩),p.2.isLt⟩
  invFun i := ⟨i.val.1,⟨i.val.2.val,i.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def home (D : TypedTree B V) (x : V) : D.graph.neighborSet x ≃ B.Place (D.ty x) :=
  (D.slots (x := x) rfl).symm.trans (((Equiv.sigmaFiberEquiv (B.dst (D.ty x))).symm.trans
    (Equiv.sigmaCongrRight (fun b => Fintype.equivFinOfCardEq
      (count_slot B (D.ty x) b)))).trans (places B (D.ty x)))

def addr (a : D.graph.Adj x y) := (home D x ⟨y,a⟩).val

theorem addr_type (a : D.graph.Adj x y) : (addr a).1 = D.ty y := by
  have h (i : D.graph.neighborSet x) : (home D x i).val.1 = D.ty i.val := by
    obtain ⟨j,rfl⟩ := (D.slots (x := x) rfl).surjective i
    simp only [home,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (D.slot_type rfl j).symm
  exact h _

theorem addr_valid (a : D.graph.Adj x y) : B.Valid (D.ty x) (addr a) :=
  (home D x ⟨y,a⟩).property

theorem addr_inj (a : D.graph.Adj x y) (b : D.graph.Adj x z)
    (e : addr a = addr b) : y = z :=
  congrArg Subtype.val ((home D x).injective (Subtype.ext e))

def Chart.Aligned (X : P.Chart D x) (o : Option (D.graph.neighborSet x)) :=
  match o with
  | none => ∀ {y} (a : D.graph.Adj x y), P.address (X.port a) = addr a
  | some i => ∀ {y} (a : D.graph.Adj x y),
    Relocate (addr i.property) (P.address (X.port i.property)) (addr a) (P.address (X.port a))

theorem chart_root (P : B.Parts) (D : TypedTree B V) (v : P.Site) (e : D.ty x = v.1) :
    (P.chart D v e).Aligned none := by
  intro y a
  obtain ⟨i,w⟩ := v
  dsimp only at e
  subst i
  rfl

theorem chart_side (P : B.Parts) (a : D.graph.Adj x y)
    (p : P.Port) (e : D.ty x = p.1.1) (t : p.2.1 = D.ty y) :
    ∃ X : P.Chart D x, X.port a = p ∧ X.Aligned (some ⟨y,a⟩) := by
  obtain ⟨⟨i,w⟩,p⟩ := p
  dsimp only at e t
  subst i
  let v : P.Site := ⟨D.ty x,w⟩
  let s := home D x ⟨y,a⟩
  let j := places B (D.ty x) p
  have u : s.val.1 = j.val.1 := (addr_type a).trans t.symm
  obtain ⟨f,h⟩ := relocate s j u
  let ports := ((home D x).trans f).trans (places B (D.ty x)).symm
  have good (r : D.graph.neighborSet x) : (ports r).1 = D.ty r.val :=
    ((h _).same u).symm.trans (addr_type r.property)
  let X : P.Chart D x := ⟨v,rfl,ports,good⟩
  have m : f s = j := Subtype.ext ((h s).unique (Or.inl ⟨rfl,rfl⟩))
  have eq : X.port a = P.send v p := by
    apply congrArg (P.send v)
    exact (congrArg (places B (D.ty x)).symm m).trans ((places B (D.ty x)).symm_apply_apply p)
  refine ⟨X,eq,?_⟩
  intro z b
  change Relocate (addr a) (P.address (X.port a)) (addr b) (P.address (X.port b))
  rw [eq]
  exact h (home D x ⟨z,b⟩)

end Parts
end Types
end GaussianWave

end

/-!
# Propagation of the ordering along the unique paths from a root
-/

noncomputable section
namespace GaussianWave
open Fintype Config Counting Config.Numbering
open scoped Classical

namespace Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Parts
variable {V : Type} {P : B.Parts} {D : TypedTree B V} {x y z : V}
variable {Q : Pairing P.Port} {r : V}

def Cover.ForwardOrder (L : P.Cover D Q) (r : V) :=
  ∀ {x y} (a : D.graph.Adj x y), D.depth y r = D.depth x r + 1 →
    (L.chart y).Aligned (some ⟨x,a.symm⟩)

theorem across_ordered (q : Q.Respects P.color (Equiv.prodComm I I))
    (a : D.graph.Adj x y) (X : P.Chart D x) :
    ∃ Y, Link Q a X Y ∧ Y.Aligned (some ⟨x,a.symm⟩) := by
  let j := Q.mate (X.port a)
  have t := q (X.port a)
  have f : j.1.1 = (X.ports ⟨y,a⟩).1 := congrArg Prod.fst t
  have g : j.2.1 = X.atSite.1 := congrArg Prod.snd t
  obtain ⟨Y,e,h⟩ := chart_side P a.symm j ((X.port_type ⟨y,a⟩).symm.trans f.symm)
    (g.trans X.typed.symm)
  exact ⟨Y,e.symm,h⟩

theorem ordered_extension (q : Q.Respects P.color (Equiv.prodComm I I))
    (A : P.Chart D r) : ∃ L : P.Cover D Q, L.chart r = A ∧ L.ForwardOrder r := by
  let step : ∀ {x y}, D.graph.Adj x y → P.Chart D x → P.Chart D y :=
    fun a X => (across_ordered q a X).choose
  let C (x : V) := Tree.follow (X := P.Chart D) step (D.path x r) A
  have f {x y} (a : D.graph.Adj x y) (t : D.depth y r = D.depth x r + 1) :
      C y = step a (C x) := by
    unfold C
    rw [D.depth_next a.symm t]
    rfl
  have g {x y} (a : D.graph.Adj x y) (t : D.depth y r = D.depth x r + 1) :
      Link Q a (C x) (C y) ∧ (C y).Aligned (some ⟨x,a.symm⟩) := by
    rw [f a t]
    exact (across_ordered q a (C x)).choose_spec
  have h {x y} (a : D.graph.Adj x y) : Link Q a (C x) (C y) := by
    rcases D.path_step a (z := r) with u | u
    · have v := (g a.symm (by unfold TypedTree.depth; rw [u]; rfl)).1
      exact (congrArg Q.mate v.symm).trans (Q.back _)
    exact (g a (by unfold TypedTree.depth; rw [u]; rfl)).1
  refine ⟨⟨C,h⟩,?_,fun a t => (g a t).2⟩
  change C r = _
  unfold C
  rw [D.path_self]
  rfl

theorem depth_opposite (a : D.graph.Adj x y) (b : D.graph.Adj x z) (w : y ≠ z)
    (t : D.depth x r = D.depth z r + 1) : D.depth y r = D.depth x r + 1 := by
  rcases D.path_step a (z := r) with u|u
  · have e := (D.depth_next b t).symm.trans u
    exact False.elim (w (by
      have q := congrArg (fun p => p.getVert 1) e
      simpa using q.symm))
  unfold TypedTree.depth
  rw [u]
  rfl

end Parts
end Types
end GaussianWave

end

/-!
# Forward tree neighbors and the numbered half-edges representing them
-/

noncomputable section
namespace GaussianWave
open Fintype Config Counting Config.Numbering
open scoped Classical

namespace Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Parts
variable {V : Type} {P : B.Parts} {D : TypedTree B V} {x y z : V}

abbrev Around (D : TypedTree B V) (x : V) := Option (D.graph.neighborSet x)

variable {o : Around D x} {j : B.Address}

def Selects (o : Around D x) (j : B.Address) (a : D.graph.Adj x y) :=
  match o with
  | none => j = addr a
  | some i => B.skip (addr i.property) j = some (addr a)

theorem Selects.unique (a : D.graph.Adj x y) (b : D.graph.Adj x z)
    (h : Selects o j a) (g : Selects o j b) : y = z := by
  apply addr_inj a b
  cases o with
  | none => exact Eq.trans (Eq.symm h) g
  | some i => exact Option.some.inj (Eq.trans (Eq.symm h) g)

theorem Selects.fresh (a : D.graph.Adj x y) (h : Selects o j a) : o ≠ some ⟨y,a⟩ := by
  rintro rfl
  exact B.skip_distinct _ _ _ h rfl

theorem selects_exists (a : D.graph.Adj x y) (h : o ≠ some ⟨y,a⟩) :
    ∃ j, Selects o j a := by
  cases o with
  | none => exact ⟨addr a,rfl⟩
  | some i =>
    have w : addr a ≠ addr i.property := fun e =>
      h (congrArg some (Subtype.ext (addr_inj _ _ e).symm))
    exact skip_onto w

def child (o : Around D x) (j : B.Address) : Around D x :=
  if h : ∃ i : D.graph.neighborSet x, Selects o j i.property then some h.choose else none

theorem child_iff (i : D.graph.neighborSet x) :
    child o j = some i ↔ Selects o j i.property := by
  unfold child
  split
  · rename_i h
    constructor
    · intro e
      exact (Option.some.inj e) ▸ h.choose_spec
    intro t
    exact congrArg some (Subtype.ext (Selects.unique _ _ h.choose_spec t))
  · rename_i h
    exact ⟨fun e => by contradiction,fun t => (h ⟨i,t⟩).elim⟩

namespace Chart
variable (X : P.Chart D x)

def readAt (o : Around D x) (j : B.Address) :=
  match o with
  | none => P.portAt X.atSite j
  | some i => (B.skip (P.address (X.port i.property)) j).bind (P.portAt X.atSite)

theorem read_iff (e : X.Aligned o) (a : D.graph.Adj x y) :
    X.readAt o j = some (X.port a) ↔ Selects o j a := by
  cases o with
  | none =>
    change P.portAt X.atSite j = _ ↔ j = addr a
    rw [← e a]
    exact ⟨fun t => (P.read_port t).2.symm,fun w => w ▸ P.port_read _⟩
  | some i =>
    have r : Relocate (addr i.property) (P.address (X.port i.property))
        (addr a) (P.address (X.port a)) := e a
    change (B.skip _ j).bind (P.portAt X.atSite) = _ ↔ B.skip _ j = _
    constructor
    · intro t
      cases u : B.skip (P.address (X.port i.property)) j with
      | none => simp [u] at t
      | some k =>
        rw [u,Option.bind_some] at t
        exact r.symm.step (u.trans (congrArg some (P.read_port t).2.symm))
    intro t
    rw [r.step t,Option.bind_some]
    exact P.port_read _

theorem realized (p : P.Port) (h : p.1 = X.atSite) :
    ∃ i : D.graph.neighborSet x, X.port i.property = p := by
  obtain ⟨v,p⟩ := p
  dsimp only at h
  subst v
  obtain ⟨i,rfl⟩ := X.ports.surjective p
  exact ⟨i,rfl⟩

theorem read_child (e : X.Aligned o) (j : B.Address) :
    X.readAt o j = (child o j).map (fun i => X.port i.property) := by
  cases u : child o j with
  | some i => exact (X.read_iff e _).mpr ((child_iff _).mp u)
  | none =>
    cases t : X.readAt o j with
    | none => rfl
    | some p =>
      have h : p.1 = X.atSite := by
        unfold readAt at t
        split at t
        · exact (P.read_port t).1
        · obtain ⟨k,_,m⟩ := Option.bind_eq_some_iff.mp t
          exact (P.read_port m).1
      obtain ⟨i,rfl⟩ := X.realized p h
      rw [(child_iff i).mpr ((X.read_iff e _).mp t)] at u
      contradiction

end Chart

end Parts
end Types
end GaussianWave

end

/-!
# Coordinates read by each side of a star or oriented edge
-/

noncomputable section
namespace GaussianWave
open Fintype Config Counting Config.Numbering
open scoped Classical

namespace Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Parts
variable {V : Type} {P : B.Parts} {D : TypedTree B V} {x y z : V}
variable {F : Type} {o : Around D x} {k : ℕ}

def Reach (o : Around D x) (k : ℕ) (y : V) :=
  D.depth x y ≤ k ∧ ∀ i, o = some i → D.depth i.val y = D.depth x y + 1

theorem reach_self (o : Around D x) (k : ℕ) : Reach o k x :=
  ⟨by simp,fun i _ => by rw [D.depth_self,D.depth_adj i.property.symm]⟩

theorem Reach.up (a : D.graph.Adj x y) (h : o ≠ some ⟨y,a⟩)
    (u : Reach (some (⟨x,a.symm⟩ : D.graph.neighborSet y)) k z) :
    Reach o (k+1) z := by
  have t := u.2 _ rfl
  refine ⟨t ▸ Nat.succ_le_succ u.1,?_⟩
  intro i e
  exact depth_opposite i.property a (fun m => h (e.trans (congrArg some (Subtype.ext m)))) t

theorem Reach.down (h : Reach o (k+1) z) (n : x ≠ z) :
    ∃ i : D.graph.neighborSet x, o ≠ some i ∧
      Reach (some (⟨x,i.property.symm⟩ : D.graph.neighborSet i.val)) k z := by
  obtain ⟨j,v⟩ := D.depth_first n
  let i : D.graph.neighborSet x := ⟨_,D.nbr_adj x j⟩
  have t : D.depth x z = D.depth i.val z + 1 := v
  refine ⟨i,fun e => ?_,⟨?_,?_⟩⟩
  · have := h.2 i e
    omega
  · have := h.1
    omega
  · intro l e
    obtain rfl := Option.some.inj e
    exact t

open ArrayAt

def rooted (f : V → F) : (k : ℕ) → {x : V} → Around D x → ArrayAt B.Address F k
  | 0, x, _ => f x
  | k+1, x, o => build (f x) (fun j => (child o j).map (fun i => rooted f k
      (some (⟨x,i.property.symm⟩ : D.graph.neighborSet i.val))))

theorem rooted_iff (f g : V → F) :
    rooted f k o = rooted g k o ↔ ∀ z, Reach o k z → f z = g z := by
  induction k generalizing x with
  | zero =>
    constructor
    · intro h z t
      obtain rfl := D.depth_zero.mp (Nat.eq_zero_of_le_zero t.1)
      exact h
    · exact fun h => h _ (reach_self _ _)
  | succ k ih =>
    constructor
    · intro h z u
      by_cases n : x = z
      · subst z
        exact congrArg (top k) h
      obtain ⟨i,a,b⟩ := u.down n
      obtain ⟨j,v⟩ := selects_exists i.property a
      have w := congrArg (fun t => below k t j) h
      simp only [rooted,below,build,(child_iff i).mpr v,Option.map_some,Option.some.injEq] at w
      exact (ih.mp w) z b
    · intro h
      apply Prod.ext
      · exact h _ (reach_self _ _)
      funext j
      simp only [rooted,build]
      cases w : child o j with
      | none => rfl
      | some i =>
        apply congrArg some
        apply ih.mpr
        intro z t
        exact h z (t.up i.property (Selects.fresh _ ((child_iff i).mp w)))

def fork (f : V → F) (k : ℕ) (a : D.graph.Adj x y) :=
  (rooted f k (some (⟨y,a⟩ : D.graph.neighborSet x)),
   rooted f k (some (⟨x,a.symm⟩ : D.graph.neighborSet y)))

theorem fork_iff (a : D.graph.Adj x y) (f g : V → F) :
    fork f k a = fork g k a ↔ Set.EqOn f g (D.lens x y k) := by
  rw [fork,fork,Prod.mk.injEq,rooted_iff,rooted_iff]
  constructor
  · rintro ⟨h,u⟩ z e
    change D.depth x z ≤ k ∨ D.depth y z ≤ k at e
    rcases D.path_step a (z := z) with v|v
    · have t : D.depth x z = D.depth y z + 1 := by unfold TypedTree.depth; rw [v]; rfl
      apply u z
      exact ⟨by omega,fun i w => (Option.some.inj w) ▸ t⟩
    · have t : D.depth y z = D.depth x z + 1 := by unfold TypedTree.depth; rw [v]; rfl
      apply h z
      exact ⟨by omega,fun i w => (Option.some.inj w) ▸ t⟩
  exact fun e => ⟨fun _ h => e (Or.inl h.1),fun _ h => e (Or.inr h.1)⟩

end Parts
end Types
end GaussianWave

end

/-!
# Equality of graph walk arrays with ordered pullbacks on the tree
-/

noncomputable section
namespace GaussianWave
open Fintype Config Counting Config.Numbering
open scoped Classical

namespace Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Parts
variable {V : Type} {P : B.Parts} {D : TypedTree B V} {x y z : V}
open ArrayAt
variable {Q : Pairing P.Port} {F : Type} {o : Around D x} {r : V}

def Chart.view (X : P.Chart D x) (Q : Pairing P.Port) (f : P.Site → F)
    (o : Around D x) (k : ℕ) :=
  match o with
  | none => P.numbering.walk Q f k X.atSite
  | some i => P.numbering.side Q f k (X.port i.property)

theorem Chart.view_succ (X : P.Chart D x) (Q : Pairing P.Port) (f : P.Site → F)
    (o : Around D x) (k : ℕ) :
    X.view Q f o (k+1) = build (f X.atSite)
      (fun j => (X.readAt o j).map (fun p => P.numbering.side Q f k (Q.mate p))) := by
  cases o with
  | none => rfl
  | some i =>
    apply Prod.ext
    · rfl
    funext j
    change (B.skip (P.address (X.port i.property)) j).bind
      (fun t => (P.portAt X.atSite t).map (fun p => P.numbering.side Q f k (Q.mate p))) =
      ((B.skip (P.address (X.port i.property)) j).bind (P.portAt X.atSite)).map _
    cases B.skip (P.address (X.port i.property)) j <;> rfl

def Facing (o : Around D x) (r : V) :=
  x = r ∨ ∃ i, o = some i ∧ D.depth x r = D.depth i.val r + 1

theorem Facing.farther (h : Facing o r) (a : D.graph.Adj x y) (w : o ≠ some ⟨y,a⟩) :
    D.depth y r = D.depth x r + 1 := by
  rcases h with rfl|⟨i,rfl,t⟩
  · rw [D.depth_self,D.depth_adj a.symm]
  exact depth_opposite a i.property (fun m => w (congrArg some (Subtype.ext m.symm))) t

namespace Cover
variable (L : P.Cover D Q) (h : L.ForwardOrder r)

include h in
theorem read_view (g : (L.chart x).Aligned o) (e : Facing o r) (f : P.Site → F) (k : ℕ) :
    (L.chart x).view Q f o k = rooted (f ∘ L.map) k o := by
  induction k generalizing x with
  | zero => cases o <;> rfl
  | succ k ih =>
    rw [Chart.view_succ,rooted]
    apply Prod.ext
    · rfl
    funext j
    simp only [build,Chart.read_child _ g]
    cases u : child o j with
    | none => rfl
    | some i =>
      have t := e.farther i.property (Selects.fresh _ ((child_iff i).mp u))
      simp only [Option.map_some]
      change some (P.numbering.side Q f k (Q.mate (L.port i.property))) = _
      rw [L.back]
      exact congrArg some (ih (o := some ⟨x,i.property.symm⟩) (fun {_} => h i.property t) (Or.inr ⟨_,rfl,t⟩))

theorem read_star (g : (L.chart x).Aligned none) (u : L.ForwardOrder x)
    (f : P.Site → F) (k : ℕ) :
    P.numbering.walk Q f k (L.map x) =
      rooted (f ∘ L.map) k (none : Around D x) :=
  L.read_view u (o := none) @g (Or.inl rfl) f k

theorem read_edge (a : D.graph.Adj x y) (g : (L.chart x).Aligned (some ⟨y,a⟩))
    (u : L.ForwardOrder x) (f : P.Site → F) (k : ℕ) :
    P.numbering.both k (P.numbering.walk Q f (k+1)) (L.port a) =
      fork (f ∘ L.map) k a := by
  have t : D.depth y x = D.depth x x + 1 := by rw [D.depth_adj a.symm,D.depth_self]
  rw [both_walk,L.back]
  exact Prod.ext (L.read_view u (o := some ⟨y,a⟩) @g (Or.inl rfl) f k)
    (L.read_view u (o := some ⟨x,a.symm⟩) (fun {_} => u a t) (Or.inr ⟨_,rfl,t⟩) f k)

end Cover

end Parts
end Types
end GaussianWave

end
