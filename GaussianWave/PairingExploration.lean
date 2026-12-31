import GaussianWave.Configurations

/-!
# Uniformity of the pairing produced by shuffling

An exchange puts one specified pair in place without disturbing any
already correct pairs. Hence the orbit contains every compatible
pairing. A bijection between fibers proves uniformity.
-/

noncomputable section
namespace GaussianWave.Config.Pairing
open Counting Fintype
open scoped Classical

variable {A C : Type} {c : A → C} {rev : Equiv.Perm C} (P Q : Pairing A)

@[ext] theorem ext (h : ∀ x, P.mate x = Q.mate x) : P = Q := by
  cases P
  cases Q
  cases funext h
  rfl

instance [Fintype A] : Fintype (Pairing A) :=
  Fintype.ofInjective Pairing.mate (fun _ _ e => ext _ _ (congrFun e))

def exchange (x : A) := Equiv.swap (P.mate x) (Q.mate x)

theorem exchange_preserves (u : P.Respects c rev) (v : Q.Respects c rev) (x i : A) :
    c (P.exchange Q x i) = c i := by
  rw [exchange,Equiv.swap_apply_def]
  split
  · subst i; rw [u x,v x]
  · split
    · subst i; rw [u x,v x]
    · rfl

theorem correct (x : A) : (P.shifted (P.exchange Q x)).mate x = Q.mate x := by
  change P.exchange Q x (P.mate ((P.exchange Q x).symm x)) = _
  rw [exchange,Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne (P.free x).symm (Q.free x).symm,
    Equiv.swap_apply_left]

theorem keeps {x i : A} (d : P.mate x ≠ Q.mate x) (g : P.mate i = Q.mate i) :
    (P.shifted (P.exchange Q x)).mate i = Q.mate i := by
  have e : i ≠ x := fun a => d (a ▸ g)
  have f : P.mate i ≠ P.mate x := P.back.injective.ne e
  have k : P.mate i ≠ Q.mate x := g.symm ▸ Q.back.injective.ne e
  have a : i ≠ P.mate x := by
    rintro rfl
    rw [P.back] at g
    exact d ((Q.back.injective (g.symm.trans (Q.back x).symm)))
  have b : i ≠ Q.mate x := by
    rintro rfl
    rw [Q.back] at g
    exact d (P.back.injective (g.trans (P.back x).symm)).symm
  change P.exchange Q x (P.mate ((P.exchange Q x).symm i)) = _
  rw [exchange,Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne a b,
    Equiv.swap_apply_of_ne_of_ne f k,g]

theorem align (u : P.Respects c rev) (v : Q.Respects c rev) (s : Finset A) :
    ∃ p : Shuffle c, ∀ i ∈ s, (P.shifted p.val).mate i = Q.mate i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨Equiv.refl _,fun _ => rfl⟩,fun _ a => False.elim (by simp at a)⟩
  | @insert x s _ ih =>
    obtain ⟨p,h⟩ := ih
    let R := P.shifted p.val
    by_cases d : R.mate x = Q.mate x
    · exact ⟨p,fun i a => (Finset.mem_insert.mp a).elim (fun r => r.symm ▸ d) (h i)⟩
    let z := R.exchange Q x
    let w : Shuffle c := ⟨p.val.trans z,fun i =>
      (R.exchange_preserves Q (P.shifted_respects u p) v x (p.val i)).trans (p.property _)⟩
    refine ⟨w,?_⟩
    intro i a
    change (R.shifted z).mate i = Q.mate i
    rcases Finset.mem_insert.mp a with rfl|a
    · exact R.correct Q _
    · exact R.keeps Q d (h i a)

variable [Fintype A]
theorem transitive (u : P.Respects c rev) (v : Q.Respects c rev) :
    ∃ p : Shuffle c, P.shifted p.val = Q := by
  obtain ⟨p,h⟩ := P.align Q u v Finset.univ
  exact ⟨p,ext _ _ (fun i => h i (Finset.mem_univ _))⟩

def compose (z : Shuffle c) : Equiv.Perm (Shuffle c) where
  toFun p := ⟨p.val.trans z.val,fun i => (z.property _).trans (p.property i)⟩
  invFun p := ⟨p.val.trans z.val.symm,fun i => by
    change c (z.val.symm (p.val i)) = c i
    rw [← z.property (z.val.symm (p.val i)),Equiv.apply_symm_apply,p.property]⟩
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

omit [Fintype A] in
theorem shift_cancel (p : Equiv.Perm A) (e : P.shifted p = Q.shifted p) : P = Q := by
  refine ext _ _ (fun x => ?_)
  have q := congrArg (fun R => R.mate (p x)) e
  simp only [shifted_apply,Equiv.apply_eq_iff_eq] at q
  exact q

variable (R : Pairing A)
theorem equal_fibers (q : Q.Respects c rev) (r : R.Respects c rev) :
    card {p : Shuffle c // P.shifted p.val = Q} =
    card {p : Shuffle c // P.shifted p.val = R} := by
  obtain ⟨z,e⟩ := Q.transitive R q r
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (compose z)
  intro p
  rw [← e]
  change P.shifted p.val = Q ↔ (P.shifted p.val).shifted z.val = Q.shifted z.val
  exact ⟨fun h => congrArg (fun W : Pairing A => W.shifted z.val) h,shift_cancel _ _ _⟩

abbrev Valid (c : A → C) (rev : Equiv.Perm C) := {P : Pairing A // P.Respects c rev}

def draw (a : P.Respects c rev) (p : Shuffle c) : Valid c rev :=
  ⟨P.shifted p.val,P.shifted_respects a p⟩

theorem uniform (a : P.Respects c rev) (q : Q.Respects c rev) :
    card (Valid c rev) * card {p : Shuffle c // P.shifted p.val = Q} = card (Shuffle c) := by
  let f := P.draw a
  have u (y : Valid c rev) :
      card {p // f p = y} = card {p : Shuffle c // P.shifted p.val = Q} := by
    refine Eq.trans ?_ (P.equal_fibers y.val Q y.property q)
    exact card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun p =>
      ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩))
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at e
  simp_rw [u] at e
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using e

end GaussianWave.Config.Pairing

end

/-!
# Symmetry of the unexposed half-edges

A slice of shuffles has H exposed if H is closed under the current
pairing and the slice is invariant under swaps of unused points in the
same class. Conditioning on any next pair preserves these properties.
-/

noncomputable section
namespace GaussianWave.Config
open Counting Fintype
open scoped Classical

variable {A C : Type} [Fintype A] {c : A → C} {P : Pairing A}

def swapPoint (c : A → C) {x y : A} (e : c x = c y) : Shuffle c :=
  ⟨Equiv.swap x y,fun i => by
    rw [Equiv.swap_apply_def]
    split
    · subst i; exact e.symm
    · split
      · subst i; exact e
      · rfl⟩

def trans (c : A → C) {x y : A} (e : c x = c y) :=
  Pairing.compose (swapPoint c e)

def next (P : Pairing A) (p : Shuffle c) (x : A) := (P.shifted p.val).mate x

omit [Fintype A] in
theorem next_back (p : Shuffle c) (x : A) : next P p (next P p x) = x :=
  (P.shifted p.val).back x

omit [Fintype A] in
theorem next_swap {x y z : A} (e : c y = c z) (u : x ≠ y) (v : x ≠ z) (p : Shuffle c) :
    next P (trans c e p) x = Equiv.swap y z (next P p x) := by
  change Equiv.swap y z (next P p ((Equiv.swap y z).symm x)) = _
  rw [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne u v]

structure Exposed (P : Pairing A) (B : Finset (Shuffle c)) (H : Finset A) : Prop where
  closed : ∀ p ∈ B, ∀ x ∈ H, next P p x ∈ H
  stable : ∀ p ∈ B, ∀ y ∉ H, ∀ z ∉ H, ∀ e : c y = c z, trans c e p ∈ B

def branch (P : Pairing A) (B : Finset (Shuffle c)) (x y : A) :=
  B.filter fun p => next P p x = y

namespace Exposed
variable {B : Finset (Shuffle c)} {H : Finset A} (s : Exposed P B H)

theorem start (P : Pairing A) (c : A → C) : Exposed P (Finset.univ : Finset (Shuffle c)) ∅ :=
  ⟨fun _ _ _ u => False.elim (by simp at u),fun _ _ _ _ _ _ _ => Finset.mem_univ _⟩

include s
omit [Fintype A]
theorem fresh {p : Shuffle c} (a : p ∈ B) {x : A} (u : x ∉ H) : next P p x ∉ H := by
  intro f
  exact u (next_back p x ▸ s.closed p a _ f)

theorem reveal (x y : A) :
    Exposed P (branch P B x y) (insert x (insert y H)) := by
  constructor
  · intro p a i u
    obtain ⟨a,b⟩ := Finset.mem_filter.mp a
    simp only [Finset.mem_insert] at u ⊢
    rcases u with rfl|rfl|u
    · exact Or.inr (Or.inl b)
    · exact Or.inl (by rw [← b,next_back])
    · exact Or.inr (Or.inr (s.closed _ a i u))
  · intro p a i u j v e
    obtain ⟨a,b⟩ := Finset.mem_filter.mp a
    simp only [Finset.mem_insert,not_or] at u v
    apply Finset.mem_filter.mpr
    refine ⟨s.stable _ a _ u.2.2 _ v.2.2 e,?_⟩
    rw [next_swap e (Ne.symm u.1) (Ne.symm v.1),b,Equiv.swap_apply_of_ne_of_ne
      (Ne.symm u.2.1) (Ne.symm v.2.1)]

theorem exchange_le {x y z : A} (u : y ∉ H) (v : z ∉ H) (a : x ≠ y) (b : x ≠ z)
    (e : c y = c z) : (branch P B x y).card ≤ (branch P B x z).card := by
  apply Finset.card_le_card_of_injOn (trans c e) _ (trans c e).injective.injOn
  intro p t
  obtain ⟨t,g⟩ := Finset.mem_filter.mp t
  apply Finset.mem_filter.mpr
  refine ⟨s.stable _ t _ u _ v e,?_⟩
  rw [next_swap e a b,g,Equiv.swap_apply_left]

end Exposed
end GaussianWave.Config

end

/-!
# One adaptive exposure

Given the history, a newly queried half-edge has at least K possible
partners. At most |D| of them lie in the forbidden set. Subsequent
queries are allowed to depend on the partner just revealed.
-/

noncomputable section
namespace GaussianWave.Config
open Counting Fintype
open scoped Classical

variable {A C : Type} [Fintype A] {c : A → C} {P : Pairing A}
    {B : Finset (Shuffle c)} {H : Finset A}

omit [Fintype A] in
theorem sum_branch (P : Pairing A) (B : Finset (Shuffle c)) (x : A) (D : Finset A) :
    (∑ y ∈ D, ((branch P B x y).card : ℝ)) =
      ((B.filter (fun p => next P p x ∈ D)).card : ℝ) := by
  rw [← Nat.cast_sum]
  exact congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_card_fiberwise_eq_card_filter B D (fun p => next P p x))

theorem sum_all (P : Pairing A) (B : Finset (Shuffle c)) (x : A) :
    (∑ y, ((branch P B x y).card : ℝ)) = B.card := by
  rw [sum_branch]
  simp

namespace Exposed
variable (s : Exposed P B H) {K : ℝ} {x : A} (u : x ∉ H)
  (m : ∀ y, K + H.card + 1 ≤ (count c (c y) : ℝ))
include s u m

theorem branch_le (y : A) : K * (branch P B x y).card ≤ (B.card : ℝ) := by
  by_cases a : (branch P B x y).Nonempty
  · obtain ⟨p,g⟩ := a
    obtain ⟨g,h⟩ := Finset.mem_filter.mp g
    have b : y ∉ H := h ▸ s.fresh g u
    have v : x ≠ y := by rw [← h]; exact (P.shifted p.val).free x |>.symm
    let D := Finset.univ.filter fun z => c z = c y
    let F := D \ insert x H
    have w : K ≤ F.card := by
      have e : count c (c y) = D.card := Fintype.card_subtype _
      have i := m y
      rw [e] at i
      have f := Finset.card_sdiff_add_card_inter D (insert x H)
      have g := (Finset.card_le_card (Finset.inter_subset_right (s₁ := D))).trans
        (Finset.card_insert_le x H)
      have r : D.card ≤ F.card + H.card + 1 := by unfold F; omega
      have w : (D.card:ℝ) ≤ F.card + (H.card:ℝ) + 1 := by exact_mod_cast r
      linarith
    apply le_trans (mul_le_mul_of_nonneg_right w (Nat.cast_nonneg _))
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply le_trans _ ((sum_branch P B x F).le.trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)))
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨d,t⟩ := Finset.mem_sdiff.mp hz
    simp only [Finset.mem_insert,not_or] at t
    exact Nat.cast_le.mpr (s.exchange_le b t.2 v (Ne.symm t.1) (Finset.mem_filter.mp d).2.symm)
  · rw [Finset.not_nonempty_iff_eq_empty.mp a]
    simp

theorem split (k : 0 ≤ K) (D : Finset A) (L : ℝ) (l : 0 ≤ L) (f : Shuffle c → Prop)
    (later : ∀ y, y ∉ D → K * ((branch P B x y).filter f).card ≤ L * (branch P B x y).card) :
    K * (B.filter f).card ≤ (L + D.card) * (B.card : ℝ) := by
  have e (y : A) : branch P (B.filter f) x y = (branch P B x y).filter f := by
    unfold branch
    ext p
    simp only [Finset.mem_filter,and_comm,and_left_comm]
  rw [add_mul,← sum_all P (B.filter f) x,← sum_all P B x]
  have a : (D.card : ℝ) * (∑ y, ((branch P B x y).card : ℝ)) =
      ∑ y : A, if y ∈ D then (B.card : ℝ) else 0 := by
    rw [sum_all,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  rw [a,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  rw [e]
  by_cases t : y ∈ D
  · rw [if_pos t]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) k).trans
      ((s.branch_le u m y).trans (le_add_of_nonneg_left (by positivity)))
  · rw [if_neg t,add_zero]
    exact later y t

end Exposed
end GaussianWave.Config

end

/-!
# A quantitative first-collision bound for nonbacktracking walks

An address refers to the original numbered port, before skipping. The
walk stops on an invalid address or immediate reversal. Thus a collision
is a genuine return along a nonbacktracking path.
-/

noncomputable section
namespace GaussianWave.Config.Numbering
open Counting Fintype
open scoped Classical

variable {A C V J : Type} {c : A → C} (R : Numbering V A J)

def Collision (Q : Pairing A) : (n : ℕ) → (Fin n → J) → Finset V → V → Option A → Prop
  | 0, _, _, _, _ => False
  | n+1, w, S, v, o => ∃ i, R.get v (w 0) = some i ∧ some i ≠ o ∧
    (R.owner (Q.mate i) ∈ S ∨
      Collision Q n (fun j => w j.succ) (insert (R.owner (Q.mate i)) S)
        (R.owner (Q.mate i)) (some (Q.mate i)))

def FirstReturn (Q : Pairing A) (v : V) (n : ℕ) (w : Fin n → J) :=
  R.Collision Q n w {v} v none

variable [Fintype A] [Fintype J]

def forbidden (S : Finset V) := Finset.univ.filter fun i => R.owner i ∈ S

theorem forbidden_size (S : Finset V) : (R.forbidden S).card ≤ S.card * card J := by
  let f := fun i : A => (R.owner i,R.slot i)
  have e : Function.Injective f := by
    intro i j h
    have a : R.owner i = R.owner j := congrArg Prod.fst h
    have b : R.slot i = R.slot j := congrArg Prod.snd h
    have g := R.read i
    rw [a,b,R.read] at g
    exact (Option.some.inj g).symm
  rw [← Finset.card_univ (α := J),← Finset.card_product]
  exact Finset.card_le_card_of_injOn f
    (fun i h => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h).2,Finset.mem_univ _⟩) e.injOn

def cost (J : Type) [Fintype J] (D : ℕ) : ℝ := ((D:ℝ)+1) * card J

theorem cost_nonneg (J : Type) [Fintype J] (D : ℕ) : 0 ≤ cost J D := by
  unfold cost
  positivity

theorem collision_bound (own : ∀ v j i, R.get v j = some i → R.owner i = v)
    {P : Pairing A} (D : ℕ) {K : ℝ} (hk : 0 ≤ K)
    (m : ∀ y, K + 2*D + 1 ≤ (count c (c y) : ℝ))
    (n : ℕ) (w : Fin n → J) {B : Finset (Shuffle c)} {H : Finset A} {S : Finset V}
    {v : V} {o : Option A} (s : Exposed P B H) (q : H.card + 2*n ≤ 2*D)
    (u : S.card + n ≤ D+1) (a : v ∈ S) (b : ∀ i ∈ H, R.owner i ∈ S)
    (d : ∀ i ∈ H, R.owner i = v → some i = o) :
    K * ((B.filter fun p => R.Collision (P.shifted p.val) n w S v o).card : ℝ) ≤
      (n : ℝ) * cost J D * B.card := by
  induction n generalizing B H S v o with
  | zero => simp [Collision]
  | succ n ih =>
    let f := fun p : Shuffle c => R.Collision (P.shifted p.val) (n+1) w S v o
    by_cases e : ∃ i, R.get v (w 0) = some i ∧ some i ≠ o
    · obtain ⟨x,g,h⟩ := e
      have i := own _ _ _ g
      have z : x ∉ H := fun f => h (d _ f i)
      have r : ∀ y, K + H.card + 1 ≤ (count c (c y) : ℝ) := by
        have j : (H.card : ℝ) ≤ 2 * D := by exact_mod_cast (show H.card ≤ 2*D by omega)
        intro y
        linarith [m y]
      have W : ((R.forbidden S).card : ℝ) ≤ cost J D := by
        have j := (R.forbidden_size S).trans
          (Nat.mul_le_mul_right (card J) (show S.card ≤ D+1 by omega))
        unfold cost
        exact_mod_cast j
      have t : 0 ≤ (n:ℝ) * cost J D := mul_nonneg (Nat.cast_nonneg _) (cost_nonneg _ _)
      refine le_trans (s.split z r hk (R.forbidden S) _ t f ?_) ?_
      · intro y hy
        have k : R.owner y ∉ S := fun p => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩)
        let U := insert (R.owner y) S
        have j : (insert x (insert y H)).card + 2*n ≤ 2*D := by
          have v := Finset.card_insert_le x (insert y H)
          have l := Finset.card_insert_le y H
          omega
        have l : U.card + n ≤ D+1 := by
          unfold U
          have v := Finset.card_insert_le (R.owner y) S
          omega
        have p : ∀ i ∈ insert x (insert y H), R.owner i ∈ U := by
          intro i u
          simp only [Finset.mem_insert] at u
          rcases u with rfl|rfl|u
          · exact Finset.mem_insert_of_mem (by rwa [own _ _ _ g])
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (b _ u)
        have p' : ∀ i ∈ insert x (insert y H), R.owner i = R.owner y → some i = some y := by
          intro i u d
          simp only [Finset.mem_insert] at u
          rcases u with rfl|rfl|u
          · exact False.elim (k (d ▸ (show R.owner _ ∈ S by rwa [own _ _ _ g])))
          · rfl
          · exact False.elim (k (d ▸ b _ u))
        apply le_trans _ (ih (fun j => w j.succ) (s.reveal x y) j l
          (Finset.mem_insert_self _ _) p p')
        apply mul_le_mul_of_nonneg_left _ hk
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro r z
        obtain ⟨z,hf⟩ := Finset.mem_filter.mp z
        refine Finset.mem_filter.mpr ⟨z,?_⟩
        have a : (P.shifted r.val).mate x = y := (Finset.mem_filter.mp z).2
        obtain ⟨i,e,_,hj⟩ := hf
        have m := Option.some.inj (e.symm.trans g)
        subst i
        rw [a] at hj
        exact hj.resolve_left k
      · apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Nat.cast_succ,add_mul,one_mul]
        exact add_le_add le_rfl W
    · have r : B.filter f = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨i,g,h,_⟩ := (Finset.mem_filter.mp hp).2
        exact e ⟨i,g,h⟩
      change K * ((B.filter f).card : ℝ) ≤ _
      rw [r,Finset.card_empty,Nat.cast_zero,mul_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cost_nonneg _ _)) (Nat.cast_nonneg _)

end GaussianWave.Config.Numbering

end

/-!
# Uniform finite averages, Markov's inequality and convergence in probability
-/

noncomputable section
namespace GaussianWave.Counting
open Filter Topology Fintype
open scoped Classical

namespace Law
variable {Ω V : Type*} [Fintype Ω] [Fintype V] (P : Law Ω)

def uniform (h : 0 < card Ω) : Law Ω where
  p _ := (card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  mass := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ (Nat.cast_pos.mpr h).ne']

theorem mean_uniform (h : 0 < card Ω) (f : Ω → ℝ) :
    (uniform h).mean f = (∑ x, f x) / card Ω := by
  change (∑ x, (card Ω : ℝ)⁻¹ * f x) = _
  rw [← Finset.mul_sum,div_eq_inv_mul]

theorem prob_uniform (h : 0 < card Ω) (p : Ω → Prop) :
    (uniform h).prob p = ((Finset.univ.filter p).card : ℝ) / card Ω := by
  rw [prob,mean_uniform,Finset.sum_boole]

theorem mean_nonneg {f : Ω → ℝ} (a : ∀ i, 0 ≤ f i) : 0 ≤ P.mean f :=
  (P.avg_const 0).symm.le.trans (P.mono a)

theorem markov {f : Ω → ℝ} (a : ∀ i, 0 ≤ f i) (p : Ω → Prop)
    {b : ℝ} (h : ∀ i, p i → b ≤ f i) : b * P.prob p ≤ P.mean f := by
  rw [prob,← smul_eq_mul,← map_smul]
  apply P.mono
  intro i
  simp only [Pi.smul_apply,smul_eq_mul]
  split
  · rw [mul_one]; exact h i (by assumption)
  · rw [mul_zero]; exact a i

theorem swap (Q : Law V) (f : V → Ω → ℝ) :
    P.mean (fun z => Q.mean (fun v => f v z)) = Q.mean (fun v => P.mean (f v)) := by
  simp only [mean,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Law

theorem inProb_of_mean_zero {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {P : ∀ n, Law (Ω n)}
    {X : ∀ n, Ω n → ℝ} (a : ∀ n i, 0 ≤ X n i)
    (b : Tendsto (fun n => (P n).mean (X n)) atTop (𝓝 0)) : InProb P X 0 := by
  intro W w
  obtain ⟨ε,h,u⟩ := Metric.mem_nhds_iff.mp w
  have t := b.div_const ε
  rw [zero_div] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
  · exact fun n => (P n).prob_nonneg _
  · intro n
    rw [le_div_iff₀ h,mul_comm]
    apply (P n).markov (a n)
    intro i e
    by_contra! q
    exact e (u (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (a n i)]; exact q))

end GaussianWave.Counting

end

/-!
# A quantitative local tree condition

Except at a small fraction of roots, every nonbacktracking walk of
length at most D visits distinct vertices. D can be chosen to include
all possible witnesses to a cycle at any fixed radius.
-/

noncomputable section
namespace GaussianWave.Config.Numbering
open Counting Fintype
open scoped Classical
variable {A C V J : Type} (R : Numbering V A J)

abbrev Addresses (J : Type) (D : ℕ) := Σ n : Fin (D+1), Fin n.val → J

def Bad (Q : Pairing A) (v : V) (D : ℕ) : Prop :=
  ∃ z : Addresses J D, R.FirstReturn Q v z.1.val z.2

variable [Fintype A] [Fintype J] (P : Pairing A) (c : A → C)

def constant (J : Type) [Fintype J] (D : ℕ) : ℝ :=
  card (Addresses J D) * (D * cost J D)

def draws (c : A → C) := Law.uniform (shuffle_pos c)

variable (own : ∀ v j i, R.get v j = some i → R.owner i = v)
  {D : ℕ} {K : ℝ} (hk : 0 < K)
  (m : ∀ y, K + 2*D + 1 ≤ (count c (c y) : ℝ))
include own hk m

theorem bad_vertex (v : V) :
    (draws c).prob (fun p => R.Bad (P.shifted p.val) v D) ≤ constant J D / K := by
  let f (z : Addresses J D) := Finset.univ.filter (fun p : Shuffle c =>
    R.FirstReturn (P.shifted p.val) v z.1.val z.2)
  have e : (Finset.univ.filter (fun p : Shuffle c => R.Bad (P.shifted p.val) v D)) =
      Finset.univ.biUnion f := by ext; simp [Bad,f]
  have a (z : Addresses J D) : K * (f z).card ≤
      (D : ℝ) * cost J D * card (Shuffle c) := by
    have t : z.1.val ≤ D := Nat.le_of_lt_succ z.1.isLt
    have g := R.collision_bound own D hk.le m z.1.val z.2 (Exposed.start P c)
      (by simp; omega) (S := {v}) (v := v) (o := none)
      (by simp; omega) (Finset.mem_singleton_self _)
      (fun _ e => False.elim (by simp at e)) (fun _ e => False.elim (by simp at e))
    rw [Finset.card_univ] at g
    exact g.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t) (cost_nonneg _ _)) (Nat.cast_nonneg _))
  rw [draws,Law.prob_uniform,e,div_le_div_iff₀ (Nat.cast_pos.mpr (shuffle_pos c)) hk,mul_comm]
  have y : ((Finset.univ.biUnion f).card : ℝ) ≤ ∑ z, ((f z).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr Finset.card_biUnion_le
  apply (mul_le_mul_of_nonneg_left y hk.le).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun z _ => a z)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,constant,← mul_assoc]

variable [Fintype V]
omit own hk m in
def badFraction (D : ℕ) (p : Shuffle c) :=
  ((Finset.univ.filter fun v => R.Bad (P.shifted p.val) v D).card : ℝ) / card V

theorem expected_bad (h : 0 < card V) :
    (draws c).mean (R.badFraction P c D) ≤ constant J D / K := by
  let Q := Law.uniform h
  let g := fun (v : V) (p : Shuffle c) => if R.Bad (P.shifted p.val) v D then (1:ℝ) else 0
  have e : R.badFraction P c D = fun p => Q.mean (fun v => g v p) := by
    funext p
    rw [badFraction,← Law.prob_uniform h]
    rfl
  rw [e,Law.swap]
  exact (Q.mono (g := fun _ => constant J D / K) (fun v => R.bad_vertex P c own hk m v)).trans
    (Q.avg_const _).le

end GaussianWave.Config.Numbering

end

/-!
# Vanishing fraction of roots with nonbacktracking self-intersections

The result holds along every growing sequence of admissible sizes, at
each fixed depth. No limit theorem for the configuration model is assumed.
-/

noncomputable section
namespace GaussianWave.Types
open Counting Config Config.Numbering Fintype Filter Topology
open scoped Classical

local instance (priority := 2000) shFinite {A C : Type} [Fintype A] (c : A → C) :
    Fintype (Shuffle c) := by infer_instance

variable {I : Type} [Fintype I] [DecidableEq I] (B : Types I)

theorem weight_floor : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ B.w i := by
  have e : Finset.univ.Nonempty (α := I) := by
    by_contra h
    have q := B.normalized
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at q
    exact zero_ne_one q
  obtain ⟨i,_,u⟩ := Finset.exists_min_image _ B.w e
  exact ⟨B.w i,B.positive i,fun j => u j (Finset.mem_univ _)⟩

namespace Parts
variable {B} (P : B.Parts)

theorem occupied {δ : ℝ} (a : ∀ i, δ ≤ B.w i) (y : P.Port) :
    δ * P.N ≤ (Counting.count P.color (P.color y) : ℝ) := by
  change δ * P.N ≤ (Counting.count P.color (y.1.1,y.2.1) : ℝ)
  have g : 1 ≤ B.degTo y.1.1 y.2.1 := Nat.succ_le_of_lt
    (lt_of_le_of_lt (Nat.zero_le _) y.2.2.isLt)
  rw [P.block_count,Nat.cast_mul,P.ratio,mul_comm δ]
  exact (mul_le_mul_of_nonneg_left (a _) (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (B.positive _).le)
      (by exact_mod_cast g))

def collisionRate (D : ℕ) := P.numbering.badFraction P.template P.color D

theorem expected_rate (D : ℕ) {δ : ℝ} (a : ∀ i, δ ≤ B.w i)
    (g : 0 < δ * P.N - (2*D+1)) :
    (draws P.color).mean (P.collisionRate D) ≤
      Numbering.constant B.Address D / (δ * P.N - (2*D+1)) :=
  P.numbering.expected_bad P.template P.color (fun _ _ _ e => (P.read_port e).1)
    g (fun y => by linarith [P.occupied a y]) (P.sites.symm ▸ P.size)

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
include grow

theorem mean_local (D : ℕ) :
    Tendsto (fun n => (draws (Z n).color).mean ((Z n).collisionRate D)) atTop (𝓝 0) := by
  obtain ⟨δ,h,u⟩ := B.weight_floor
  have t : Tendsto (fun n => δ * (Z n).N - (2*D+1)) atTop atTop := by
    refine tendsto_atTop.2 (fun y => ?_)
    filter_upwards [(grow.const_mul_atTop h).eventually (eventually_ge_atTop (y + (2*D+1)))]
      with i a
    exact le_sub_iff_add_le.mpr a
  have q := (tendsto_const_nhds (x := Numbering.constant B.Address D)).div_atTop t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
  · exact Eventually.of_forall (fun n => Law.mean_nonneg _ (fun p =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  · exact (t.eventually (eventually_gt_atTop 0)).mono (fun n v => (Z n).expected_rate D u v)

theorem local_convergence (D : ℕ) :
    InProb (fun n => draws (Z n).color) (fun n => (Z n).collisionRate D) 0 :=
  inProb_of_mean_zero (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mean_local Z grow D)

end Parts
end GaussianWave.Types

end
