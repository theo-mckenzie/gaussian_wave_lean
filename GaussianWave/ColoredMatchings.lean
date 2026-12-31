import GaussianWave.LiftCounting
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Finite matching counts. First prescribe the second label at each point.
All fibers in the ensuing count have the same cardinality. -/
noncomputable section
namespace GaussianWave.Counting.Colored
open Fintype Config Config.Enumeration
open scoped Classical
variable {A B S T : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T]

theorem card_congr' {X Y : Type} {_x : Fintype X} {_y : Fintype Y} (e : X ≃ Y) :
    @card X _x = @card Y _y :=
  @card_congr X Y _x _y e

abbrev Transport (f : A → S) (g : B → S) := {e : A ≃ B // ∀ i, g (e i) = f i}

omit [Fintype S] in
theorem transport_exists (f : A → S) (g : B → S) (h : count f = count g) :
    Nonempty (Transport f g) := by
  let u (s : S) : {i // f i = s} ≃ {j // g j = s} :=
    Fintype.equivOfCardEq (congrFun h s)
  exact ⟨⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight u).trans (Equiv.sigmaFiberEquiv g)),
    fun i => (u (f i) ⟨i,rfl⟩).property⟩⟩

theorem transport_card (f : A → S) (g : B → S) (h : count f = count g) :
    card (Transport f g) = ∏ s, (count f s).factorial := by
  let u := (transport_exists f g h).some
  rw [← shuffle_count]
  apply card_congr
  refine ⟨fun e => ⟨e.val.trans u.val.symm,fun i => by
      rw [Equiv.trans_apply,← u.property,u.val.apply_symm_apply,e.property]⟩,
    fun p => ⟨p.val.trans u.val,fun i => by rw [Equiv.trans_apply,u.property,p.property]⟩,?_,?_⟩
  · intro e; apply Subtype.ext; ext i; exact u.val.apply_symm_apply _
  · intro p; apply Subtype.ext; ext i; exact u.val.symm_apply_apply _

abbrev Words (f : A → S) (m : S × T → ℕ) := {w : A → T // count (refineBy f w) = m}

theorem words_exist (f : A → S) (m : S × T → ℕ) (u : ∀ s, ∑ t, m (s,t) = count f s) :
    Nonempty (Words f m) := by
  let X := Σ z, Fin (m z)
  let c : X → S := fun x => x.1.1
  let w : X → T := fun x => x.1.2
  have h (z : S × T) : count (refineBy c w) z = m z := by
    let a : Fin (m z) ≃ {i // refineBy c w i = z} :=
      ⟨fun i => ⟨⟨z,i⟩,rfl⟩,fun i => (show i.val.1 = z from i.property) ▸ i.val.2,
        fun i => rfl,by rintro ⟨⟨j,i⟩,e⟩;change j = z at e;subst j;rfl⟩
    exact same_card.trans ((card_congr a.symm).trans (card_fin _))
  have b : count c = count f := by
    funext s
    rw [← row_count c w,←u s]
    exact Finset.sum_congr rfl fun i _ => h _
  obtain ⟨e⟩ := transport_exists f c b.symm
  refine ⟨⟨w ∘ e.val,funext fun z => Eq.trans ?_ (h z)⟩⟩
  apply card_congr'
  exact e.val.subtypeEquiv (fun i => by simp [refineBy,e.property])

theorem words_card (f : A → S) (m : S × T → ℕ) (u : ∀ s, ∑ t, m (s,t) = count f s) :
    card (Words f m) * (∏ z, (m z).factorial) = ∏ s, (count f s).factorial := by
  let w := (words_exist f m u).some
  let L (p : Shuffle f) : Words f m := ⟨w.val ∘ p.val,by
    funext z
    refine Eq.trans ?_ (congrFun w.property z)
    apply card_congr'
    exact p.val.subtypeEquiv (fun i => by simp [refineBy,p.property])⟩
  rw [← shuffle_count]
  symm
  apply fiber_card L
  intro v
  have d : count (refineBy f v.val) = count (refineBy f w.val) :=
    v.property.trans w.property.symm
  have b := transport_card _ _ d
  rw [v.property] at b
  refine Eq.trans ?_ b
  apply card_congr'
  refine ⟨fun p => ⟨p.val.val,fun i => Prod.ext (p.val.property i)
    (congrFun (congrArg Subtype.val p.property) i)⟩,
    fun e => ⟨⟨e.val,fun i => congrArg Prod.fst (e.property i)⟩,
      Subtype.ext (funext fun i => congrArg Prod.snd (e.property i))⟩,fun _ => rfl,fun _ => rfl⟩

end GaussianWave.Counting.Colored

end

/-! Exact finite bipartite matching formula, including zero histogram cells. -/
noncomputable section
namespace GaussianWave.Counting.Colored
open Fintype Config Config.Enumeration
open scoped Classical
variable {A B S T : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T]

abbrev Bipartite (f : A → S) (g : B → T) (m : S × T → ℕ) :=
  {e : A ≃ B // count (refineBy f (g ∘ e)) = m}

omit [Fintype T] in
theorem col_count (f : A → S) (w : A → T) (t : T) :
    ∑ s, count (refineBy f w) (s,t) = count w t := by
  rw [← row_count w f]
  apply Finset.sum_congr rfl
  intro s _
  apply card_congr'
  exact (Equiv.refl A).subtypeEquiv (fun i => by simp [refineBy,and_comm])

theorem bipartite (f : A → S) (g : B → T) (m : S × T → ℕ)
    (u : ∀ s, ∑ t, m (s,t) = count f s) (v : ∀ t, ∑ s, m (s,t) = count g t) :
    card (Bipartite f g m) * (∏ z, (m z).factorial) =
      (∏ s, (count f s).factorial) * ∏ t, (count g t).factorial := by
  let L (e : Bipartite f g m) : Words f m := ⟨g ∘ e.val,e.property⟩
  have b : card (Bipartite f g m) = card (Words f m) * ∏ t, (count g t).factorial := by
    apply fiber_card L
    intro w
    have j : count w.val = count g := by
      funext t
      rw [← col_count f w.val, w.property,v]
    have d := transport_card _ _ j
    rw [j] at d
    refine Eq.trans ?_ d
    apply card_congr'
    exact ⟨fun e => ⟨e.val.val,fun i => congrFun (congrArg Subtype.val e.property) i⟩,
      fun e => ⟨⟨e.val,by rw [show g ∘ e.val = w.val from funext e.property,w.property]⟩,
        Subtype.ext (funext e.property)⟩,fun _ => rfl,fun _ => rfl⟩
  rw [b,mul_right_comm,words_card f m u]

end GaussianWave.Counting.Colored

end

/-! Unexposed counts, symmetry and the parity constraint in a partial matching. -/
noncomputable section
namespace GaussianWave.Counting.Colored
open Fintype Config Config.Enumeration
open scoped Classical
variable {A B S T : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T]

open Config.Numbering
variable {U : Finset A} {x : A} {c : A → S} {r : Equiv.Perm S}

def left (c : A → S) (U : Finset A) (s : S) :=
  card {i : A // i ∉ U ∧ s = c i}

omit [Fintype S] in
theorem vacant (c : A → S) : left c ∅ = count c := by
  funext s
  apply card_congr'
  exact (Equiv.refl _).subtypeEquiv (by simp [eq_comm])

omit [Fintype S] in
theorem step (c : A → S) (u : x ∉ U) (s : S) :
    left c U s = left c (insert x U) s + if s = c x then 1 else 0 := by
  unfold left
  rw [card_subtype,card_subtype]
  by_cases b : s = c x
  · have e : Finset.univ.filter (fun i : A => i ∉ U ∧ s = c i) =
        insert x (Finset.univ.filter (fun i : A => i ∉ insert x U ∧ s = c i)) := by
      ext i
      by_cases v : i = x
      · subst i; simp [u,b]
      · simp [v]
    rw [e,if_pos b,Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg b,add_zero]
    congr 1
    ext i
    by_cases v : i = x
    · subst i; simp [b]
    · simp [v]

variable (Q : Pairing A) (q : Q.Respects c r) (h : ∀ i ∈ U, Q.mate i ∈ U)
omit [Fintype S] in
include q h in
theorem reverse_count (s : S) :
    left c U s = left c U (r s) := by
  apply card_congr'
  refine (show A ≃ A from ⟨Q.mate,Q.mate,Q.back,Q.back⟩).subtypeEquiv (fun i => ?_)
  change (i ∉ U ∧ s = c i) ↔ (Q.mate i ∉ U ∧ r s = c (Q.mate i))
  rw [q,Equiv.apply_eq_iff_eq]
  exact and_congr_left' (not_congr ⟨h i,fun a => Q.back i ▸ h _ a⟩)

omit [Fintype S] in
include q h in
theorem even_count (s : S) (f : r s = s) :
    Even (left c U s) := by
  let Y := {i // i ∉ U ∧ s = c i}
  let R : Pairing Y :=
    ⟨fun i => ⟨Q.mate i.val,fun a => i.property.1 (Q.back i.val ▸ h _ a),
      by rw [q,← i.property.2,f]⟩,
      fun i => Subtype.ext (Q.back i.val),fun i e => Q.free _ (congrArg Subtype.val e)⟩
  have b := card_congr R.layout
  rw [card_prod,card_bool,mul_two] at b
  exact ⟨card R.Side,same_card.trans b.symm⟩

end GaussianWave.Counting.Colored

end

/-! Under a transposed pair of colors, exposing the next pair divides
the shuffle to matching ratio by the number of available first points. -/
noncomputable section
namespace GaussianWave.Counting.Colored
open Fintype Config Config.Enumeration
open scoped Classical
variable {A B S T : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T]

def diagCost (n : ℕ) := 2 ^ (n / 2) * (n / 2).factorial

theorem diag_step {n : ℕ} (u : Even n) :
    diagCost (n+2) = (n+2) * diagCost n := by
  obtain ⟨k,rfl⟩ := u
  unfold diagCost
  rw [show (k+k+2)/2 = k+1 by omega,show (k+k)/2 = k by omega,
    Nat.factorial_succ,pow_succ]
  ring

variable [LinearOrder S]
def cost (z : S × S) (n : ℕ) :=
  if z.1 < z.2 then n.factorial else if z.1 = z.2 then diagCost n else 1

def denominator (m : S × S → ℕ) := ∏ z, cost z (m z)

omit [Fintype S] in
theorem cost_step (p z : S × S) (m t : S × S → ℕ)
    (b : m p = m p.swap) (e : p.1 = p.2 → Even (t p))
    (a : m z = t z + (if z = p then 1 else 0) + (if z = p.swap then 1 else 0)) :
    cost z (m z) = cost z (t z) *
      (if z = (if p.1 ≤ p.2 then p else p.swap) then m p else 1) := by
  rcases p with ⟨i,j⟩
  rcases lt_trichotomy i j with h|h|h
  · by_cases u : z = (i,j)
    · subst z
      simp [h.ne] at a
      simp [h,h.le,a,Nat.factorial_succ,mul_comm,cost]
    by_cases v : z = (j,i)
    · subst z; simp [cost,h.le,not_lt.mpr h.le,h.ne.symm]
    simp [u,v] at a
    simp [a,h.le,u]
  · subst j
    by_cases u : z = (i,i)
    · subst z
      simp at a
      simp [a,cost,show t (i,i) + 1 + 1 = t (i,i) + 2 by omega,diag_step (e rfl),mul_comm]
    simp [u] at a
    simp [a,u]
  · by_cases u : z = (i,j)
    · subst z; simp [cost,not_le.mpr h,not_lt.mpr h.le,h.ne.symm]
    by_cases v : z = (j,i)
    · subst z
      simp [h.ne] at a
      rw [if_neg (not_le.mpr h),b]
      simp [h,a,Nat.factorial_succ,mul_comm,cost]
    simp [u,v] at a
    simp [a,not_le.mpr h,v]

theorem denominator_step (p : S × S) (m t : S × S → ℕ)
    (b : m p = m p.swap) (e : p.1 = p.2 → Even (t p))
    (a : ∀ z, m z = t z + (if z = p then 1 else 0) + (if z = p.swap then 1 else 0)) :
    denominator m = denominator t * m p := by
  unfold denominator
  simp_rw [fun z => cost_step p z m t b e (a z)]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq']
  simp

open Config.Numbering
omit [Fintype S] in
theorem fix_step {c : A → S × S} {x : A} {U : Finset A} (u : x ∉ U) :
    card (Fix c U) = card (Available c U x) * card (Fix c (insert x U)) :=
  (same_card.trans (fix_number c u)).trans (congrArg₂ Nat.mul same_card same_card)

variable {U : Finset A} {c : A → S × S}
variable (Q : Pairing A) (q : Q.Respects c (Equiv.prodComm S S))

set_option maxHeartbeats 300000 in
include q in
theorem ratio {U : Finset A} (h : ∀ i ∈ U, Q.mate i ∈ U) :
    card (Fix c U) = card (Agree Q c (Equiv.prodComm S S) U) * denominator (left c U) := by
  by_cases d : ∀ i, i ∈ U
  · have e : card (Agree Q c (Equiv.prodComm S S) U) = 1 := card_eq_one_iff.mpr
      ⟨⟨⟨Q,q⟩,fun _ _ => rfl⟩,fun R => Subtype.ext (Subtype.ext
        (Pairing.ext _ _ (fun i => R.property i (d i))))⟩
    have b : card (Fix c U) = 1 := card_eq_one_iff.mpr
      ⟨⟨⟨Equiv.refl _,fun _ => rfl⟩,fun _ _ => rfl⟩,fun R => Subtype.ext (Subtype.ext
        (Equiv.ext (fun i => R.property i (d i))))⟩
    have v (z : S × S) : left c U z = 0 := by
      unfold left
      rw [card_subtype]
      simp [d]
    simp [e,b,denominator,v,cost,diagCost]
  push_neg at d
  obtain ⟨x,u⟩ := d
  have a : Q.mate x ∉ insert x U := by
    intro b
    rcases Finset.mem_insert.mp b with b|b
    · exact Q.free x b
    exact u (Q.back x ▸ h _ b)
  have p : ∀ i ∈ insert (Q.mate x) (insert x U),
      Q.mate i ∈ insert (Q.mate x) (insert x U) := by
    intro i b
    simp only [Finset.mem_insert] at b ⊢
    rcases b with e|e|e
    · exact .inr (.inl (by rw [e,Q.back]))
    · exact .inl (by rw [e])
    exact .inr (.inr (h i e))
  have j : denominator (left c U) =
      denominator (left c (insert (Q.mate x) (insert x U))) * card (Available c U x) := by
    rw [show card (Available c U x) = left c U (c x) from same_card]
    apply denominator_step _ _ _ (reverse_count Q q h (c x))
    · exact fun v => even_count Q q p _ (Prod.ext v.symm v)
    intro z
    rw [step c u,step c a,q,Equiv.prodComm_apply,add_right_comm]
    split_ifs <;> rfl
  rw [agree_number u Q q h,fix_step (c := c) u,fix_step (c := c) a,ratio p,j]
  rw [←mul_assoc (_*_) (denominator _) _,mul_comm _ (card (Available c U x)),mul_assoc]
  exact congrArg₂ Nat.mul same_card (congrArg₂ Nat.mul same_card
    (congrArg₂ Nat.mul same_card rfl))
termination_by card A - U.card
decreasing_by
  have v := Finset.card_le_univ (insert (Q.mate x) (insert x U))
  rw [Finset.card_insert_of_notMem a,Finset.card_insert_of_notMem u] at v ⊢
  omega

include q in
theorem valid_ratio :
    card (Shuffle c) = card (Pairing.Valid c (Equiv.prodComm S S)) * denominator (count c) := by
  have v := ratio Q q (U := ∅) (by simp)
  have e : card (Agree Q c (Equiv.prodComm S S) ∅) =
      card (Pairing.Valid c (Equiv.prodComm S S)) :=
    card_congr ⟨fun i => i.val,fun i => ⟨i,by simp⟩,fun _ => rfl,fun _ => rfl⟩
  have b : card (Fix c ∅) = card (Shuffle c) :=
    card_congr ⟨fun i => i.val,fun i => ⟨i,by simp⟩,fun _ => rfl,fun _ => rfl⟩
  rwa [e,b,vacant] at v

end GaussianWave.Counting.Colored

end

/-! The ordered pair law of the matching seen from a uniform point. -/
noncomputable section
namespace GaussianWave.Counting.Colored
open Fintype Config Config.Enumeration
open scoped Classical
variable {A B S T : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T]

abbrev Matches (f : A → S) (m : S × S → ℕ) :=
  {Q : Pairing A // count (refineBy f (f ∘ Q.mate)) = m}

theorem necessary (f : A → S) (m : S × S → ℕ) (Q : Matches f m) :
    (∀ i, ∑ j, m (i,j) = count f i) ∧ (∀ z, m z = m z.swap) ∧
      (∀ i, Even (m (i,i))) := by
  let c := refineBy f (f ∘ Q.val.mate)
  have q : Q.val.Respects c (Equiv.prodComm S S) :=
    fun i => Prod.ext rfl (congrArg f (Q.val.back i))
  have g : left c ∅ = m := (vacant c).trans Q.property
  rw [← g]
  exact ⟨by rw [vacant];exact row_count f _,reverse_count Q.val q (by simp),
    fun i => even_count Q.val q (by simp) _ rfl⟩

abbrev Split (f : A → S) (m : S × S → ℕ) :=
  Σ w : Words f m, Pairing.Valid (refineBy f w.val) (Equiv.prodComm S S)

def split (f : A → S) (m : S × S → ℕ) : Matches f m ≃ Split f m where
  toFun Q := ⟨⟨f ∘ Q.val.mate,Q.property⟩,Q.val,fun i =>
    Prod.ext rfl (congrArg f (Q.val.back i))⟩
  invFun y := ⟨y.2.val,by
    have e : f ∘ y.2.val.mate = y.1.val :=
      funext fun i => congrArg Prod.fst (y.2.property i)
    rw [e,y.1.property]⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨w,h⟩,⟨Q,q⟩⟩
    have e : f ∘ Q.mate = w := funext fun i => congrArg Prod.fst (q i)
    subst w
    rfl

theorem one_set [LinearOrder S] (f : A → S) (m : S × S → ℕ)
    (u : ∀ i, ∑ j, m (i,j) = count f i) (v : ∀ z, m z = m z.swap)
    (a : ∀ i, Even (m (i,i))) :
    card (Matches f m) * denominator m = ∏ s, (count f s).factorial := by
  have d (w : Words f m) : card (Pairing.Valid (refineBy f w.val) (Equiv.prodComm S S)) *
      denominator m = ∏ z, (m z).factorial := by
    have b : Balanced (refineBy f w.val) (Equiv.prodComm S S) := by
      refine ⟨fun _ => rfl,by rw [w.property];exact v,?_⟩
      rintro ⟨i,j⟩ e
      have l : j = i := congrArg Prod.fst e
      subst j
      rw [w.property]
      exact a i
    have k := valid_ratio _ b.respects
    rw [show card (Shuffle (refineBy f w.val)) = _ from same_card.trans (shuffle_count (refineBy f w.val)),w.property] at k
    exact k.symm
  rw [card_congr (split f m),card_sigma,Finset.sum_mul]
  simp_rw [d]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,words_card f m u]

theorem unrestricted (h : Even (card A)) :
    card (Pairing A) * diagCost (card A) = (card A).factorial := by
  letI : Unique (Unit × Unit) := ⟨⟨((),())⟩,fun _ => Subsingleton.elim ..⟩
  let f : A → Unit := fun _ => ()
  let m : Unit × Unit → ℕ := fun _ => card A
  have d : count f () = card A := by simpa using sum_counts f
  have p (Q : Pairing A) : count (refineBy f (f ∘ Q.mate)) = m := by
    funext z
    have e := sum_counts (refineBy f (f ∘ Q.mate))
    rw [Fintype.sum_unique] at e
    rw [Subsingleton.elim z (default : Unit × Unit)]
    exact e
  have a := one_set f m (by simp [m,d]) (fun _ => rfl) (fun _ => h)
  have e : card (Matches f m) = card (Pairing A) :=
    card_congr ⟨fun i => i.val,fun Q => ⟨Q,p Q⟩,fun _ => rfl,fun _ => rfl⟩
  rw [e,denominator,Fintype.prod_unique,Fintype.prod_unique] at a
  simpa [m,cost,d] using a

theorem double_factorial (h : Even (card A)) (u : 0 < card A) :
    card (Pairing A) = (card A - 1).doubleFactorial := by
  have d : diagCost (card A) = (card A).doubleFactorial := by
    unfold diagCost
    rw [← Nat.doubleFactorial_two_mul,Nat.two_mul_div_two_of_even h]
  have a := unrestricted h
  rw [d] at a
  apply Nat.eq_of_mul_eq_mul_right (Nat.doubleFactorial_pos (card A))
  rw [a,mul_comm]
  have b := Nat.factorial_eq_mul_doubleFactorial (card A - 1)
  rwa [Nat.sub_add_cancel u] at b

end GaussianWave.Counting.Colored

end

/-! A factorial-product bound uniform over all histograms, including
boundary points of the simplex. Logarithms are natural. -/
noncomputable section
namespace GaussianWave.Counting.Colored
open Fintype Config Config.Enumeration
open scoped Classical
variable {A B S T : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T]

open Real

def profile (n : S → ℕ) (M : ℕ) (s : S) := (n s : ℝ) / M

def product (n : S → ℕ) := ∏ s, (n s).factorial

def center (n : S → ℕ) (M : ℕ) := mainTerm M - M * H (profile n M)

theorem product_pos (n : S → ℕ) : 0 < product n :=
  Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

theorem center_eq (n : S → ℕ) {M : ℕ} (h : ∑ s, n s = M) :
    center n M = ∑ s, mainTerm (n s) := by
  have b (s : S) : M * (profile n M s * log (profile n M s)) =
      (n s : ℝ) * log (n s) - (n s : ℝ) * log M := by
    by_cases q : n s = 0
    · simp [profile,q]
    have j : n s ≤ M := h ▸ Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)
    have p : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (Nat.pos_of_ne_zero q) j).ne'
    rw [profile,Real.log_div (by exact_mod_cast q) p,← mul_assoc,mul_div_cancel₀ _ p]
    ring
  unfold center H
  rw [mul_neg,Finset.mul_sum]
  simp_rw [b]
  simp only [mainTerm,Finset.sum_sub_distrib,← Finset.sum_mul,← Nat.cast_sum,h]
  ring

theorem product_bounds (n : S → ℕ) {M : ℕ} (h : ∑ s, n s = M) :
    center n M ≤ log (product n) ∧
    log (product n) ≤ center n M + card S * err M := by
  rw [center_eq n h,product,Nat.cast_prod,Real.log_prod]
  · refine ⟨Finset.sum_le_sum fun _ _ => fac_lower _,?_⟩
    have a (s : S) : n s ≤ M := h ▸ Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)
    have u := Finset.sum_le_sum (s := Finset.univ) (fun s _ => fac_upper (a s))
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using u
  · exact fun _ _ => by exact_mod_cast (Nat.factorial_pos _).ne'

theorem product_log {p q : ℕ} (h : 0 < p * q) :
    log ((p*q : ℕ) : ℝ) = log p + log q := by
  rw [Nat.cast_mul,Real.log_mul]
  · exact_mod_cast (Nat.pos_of_mul_pos_right h).ne'
  · exact_mod_cast (Nat.pos_of_mul_pos_left h).ne'

theorem ratio_log {p q : ℕ} (u : 0 < p) (v : 0 < q) :
    log ((p:ℝ) / q) = log p - log q :=
  Real.log_div (by exact_mod_cast u.ne') (by exact_mod_cast v.ne')

theorem sum_table (f : A → S) (m : S × T → ℕ)
    (u : ∀ s, ∑ t, m (s,t) = count f s) : ∑ z, m z = card A := by
  rw [Fintype.sum_prod_type]
  simp_rw [u]
  exact sum_counts f

theorem bipartite_log (f : A → S) (g : B → T) (m : S × T → ℕ)
    (u : ∀ s, ∑ t, m (s,t) = count f s) (v : ∀ t, ∑ s, m (s,t) = count g t) :
    |log ((card (Bipartite f g m) : ℝ) / (card A).factorial) -
      card A * (H (profile m (card A)) - H (profile (count f) (card A)) -
        H (profile (count g) (card A)))| ≤
      ((card S : ℝ) + card T + card (S × T) + 1) * err (card A) := by
  have d := sum_table _ _ u
  have l : ∑ t, count g t = card A := by
    rw [← d,Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [v]
  have a := product_bounds _ d
  have b := product_bounds _ (sum_counts f)
  have c := product_bounds _ l
  have e : card (Bipartite f g m) * product m = product (count f) * product (count g) :=
    bipartite f g m u v
  have t := Nat.mul_pos (product_pos (count f)) (product_pos (count g))
  have w := e.symm ▸ t
  have r := congrArg (fun n : ℕ => log n) e
  dsimp only at r
  rw [product_log (p := card (Bipartite f g m)) (by rw [e];exact t),product_log t] at r
  rw [ratio_log (Nat.pos_of_mul_pos_right w) (Nat.factorial_pos _)]
  unfold center at a b c
  have h := err_nonneg (card A)
  have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (card S)) h
  have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (card T)) h
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (card (S × T))) h
  rw [abs_le]
  constructor <;> linarith [fac_lower (card A),fac_upper (le_refl (card A))]

end GaussianWave.Counting.Colored

end

/-! Entropic estimate for a uniform, fixed-point-free involution. The two
orientations of an off-diagonal pair are averaged in the logarithm. -/
noncomputable section
namespace GaussianWave.Counting.Colored
open Fintype Config Config.Enumeration
open scoped Classical
variable {A B S T : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T]

open Real

theorem diag_pos (n : ℕ) : 0 < diagCost n :=
  Nat.mul_pos (by positivity) (Nat.factorial_pos _)

theorem diag_bounds {n M : ℕ} (e : Even n) (p : n ≤ M) :
    mainTerm n ≤ 2 * log (diagCost n) ∧
      2 * log (diagCost n) ≤ mainTerm n + 2 * err M := by
  obtain ⟨k,rfl⟩ := e
  have u : diagCost (k + k) = 2 ^ k * k.factorial := by
    unfold diagCost
    rw [show (k+k)/2 = k by omega]
  have b : mainTerm (k+k) = 2 * (k * log 2 + mainTerm k) := by
    by_cases t : k = 0
    · simp [mainTerm,t]
    unfold mainTerm
    rw [Nat.cast_add,←two_mul,Real.log_mul (by norm_num) (by exact_mod_cast t)]
    ring
  rw [b,u,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity)
    (by exact_mod_cast (Nat.factorial_pos k).ne'),Real.log_pow]
  constructor <;> linarith [fac_lower k,fac_upper (show k ≤ M by omega)]

variable [LinearOrder S]
omit [Fintype S] in
theorem cost_pos (z : S × S) (n : ℕ) : 0 < cost z n := by
  unfold cost
  split_ifs
  · exact Nat.factorial_pos _
  · exact diag_pos _
  · exact Nat.zero_lt_one

theorem denominator_pos (m : S × S → ℕ) : 0 < denominator m :=
  Finset.prod_pos fun _ _ => cost_pos _ _

omit [Fintype S] in
theorem sym_bounds (z : S × S) {n M : ℕ} (h : z.1 = z.2 → Even n) (p : n ≤ M) :
    mainTerm n ≤ log (cost z n) + log (cost z.swap n) ∧
      log (cost z n) + log (cost z.swap n) ≤ mainTerm n + 2 * err M := by
  rcases z with ⟨i,j⟩
  rcases lt_trichotomy i j with r|r|r
  · simp [cost,r,not_lt.mpr r.le,r.ne.symm]
    exact ⟨fac_lower _,(fac_upper p).trans (by linarith [err_nonneg M])⟩
  · subst j
    simpa [cost,two_mul] using diag_bounds (h rfl) p
  · simp [cost,r,not_lt.mpr r.le,r.ne.symm]
    exact ⟨fac_lower _,(fac_upper p).trans (by linarith [err_nonneg M])⟩

theorem denominator_bounds (m : S × S → ℕ) {M : ℕ} (u : ∑ z, m z = M)
    (v : ∀ z, m z = m z.swap) (a : ∀ i, Even (m (i,i))) :
    center m M ≤ 2 * log (denominator m) ∧
    2 * log (denominator m) ≤ center m M + 2 * card (S × S) * err M := by
  let g := fun z => log (cost z (m z))
  have p : log (denominator m) = ∑ z, g z := by
    rw [denominator,Nat.cast_prod,Real.log_prod]
    · exact fun _ _ => by exact_mod_cast (cost_pos _ _).ne'
  have d : 2 * log (denominator m) = ∑ z, (g z + g z.swap) := by
    rw [two_mul,p,Finset.sum_add_distrib]
    exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.prodComm S S) g).symm
  have b (z : S × S) : mainTerm (m z) ≤ g z + g z.swap ∧
      g z + g z.swap ≤ mainTerm (m z) + 2 * err M := by
    unfold g
    rw [← v z]
    apply sym_bounds
    · rcases z with ⟨i,j⟩
      intro q
      change i = j at q
      subst j
      exact a i
    · exact u ▸ Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
  rw [center_eq m u,d]
  refine ⟨Finset.sum_le_sum fun z _ => (b z).1,?_⟩
  have k := Finset.sum_le_sum (s := Finset.univ) (fun z _ => (b z).2)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at k
  rw [Finset.sum_add_distrib]
  linarith

theorem one_set_log (f : A → S) (m : S × S → ℕ)
    (u : ∀ i, ∑ j, m (i,j) = count f i) (v : ∀ z, m z = m z.swap)
    (a : ∀ i, Even (m (i,i))) (h : Even (card A)) (p : 0 < card A) :
    |log ((card (Matches f m) : ℝ) / (card A - 1).doubleFactorial) -
      card A * (H (profile m (card A)) / 2 - H (profile (count f) (card A)))| ≤
      ((card S : ℝ) + card (S × S) + 2) * err (card A) := by
  have q := product_bounds _ (sum_counts f)
  have s := denominator_bounds m (sum_table _ _ u) v a
  have j := diag_bounds h (le_refl _)
  have l : card (Matches f m) * denominator m = product (count f) := one_set f m u v a
  have r := congrArg (fun n : ℕ => log n) l
  have w := congrArg (fun n : ℕ => log n) (unrestricted h)
  have e : 0 < card (Matches f m) * denominator m := l.symm ▸ product_pos _
  have t : 0 < card (Pairing A) * diagCost (card A) := (unrestricted h).symm ▸ Nat.factorial_pos _
  dsimp only at r w
  rw [product_log e] at r
  rw [product_log t] at w
  rw [←double_factorial h p,ratio_log (Nat.pos_of_mul_pos_right e) (Nat.pos_of_mul_pos_right t)]
  have b := err_nonneg (card A)
  have b₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (card S)) b
  have b₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (card (S × S))) b
  unfold center at q s
  rw [abs_le]
  constructor <;> linarith [fac_lower (card A),fac_upper (le_refl (card A))]

end GaussianWave.Counting.Colored

end
