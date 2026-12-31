import GaussianWave.SimpleModel

/-! Comparing the number of valid configurations with the square root
of the number of color-preserving permutations. -/
noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

namespace Config
variable {A C : Type} [Fintype A] {c : A → C}

namespace Enumeration

omit [Fintype A] in
theorem fiber_card {J T : Type} [Fintype J] [Fintype T] (f : J → T) (b : ℕ)
    (h : ∀ i, card {j // f j = i} = b) : card J = card T * b := by
  rw [← card_congr (Equiv.sigmaFiberEquiv f),card_sigma]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]

abbrev Fix (c : A → C) (S : Finset A) := {g : Shuffle c // ∀ i ∈ S, g.val i = i}
variable {S : Finset A} {x : A} (u : x ∉ S)

def atSlot (u : x ∉ S) (g : Fix c S) : Available c S x :=
  ⟨g.val.val x,fun h => u ((g.val.val.injective (g.property _ h)) ▸ h),
    (g.val.property _).symm⟩

theorem fix_number (c : A → C) (u : x ∉ S) :
    card (Fix c S) = card (Available c S x) * card (Fix c (insert x S)) := by
  apply fiber_card (atSlot u)
  intro y
  let τ := trans c y.property.2
  have v (g : Shuffle c) : ∀ i ∈ S, g.val i = i → (τ g).val i = i := by
    intro i h a
    change Equiv.swap x y.val (g.val i) = _
    rw [a,Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem h u)
      (ne_of_mem_of_not_mem h y.property.1)]
  have b (g : Shuffle c) : τ (τ g) = g := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact Equiv.swap_apply_self _ _ _
  let f : {g : Fix c S // atSlot u g = y} → Fix c (insert x S) :=
    fun g => ⟨τ g.val.val,fun i h => by
      rcases Finset.mem_insert.mp h with rfl|r
      · have t : g.val.val.val i = y.val := congrArg Subtype.val g.property
        change Equiv.swap i y.val (g.val.val.val i) = _
        rw [t,Equiv.swap_apply_right]
      exact v _ i r (g.val.property i r)⟩
  let k : Fix c (insert x S) → {g : Fix c S // atSlot u g = y} :=
    fun g => ⟨⟨τ g.val,fun i h => v _ i h (g.property _ (Finset.mem_insert_of_mem h))⟩,by
      apply Subtype.ext
      change Equiv.swap x y.val (g.val.val x) = _
      rw [g.property _ (Finset.mem_insert_self ..),Equiv.swap_apply_left]⟩
  exact same_card.trans (card_congr (show _ ≃ _ from
    ⟨f,k,fun g => Subtype.ext (Subtype.ext (b _)),fun g => Subtype.ext (b _)⟩))

variable {rev : Equiv.Perm C} (Q : Pairing A)
abbrev Agree (c : A → C) (rev : Equiv.Perm C) (S : Finset A) :=
  {R : Pairing.Valid c rev // ∀ i ∈ S, R.val.mate i = Q.mate i}

variable (q : Q.Respects c rev) (h : ∀ i ∈ S, Q.mate i ∈ S)

omit [Fintype A] in
include q h u in
theorem available_mate (R : Agree Q c rev S) :
    R.val.val.mate x ∉ insert x S ∧ c (Q.mate x) = c (R.val.val.mate x) := by
  constructor
  · intro v
    rcases Finset.mem_insert.mp v with e|e
    · exact R.val.val.free x e
    have r := R.property _ e
    rw [R.val.val.back] at r
    exact u (r.symm ▸ h _ e)
  · rw [q x,R.val.property x]

def mateSlot (q : Q.Respects c rev) (h : ∀ i ∈ S, Q.mate i ∈ S) (u : x ∉ S)
    (R : Agree Q c rev S) : Available c (insert x S) (Q.mate x) :=
  ⟨_,available_mate u Q q h R⟩

omit [Fintype A] in
theorem switch_twice (R : Pairing A) (y z : A) :
    (R.shifted (Equiv.swap y z)).shifted (Equiv.swap y z) = R := by
  apply Pairing.ext
  intro i
  simp [Pairing.shifted]

include q h u
theorem agree_number :
    card (Agree Q c rev S) =
      card (Available c (insert x S) (Q.mate x)) *
        card (Agree Q c rev (insert (Q.mate x) (insert x S))) := by
  apply fiber_card (mateSlot Q q h u)
  intro y
  have b : Q.mate x ∉ S := by
    intro t
    exact u (Q.back x ▸ h _ t)
  have j : y.val ∉ S := fun t => y.property.1 (Finset.mem_insert_of_mem t)
  have d : x ≠ y.val := fun t => y.property.1 (t ▸ Finset.mem_insert_self ..)
  let σ := Equiv.swap (Q.mate x) y.val
  let τ : Pairing.Valid c rev → Pairing.Valid c rev :=
    fun R => ⟨R.val.shifted σ,R.val.shifted_respects R.property (swapPoint c y.property.2)⟩
  have k (R : Pairing.Valid c rev) : τ (τ R) = R :=
    Subtype.ext (switch_twice _ _ _)
  have w (R : Pairing.Valid c rev) (i : A) (a : i ∈ S) (z : R.val.mate i = Q.mate i) :
      (τ R).val.mate i = Q.mate i := by
    change σ (R.val.mate (σ.symm i)) = _
    rw [show σ.symm i = i from (by unfold σ;rw [Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem a b) (ne_of_mem_of_not_mem a j)]),z]
    exact Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem (h i a) b)
      (ne_of_mem_of_not_mem (h i a) j)
  have atX (R : Pairing.Valid c rev) : (τ R).val.mate x = σ (R.val.mate x) := by
    change σ (R.val.mate (σ.symm x)) = _
    simp only [σ,Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne (Q.free x).symm d]
  let f : {g : Agree Q c rev S // mateSlot Q q h u g = y} →
      Agree Q c rev (insert (Q.mate x) (insert x S)) := fun g => ⟨τ g.val.val,by
    have z : g.val.val.val.mate x = y.val := congrArg Subtype.val g.property
    have r : (τ g.val.val).val.mate x = Q.mate x := by rw [atX,z];exact Equiv.swap_apply_right ..
    intro i a
    rcases Finset.mem_insert.mp a with a | a
    · subst i
      exact (congrArg (τ g.val.val).val.mate r.symm).trans
        (((τ g.val.val).val.back x).trans (Q.back x).symm)
    rcases Finset.mem_insert.mp a with a|a
    · exact a.symm ▸ r
    exact w _ i a (g.val.property i a)⟩
  let l : Agree Q c rev (insert (Q.mate x) (insert x S)) →
      {g : Agree Q c rev S // mateSlot Q q h u g = y} := fun g =>
    ⟨⟨τ g.val,fun i a => w _ i a (g.property i
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem a)))⟩,by
      apply Subtype.ext
      change (τ g.val).val.mate x = _
      rw [atX,g.property x (by simp)]
      exact Equiv.swap_apply_left ..⟩
  exact same_card.trans (card_congr (show _ ≃ _ from
    ⟨f,l,fun g => Subtype.ext (Subtype.ext (k _)),fun g => Subtype.ext (k _)⟩))

end Enumeration
end Config
end GaussianWave
end

/-! Sharp pairing counts for free color reversal, and an upper bound
valid also for self-reversing blocks. -/
noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

namespace Config
variable {A C : Type} [Fintype A] {c : A → C}

namespace Enumeration
variable {S : Finset A} {x : A} {rev : Equiv.Perm C} (Q : Pairing A)
  (q : Q.Respects c rev) (h : ∀ i ∈ S, Q.mate i ∈ S)

include q h
theorem slots_le (x : A) :
    card (Available c (insert x S) (Q.mate x)) ≤ card (Available c S x) ∧
    ((∀ i, rev i ≠ i) → card (Available c (insert x S) (Q.mate x)) = card (Available c S x)) := by
  let f : Available c (insert x S) (Q.mate x) → Available c S x := fun y =>
    ⟨Q.mate y.val,fun a => y.property.1 (Finset.mem_insert_of_mem (Q.back y.val ▸ h _ a)),by
      rw [q,←y.property.2,←q,Q.back]⟩
  have e : Function.Injective f := fun _ _ r => Subtype.ext (Q.back.injective (congrArg Subtype.val r))
  refine ⟨card_le_of_injective f e,fun u => card_congr (Equiv.ofBijective f ⟨e,?_⟩)⟩
  intro y
  have v : Q.mate y.val ∉ insert x S := by
    intro b
    rcases Finset.mem_insert.mp b with b|b
    · exact u (c y.val) (by rw [← q,b];exact y.property.2)
    exact y.property.1 (Q.back y.val ▸ h _ b)
  exact ⟨⟨Q.mate y.val,v,by rw [q,q];exact congrArg rev y.property.2⟩,Subtype.ext (Q.back y.val)⟩

omit h in
theorem extension_card {S : Finset A} (h : ∀ i ∈ S, Q.mate i ∈ S) :
    card (Agree Q c rev S) ^ 2 ≤ card (Fix c S) ∧
    ((∀ i, rev i ≠ i) → card (Agree Q c rev S) ^ 2 = card (Fix c S)) := by
  by_cases t : ∀ i, i ∈ S
  · have e : card (Agree Q c rev S) = 1 := card_eq_one_iff.mpr
      ⟨⟨⟨Q,q⟩,fun _ _ => rfl⟩,fun R => Subtype.ext (Subtype.ext
        (Pairing.ext _ _ (fun i => R.property i (t i))))⟩
    have b : card (Fix c S) = 1 := card_eq_one_iff.mpr
      ⟨⟨⟨Equiv.refl _,fun _ => rfl⟩,fun _ _ => rfl⟩,fun R => Subtype.ext (Subtype.ext
        (Equiv.ext (fun i => R.property i (t i))))⟩
    simp [e,b]
  push_neg at t
  obtain ⟨x,u⟩ := t
  have a : Q.mate x ∉ insert x S := by
    intro b
    rcases Finset.mem_insert.mp b with b|b
    · exact Q.free x b
    exact u (Q.back x ▸ h _ b)
  have p : ∀ i ∈ insert (Q.mate x) (insert x S), Q.mate i ∈ insert (Q.mate x) (insert x S) := by
    intro i b
    simp only [Finset.mem_insert] at b ⊢
    rcases b with e|e|e
    · exact .inr (.inl (by rw [e,Q.back]))
    · exact .inl (by rw [e])
    exact .inr (.inr (h i e))
  obtain ⟨m,l⟩ := extension_card p
  obtain ⟨r,j⟩ := slots_le Q q h x
  rw [agree_number u Q q h,fix_number c u,fix_number c a,mul_pow,sq,mul_assoc]
  exact ⟨Nat.mul_le_mul r (Nat.mul_le_mul_left _ m),fun z => by rw [j z,l z]⟩
termination_by card A - S.card
decreasing_by
  have v := Finset.card_le_univ (insert (Q.mate x) (insert x S))
  rw [Finset.card_insert_of_notMem a,Finset.card_insert_of_notMem u] at v ⊢
  omega

omit h in
theorem valid_card :
    card (Pairing.Valid c rev) ^ 2 ≤ card (Shuffle c) ∧
    ((∀ i, rev i ≠ i) → card (Pairing.Valid c rev) ^ 2 = card (Shuffle c)) := by
  have v := extension_card Q q (S := ∅) (by simp)
  have e : card (Agree Q c rev ∅) = card (Pairing.Valid c rev) :=
    card_congr ⟨fun i => i.val,fun i => ⟨i,by simp⟩,fun _ => rfl,fun _ => rfl⟩
  have b : card (Fix c ∅) = card (Shuffle c) :=
    card_congr ⟨fun i => i.val,fun i => ⟨i,by simp⟩,fun _ => rfl,fun _ => rfl⟩
  rwa [e,b] at v

end Enumeration
end Config
end GaussianWave
end

/-! Pairwise averaging proof of the permanent inequality on
square roots of substochastic rows. -/
noncomputable section
namespace GaussianWave.Permanent
open Filter Fintype Real Set
open scoped Classical
variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Table (J : Type) := J → J → ℝ
def Feasible (M : Table J) := (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j ≤ 1
def avg (M : Table J) (a b : J) : Table J :=
  fun i j => if j = a ∨ j = b then (M i a + M i b)/2 else M i j

def term (M : Table J) (σ : Equiv.Perm J) := ∏ j, √(M (σ j) j)
def per (M : Table J) := ∑ σ, term M σ
def loss (M : Table J) := ∑ i, ∑ j, (M i j)^2

variable {a b : J} {M : Table J}
theorem split_sum (h : a ≠ b) (f : J → ℝ) :
    ∑ j, f j = f a + f b + ∑ j ∈ (Finset.univ.erase a).erase b, f j := by
  have w : b ∈ Finset.univ.erase a := by simp [h.symm]
  rw [add_assoc,Finset.add_sum_erase _ _ w,Finset.add_sum_erase _ _ (Finset.mem_univ a)]

theorem split_prod (h : a ≠ b) (f : J → ℝ) :
    ∏ j, f j = f a * f b * ∏ j ∈ (Finset.univ.erase a).erase b, f j := by
  have w : b ∈ Finset.univ.erase a := by simp [h.symm]
  rw [mul_assoc,Finset.mul_prod_erase _ _ w,Finset.mul_prod_erase _ _ (Finset.mem_univ a)]

theorem elsewhere (M : Table J) (i : J) {j : J}
    (h : j ∈ (Finset.univ.erase a).erase b) :
    avg M a b i j = M i j := by
  simp only [Finset.mem_erase] at h
  simp [avg,h.1,h.2.1]

theorem feasible_avg (m : Feasible M) (h : a ≠ b) : Feasible (avg M a b) := by
  constructor
  · intro i j
    unfold avg
    split
    · exact div_nonneg (add_nonneg (m.1 i a) (m.1 i b)) (by norm_num)
    exact m.1 i j
  intro i
  refine le_trans (le_of_eq ?_) (m.2 i)
  rw [split_sum h,split_sum h (M i)]
  apply congrArg₂ (· + ·)
  · simp [avg]
  exact Finset.sum_congr rfl (fun _ u => elsewhere M i u)

theorem loss_row (M : Table J) (i : J) (h : a ≠ b) :
    (∑ j, (avg M a b i j)^2) = ∑ j, (M i j)^2 - (M i a - M i b)^2/2 := by
  rw [split_sum h,split_sum h (fun j => (M i j)^2)]
  have q : (∑ j ∈ (Finset.univ.erase a).erase b, (avg M a b i j)^2) =
      ∑ j ∈ (Finset.univ.erase a).erase b, (M i j)^2 :=
    Finset.sum_congr rfl (fun _ u => congrArg (· ^ 2) (elsewhere M i u))
  rw [q]
  simp [avg]
  ring

theorem strict_loss {i : J} (t : M i a ≠ M i b) : loss (avg M a b) < loss M := by
  have h : a ≠ b := fun e => t (e ▸ rfl)
  apply Finset.sum_lt_sum
  · intro k _
    rw [loss_row _ _ h]
    exact sub_le_self _ (by positivity)
  exact ⟨i,Finset.mem_univ _,by rw [loss_row _ _ h];exact sub_lt_self _ (half_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr t)))⟩

theorem sqrt_pair {x y z w : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ z) (d : 0 ≤ w) :
    √x * √w + √z * √y ≤ 2 * (√((x+y)/2) * √((z+w)/2)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt a,sq_sqrt b,sq_sqrt c,sq_sqrt d,
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have h := sq_nonneg (√x*√z - √y*√w)
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt a,sq_sqrt b,sq_sqrt c,sq_sqrt d] at h
  linarith

def twist (a b : J) : Equiv.Perm (Equiv.Perm J) where
  toFun σ := (Equiv.swap a b).trans σ
  invFun σ := (Equiv.swap a b).trans σ
  left_inv σ := by ext; simp
  right_inv σ := by ext; simp

theorem term_avg (m : Feasible M) (h : a ≠ b) (σ : Equiv.Perm J) :
    term M σ + term M (twist a b σ) ≤ 2 * term (avg M a b) σ := by
  unfold term
  rw [split_prod h,split_prod h (fun j => √(M ((twist a b σ) j) j)),
    split_prod h (fun j => √(avg M a b (σ j) j))]
  let U := (Finset.univ.erase a).erase b
  have p : (∏ j ∈ U, √(M ((twist a b σ) j) j)) = ∏ j ∈ U, √(M (σ j) j) := by
    apply Finset.prod_congr rfl
    intro j u
    simp only [U,Finset.mem_erase] at u
    simp [twist,Equiv.swap_apply_of_ne_of_ne u.2.1 u.1]
  have q : (∏ j ∈ U, √(avg M a b (σ j) j)) = ∏ j ∈ U, √(M (σ j) j) :=
    Finset.prod_congr rfl fun _ u => congrArg Real.sqrt (elsewhere M _ u)
  rw [p,q,←add_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => sqrt_nonneg _)
  simpa [twist,avg] using sqrt_pair (m.1 (σ a) a) (m.1 (σ a) b) (m.1 (σ b) a) (m.1 (σ b) b)

theorem per_avg (m : Feasible M) (h : a ≠ b) : per M ≤ per (avg M a b) := by
  have u := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => term_avg m h σ)
  rw [Finset.sum_add_distrib,Equiv.sum_comp (twist a b) (term M),← Finset.mul_sum] at u
  unfold per
  linarith

end GaussianWave.Permanent
end

/-! The sharp Carlen–Lieb–Loss bound needed for empirical permutations. -/
noncomputable section
namespace GaussianWave.Permanent
open Filter Fintype Real Set
open scoped Classical
variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem feasible_compact : IsCompact {M : Table J | Feasible M} := by
  have t : IsClosed {M : Table J | Feasible M} := by
    simp only [Feasible,Set.setOf_and,Set.setOf_forall]
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)).inter (isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const)
  refine (isCompact_Icc (a := (0 : Table J)) (b := fun _ _ => 1)).of_isClosed_subset t ?_
  intro M h
  change Feasible M at h
  exact ⟨h.1,fun i j => le_trans
    (Finset.single_le_sum (f := M i) (fun _ _ => h.1 i _) (Finset.mem_univ j)) (h.2 i)⟩

theorem per_continuous : Continuous (per : Table J → ℝ) := by
  unfold per term
  fun_prop

omit [DecidableEq J] in
theorem loss_continuous : Continuous (loss : Table J → ℝ) := by
  unfold loss
  fun_prop

theorem extremal (M : Table J) (m : Feasible M) :
    ∃ N : Table J, Feasible N ∧ per M ≤ per N ∧ ∀ i a b, N i a = N i b := by
  obtain ⟨A,u,h⟩ := feasible_compact.exists_isMaxOn ⟨M,m⟩ per_continuous.continuousOn
  let K := {N : Table J | Feasible N} ∩ {N | per A ≤ per N}
  have k : IsCompact K := feasible_compact.inter_right
    (isClosed_le continuous_const per_continuous)
  obtain ⟨N,v,q⟩ := k.exists_isMinOn ⟨A,u,le_refl (per A)⟩ loss_continuous.continuousOn
  change Feasible N ∧ per A ≤ per N at v
  refine ⟨N,v.1,(h m).trans v.2,fun i a b => ?_⟩
  by_contra t
  have w : a ≠ b := fun e => t (e ▸ rfl)
  have z : avg N a b ∈ K :=
    ⟨feasible_avg v.1 w,le_trans v.2 (per_avg v.1 w)⟩
  exact (strict_loss t).not_ge (q z)

/-- This uses columns for the permuted output. Each row has mass at most
one. The empty permanent is included. -/
theorem carlen_lieb_loss (M : Table J) (m : Feasible M) :
    per M ≤ (card (Equiv.Perm J) : ℝ) * (√(1 / (card J:ℝ))) ^ card J := by
  obtain ⟨N,u,v,h⟩ := extremal M m
  have q (i j : J) : N i j ≤ 1 / (card J : ℝ) := by
    haveI : Nonempty J := ⟨i⟩
    apply (le_div_iff₀' (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    have t := u.2 i
    simp_rw [fun k => h i k j] at t
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using t
  refine v.trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm J, ∏ _ : J, √(1/(card J : ℝ)) :=
      Finset.sum_le_sum fun _ _ => Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _)
        (fun _ _ => Real.sqrt_le_sqrt (q _ _))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.prod_const,Finset.card_univ]

end GaussianWave.Permanent
end

/-! A multigraph is specified by pairing the directed edge slots of
the base. A loop uses two distinct slots. All fibers have equal order. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Config.Numbering
namespace Types

abbrev Dart (B : Types I) := Σ i, Σ j, Fin (B.degTo i j)

structure Base (B : Types I) where
  edge : Pairing B.Dart
  reverse : ∀ a, (edge.mate a).1 = a.2.1

namespace Base
variable (R : B.Base)
def rev : Equiv.Perm B.Dart :=
  ⟨R.edge.mate,R.edge.mate,R.edge.back,R.edge.back⟩

theorem rev_free (d : B.Dart) : R.rev d ≠ d := R.edge.free d
theorem reverse_dest (d : B.Dart) : (R.rev d).2.1 = d.1 :=
  (R.reverse (R.rev d)).symm.trans (congrArg Sigma.fst (R.edge.back d))

end Base

namespace Parts
variable (P : B.Parts)

def mark (p : P.Port) : B.Dart := ⟨p.1.1,p.2⟩
def equalFibers : Prop := ∀ i j, P.n i = P.n j

def slotsAt (d : B.Dart) : Fin (P.n d.1) ≃ {p // P.mark p = d} where
  toFun k := ⟨⟨⟨d.1,k⟩,d.2⟩,rfl⟩
  invFun p := Fin.cast (congrArg (fun z => P.n z.1) p.property) p.val.1.2
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨⟨⟨i,x⟩,b⟩,rfl⟩ := p
    rfl

theorem mark_count (d : B.Dart) : Counting.count P.mark d = P.n d.1 :=
  same_card.trans ((card_congr (P.slotsAt d)).symm.trans (card_fin _))

variable (R : B.Base)
theorem marks_balanced (u : P.equalFibers) : Balanced P.mark R.rev := by
  refine ⟨R.edge.back,fun d => ?_,fun d h => (R.rev_free d h).elim⟩
  rw [P.mark_count,P.mark_count]
  exact u _ _

abbrev Lifted := Pairing.Valid P.mark R.rev
abbrev Unmarked := Pairing.Valid P.color (Equiv.prodComm I I)

theorem forget_respects {Q : Pairing P.Port} (a : Q.Respects P.mark R.rev) :
    Q.Respects P.color (Equiv.prodComm I I) := fun p =>
  Prod.ext ((congrArg Sigma.fst (a p)).trans (R.reverse _))
    ((congrArg (fun d : B.Dart => d.2.1) (a p)).trans (R.reverse_dest _))

def forget (Q : P.Lifted R) : P.Unmarked := ⟨Q.val,P.forget_respects R Q.property⟩

theorem forget_inj : Function.Injective (P.forget R) :=
  fun _ _ v => Subtype.ext (congrArg (fun Q : P.Unmarked => Q.val) v)

theorem unmarked_pos : 0 < card P.Unmarked := card_pos_iff.mpr ⟨P.template,P.balanced.respects⟩

variable (u : P.equalFibers)
include u
theorem marked_pos : 0 < card (P.Lifted R) := card_pos_iff.mpr
  ⟨(P.marks_balanced R u).pairing,(P.marks_balanced R u).respects⟩

theorem marked_number : card (P.Lifted R) ^ 2 = card (Shuffle P.mark) :=
  (Config.Enumeration.valid_card _ (P.marks_balanced R u).respects).2 R.rev_free

omit u in
theorem unmarked_number : card P.Unmarked ^ 2 ≤ card (Shuffle P.color) :=
  (Config.Enumeration.valid_card _ P.balanced.respects).1

theorem lifted_count (i : I) :
    card (P.Lifted R) = (P.n i).factorial ^ card R.edge.Side := by
  apply Nat.pow_left_injective (n := 2) (by decide)
  dsimp only
  rw [P.marked_number R u,shuffle_count]
  simp_rw [P.mark_count,fun d : B.Dart => u d.1 i]
  rw [Finset.prod_const,Finset.card_univ,← card_congr R.edge.layout,
    card_prod,card_bool,pow_mul]

end Parts
end Types
end GaussianWave
end

/-! The independent matching sampler is equivalent to uniform sampling
of a pairing of marked ports. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Config.Numbering
namespace Types

namespace Parts
variable (P : B.Parts)
variable (R : B.Base) (u : P.equalFibers)

def matchPort (Q : P.Lifted R) (d : B.Dart) :
    {p // P.mark p = d} ≃ {p // P.mark p = R.rev d} where
  toFun p := ⟨Q.val.mate p.val,(Q.property p.val).trans (congrArg R.rev p.property)⟩
  invFun p := ⟨Q.val.mate p.val,(Q.property p.val).trans
    ((congrArg R.rev p.property).trans (R.edge.back d))⟩
  left_inv _ := Subtype.ext (Q.val.back _)
  right_inv _ := Subtype.ext (Q.val.back _)

def indexedSlot (i : I) (d : B.Dart) : Fin (P.n i) ≃ {p // P.mark p = d} :=
  (finCongr (u i d.1)).trans (P.slotsAt d)

def edgePerm (i : I) (Q : P.Lifted R) (e : R.edge.Side) : Equiv.Perm (Fin (P.n i)) :=
  let d := R.edge.layout (e,true)
  (P.indexedSlot u i d).trans ((P.matchPort R Q d).trans
    (P.indexedSlot u i (R.rev d)).symm)

include u
theorem matching_injective (i : I) : Function.Injective (P.edgePerm R u i) := by
  intro Q H t
  have h (e : R.edge.Side) (p : P.Port) (v : P.mark p = R.edge.layout (e,true)) :
      Q.val.mate p = H.val.mate p := by
    let d := R.edge.layout (e,true)
    let z : {p // P.mark p = d} := ⟨p,v⟩
    have w := DFunLike.congr_fun (congrFun t e) ((P.indexedSlot u i d).symm z)
    have o := (P.indexedSlot u i (R.rev d)).symm.injective w
    simp only [d,Equiv.apply_symm_apply] at o
    exact congrArg Subtype.val o
  apply Subtype.ext
  apply Pairing.ext
  intro p
  obtain ⟨⟨e,b⟩,v⟩ := R.edge.layout.surjective (P.mark p)
  cases b
  · have a : P.mark (Q.val.mate p) = R.edge.layout (e,true) := by
      rw [Q.property,← v]
      exact R.edge.flip e false
    have q := h e _ a
    rw [Q.val.back] at q
    exact H.val.back.injective (q.symm.trans (H.val.back p).symm)
  exact h e p v.symm

def matchings (i : I) : P.Lifted R ≃ (R.edge.Side → Equiv.Perm (Fin (P.n i))) :=
  Equiv.ofBijective (P.edgePerm R u i)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨P.matching_injective R u i,by rw [P.lifted_count R u i,card_fun,card_perm,card_fin]⟩)

theorem matching_rule (i : I) (f : R.edge.Side → Equiv.Perm (Fin (P.n i)))
    (e : R.edge.Side) (k : Fin (P.n i)) :
    ((P.matchings R u i).symm f).val.mate
        (P.indexedSlot u i (R.edge.layout (e,true)) k).val =
      (P.indexedSlot u i (R.edge.layout (e,false)) (f e k)).val := by
  have a := DFunLike.congr_fun (congrFun ((P.matchings R u i).apply_symm_apply f) e) k
  let d := R.edge.layout (e,true)
  have b : R.edge.layout (e,false) = R.rev d := (R.edge.flip e true).symm
  rw [b]
  exact congrArg Subtype.val ((P.indexedSlot u i (R.rev d)).symm_apply_eq.mp a)

end Parts
end Types
end GaussianWave
end

/-! Shuffle sampling of all valid pairings and conditioning on fixed edge colors. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Config.Numbering
namespace Config.Pairing

variable {A C : Type} [Fintype A] {c : A → C} {rev : Equiv.Perm C}
    (T : Pairing A) (p : T.Respects c rev) (h : 0 < card (Valid c rev))

include p
theorem uniform_mean (f : Pairing A → ℝ) :
    (draws c).mean (fun g => f (T.shifted g.val)) =
      (Law.uniform h).mean (fun Q => f Q.val) := by
  unfold draws
  rw [Law.mean_uniform,Law.mean_uniform,div_eq_div_iff (Nat.cast_pos.mpr (shuffle_pos _)).ne'
    (Nat.cast_pos.mpr h).ne',← Fintype.sum_fiberwise (T.draw p),Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro R _
  have a : ∀ g : {i // T.draw p i = R}, T.shifted g.val.val = R.val :=
    fun g => congrArg Subtype.val g.property
  simp_rw [a]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm _ (f R.val),mul_assoc]
  congr 1
  have q : card {i // T.draw p i = R} = card {i : Shuffle c // T.shifted i.val = R.val} :=
    card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun i =>
      ⟨fun v => congrArg Subtype.val v,fun v => Subtype.ext v⟩))
  rw [q, mul_comm,← Nat.cast_mul,T.uniform _ p R.property]

end Config.Pairing
namespace Types.Parts

variable (P : B.Parts) (R : B.Base) (u : P.equalFibers)

def fixedMarks (g : Shuffle P.color) := (P.draw g).Respects P.mark R.rev

def matchRatio : ℝ := (card (P.Lifted R):ℝ) / card P.Unmarked

def goodPair (Q : P.Unmarked) := Q.val.Respects P.mark R.rev

def goodPairs : {Q : P.Unmarked // P.goodPair R Q} ≃ P.Lifted R where
  toFun Q := ⟨Q.val.val,Q.property⟩
  invFun Q := ⟨P.forget R Q,Q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem good_sum (f : Pairing P.Port → ℝ) :
    (∑ Q : P.Unmarked, if Q.val.Respects P.mark R.rev then f Q.val else 0) =
    ∑ Q : P.Lifted R, f Q.val := by
  rw [← Finset.sum_filter,Finset.sum_subtype _ (p := P.goodPair R) (by
    intro x; simp [goodPair])]
  exact Equiv.sum_comp (P.goodPairs R) (fun Q => f Q.val)

include u
theorem match_pos : 0 < P.matchRatio R :=
  div_pos (Nat.cast_pos.mpr (P.marked_pos R u)) (Nat.cast_pos.mpr P.unmarked_pos)

theorem conditional_match (f : Pairing P.Port → ℝ) :
    (draws P.color).mean (fun g => if P.fixedMarks R g then f (P.draw g) else 0) =
      P.matchRatio R * (Law.uniform (P.marked_pos R u)).mean (fun Q => f Q.val) := by
  have e := P.template.uniform_mean P.balanced.respects P.unmarked_pos
    (fun Q => if Q.Respects P.mark R.rev then f Q else 0)
  refine e.trans ?_
  rw [Law.mean_uniform,Law.mean_uniform,P.good_sum R,matchRatio]
  have a := (Nat.cast_pos (α := ℝ)).mpr (P.marked_pos R u)
  have b := (Nat.cast_pos (α := ℝ)).mpr P.unmarked_pos
  field_simp

theorem fixed_prob : (draws P.color).prob (P.fixedMarks R) = P.matchRatio R := by
  have m := P.conditional_match R u (fun _ => 1)
  rw [Law.avg_const,mul_one] at m
  exact m

end Types.Parts
end GaussianWave
end

/-! The entropy cost of prescribing the edge colors. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Config.Numbering
namespace Types

namespace Parts
variable (P : B.Parts)
variable (R : B.Base) (u : P.equalFibers)

open Real

def baseline (p : P.Port) := √(1/(B.degTo p.1.1 p.2.1:ℝ))
def baseScore := ∏ p, P.baseline p

theorem baseline_ratio (p : P.Port) :
    P.baseline p = √((Counting.count P.mark (P.mark p) : ℝ) / Counting.count P.color (P.color p)) := by
  rw [P.mark_count,color,P.block_count,Nat.cast_mul]
  have h := Nat.cast_pos (α := ℝ) |>.mpr (P.root_pos p.1.1)
  rw [card_fin] at h
  unfold baseline mark
  congr 1
  dsimp only
  rw [← div_div,div_self h.ne']

theorem score_capacity :
    P.baseScore = Real.exp ((cap P.mark - cap P.color)/2) := by
  have h (p : P.Port) : 0 < (Counting.count P.mark (P.mark p) : ℝ) :=
    Nat.cast_pos.mpr (count_self P.mark p)
  have t (p : P.Port) : 0 < (Counting.count P.color (P.color p) : ℝ) :=
    Nat.cast_pos.mpr (count_self P.color p)
  have a (p : P.Port) : 0 < P.baseline p := by
    rw [baseline_ratio]
    exact Real.sqrt_pos.mpr (div_pos (h p) (t p))
  rw [baseScore,← Real.exp_log (Finset.prod_pos (fun p _ => a p)),Real.log_prod _ _
    (fun p _ => (a p).ne'),cap_eq,cap_eq,sub_sub_sub_cancel_right,← Finset.sum_sub_distrib,
    Finset.sum_div]
  apply congrArg Real.exp
  apply Finset.sum_congr rfl
  intro p _
  rw [baseline_ratio,Real.log_sqrt (div_pos (h p) (t p)).le,Real.log_div (h p).ne' (t p).ne']

def markError := (card (I × I):ℝ) * err (card P.Port) / 2

include u
theorem cost_lower : P.baseScore ≤ P.matchRatio R * Real.exp P.markError := by
  have a := Nat.cast_pos (α := ℝ) |>.mpr (P.marked_pos R u)
  have b := Nat.cast_pos (α := ℝ) |>.mpr P.unmarked_pos
  have v : cap P.mark ≤ 2 * log (card (P.Lifted R)) := by
    have e := shuffle_lower P.mark
    rw [← P.marked_number R u,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at e
    exact e
  have w : 2 * log (card P.Unmarked) ≤ cap P.color + (card (I × I):ℝ) * err (card P.Port) := by
    have z : (card P.Unmarked : ℝ)^2 ≤ card (Shuffle P.color) :=
      by exact_mod_cast P.unmarked_number
    have e := (Real.log_le_log (pow_pos b 2) z).trans (shuffle_upper P.color)
    rw [Real.log_pow,Nat.cast_ofNat] at e
    exact e
  rw [P.score_capacity,← Real.exp_log (P.match_pos R u),← Real.exp_add,Real.exp_le_exp,
    matchRatio,Real.log_div a.ne' b.ne',markError]
  linarith

end Parts
end Types
end GaussianWave
end

/-! Sum the score of all second colorings at a fixed transition table.
The sums factor by vertex and destination type. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Config.Numbering
namespace Types

namespace Parts
variable (P : B.Parts)
variable (R : B.Base) (u : P.equalFibers)

open Real
def recolor (s : P.Orders) := P.mark ∘ P.rotate s

def kernelAt (w : P.Port → B.Dart) (v : P.Site) (b : I) :
    Permanent.Table (Fin (B.degTo v.1 b)) :=
  fun j k => freq P.mark w ⟨v.1,b,j⟩ ⟨v.1,b,k⟩

variable (w : P.Port → B.Dart) (v : P.Site) (b : I)

theorem kernel_ok : Permanent.Feasible (P.kernelAt w v b) := by
  refine ⟨fun _ _ => freq_nonneg _ _ _ _,fun j => ?_⟩
  let e : Fin (B.degTo v.1 b) → B.Dart := fun k => ⟨v.1,b,k⟩
  have h : Function.Injective e := fun _ _ t =>
    eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj t).2)).2
  exact (sum_embedding e h (freq P.mark w ⟨v.1,b,j⟩) (freq_nonneg _ _ _)).trans_eq
    (freq_sum P.mark w ⟨v,b,j⟩)

def blockScore (s : Equiv.Perm (Fin (B.degTo v.1 b))) :=
  ∏ j, √(P.kernelAt w v b j (s j))

theorem block_permanent : (∑ s, P.blockScore w v b s) = Permanent.per (P.kernelAt w v b) := by
  apply Fintype.sum_equiv (Equiv.inv _)
  intro s
  simpa only [Equiv.symm_apply_apply,blockScore] using
    Equiv.prod_comp s (fun i => √(P.kernelAt w v b (s.symm i) i))
    
theorem block_bound : (∑ s, P.blockScore w v b s) ≤
    (card (Equiv.Perm (Fin (B.degTo v.1 b))) : ℝ) * ∏ j, P.baseline ⟨v,b,j⟩ := by
  rw [P.block_permanent]
  have a := Permanent.carlen_lieb_loss _ (P.kernel_ok w v b)
  simp only [card_fin] at a
  simpa only [baseline,Finset.prod_const,Finset.card_univ,card_fin] using a

def colorWeightFor (s : P.Orders) := score (fun i => freq P.mark w (P.mark i)) (P.recolor s)

theorem score_expand (s : P.Orders) :
    P.colorWeightFor w s = ∏ v : P.Site, ∏ b, P.blockScore w v b (s v b) := by
  unfold colorWeightFor score
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun _ _ => Fintype.prod_sigma _

theorem site_bound :
    (∑ s : P.OrderingAt v, ∏ b, P.blockScore w v b (s b)) ≤
      (card (P.OrderingAt v):ℝ) * ∏ j : P.Out v, P.baseline ⟨v,j⟩ := by
  rw [← Fintype.prod_sum (P.blockScore w v),card_pi,Nat.cast_prod,
    Fintype.prod_sigma,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (fun _ _ => P.block_bound w v _)

theorem score_bound : (∑ s, P.colorWeightFor w s) ≤ (card P.Orders:ℝ) * P.baseScore := by
  simp_rw [score_expand]
  rw [← Fintype.prod_sum (fun v (t : P.OrderingAt v) => ∏ b, P.blockScore w v b (t b)),
    card_pi,Nat.cast_prod,baseScore,Fintype.prod_sigma P.baseline,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
      (fun _ _ => P.site_bound w _)

abbrev Histograms (P : B.Parts) := B.Dart × B.Dart → Fin (card P.Port + 1)

def countsFor (s : P.Orders) : P.Histograms := fun d =>
  ⟨Counting.count (refineBy P.mark (P.recolor s)) d,Nat.lt_succ_of_le (count_le _ _)⟩

def representatives (h : P.Histograms) : P.Orders :=
  if p : ∃ s, P.countsFor s = h then p.choose else fun _ _ => Equiv.refl _

theorem counts_repr (s : P.Orders) :
    P.countsFor (P.representatives (P.countsFor s)) = P.countsFor s := by
  rw [representatives,dif_pos (show ∃ t, P.countsFor t = P.countsFor s from ⟨s,rfl⟩)]
  exact Exists.choose_spec (show ∃ t, P.countsFor t = P.countsFor s from ⟨s,rfl⟩)

theorem repr_freq (s : P.Orders) :
    freq P.mark (P.recolor (P.representatives (P.countsFor s))) = freq P.mark (P.recolor s) := by
  funext i j
  unfold freq
  rw [show Counting.count (refineBy P.mark (P.recolor (P.representatives (P.countsFor s)))) (i,j) =
    Counting.count (refineBy P.mark (P.recolor s)) (i,j) from
    congrArg Fin.val (congrFun (P.counts_repr s) (i,j))]

def price (s : P.Orders) := Real.exp (-(info P.mark (P.recolor s)/2))

theorem weight_self (s : P.Orders) :
    P.colorWeightFor (P.recolor (P.representatives (P.countsFor s))) s = P.price s := by
  unfold colorWeightFor
  rw [P.repr_freq]
  exact score_shuffle P.mark (P.recolor s) ⟨Equiv.refl _,fun _ => rfl⟩

theorem total_price :
    (∑ s, P.price s) ≤ (card P.Histograms:ℝ) * ((card P.Orders:ℝ) * P.baseScore) := by
  let f := fun (h : P.Histograms) s => P.colorWeightFor (P.recolor (P.representatives h)) s
  calc
    _ ≤ ∑ s, ∑ h, f h s := Finset.sum_le_sum fun s _ => by
      rw [← P.weight_self]
      exact Finset.single_le_sum (f := fun h => f h s)
        (fun _ _ => Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ _)
    _ = ∑ h, ∑ s, f h s := Finset.sum_comm
    _ ≤ ∑ _ : P.Histograms, (card P.Orders:ℝ) * P.baseScore := Finset.sum_le_sum
      fun _ _ => P.score_bound _
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Parts
end Types
end GaussianWave
end

/-! Expected number of compatible second colorings when one is planted. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Config.Numbering
namespace Types

namespace Parts
variable (P : B.Parts)
variable (R : B.Base) (u : P.equalFibers)

def compatible (Q : Pairing P.Port) (s : P.Orders) := Q.Respects (P.recolor s) R.rev

theorem compatible_iff (Q : Pairing P.Port) (s : P.Orders) :
    P.compatible R Q s ↔ (Q.shifted (P.rotate s)).Respects P.mark R.rev := by
  constructor
  · intro m a
    obtain ⟨x,rfl⟩ := (P.rotate s).surjective a
    rw [Q.shifted_apply]
    exact m x
  intro m x
  have a := m (P.rotate s x)
  rw [Q.shifted_apply] at a
  exact a

theorem compatible_good (s : P.Orders) (T : Pairing P.Port) (g : Shuffle P.mark)
    (v : P.compatible R (T.shifted g.val) s) :
    Good T.layout R.rev (P.recolor s ∘ g.val) := by
  intro e
  have a := v (g.val (T.layout (e,true)))
  rw [T.shifted_apply,T.flip] at a
  exact a

def pairError := loss P.Port B.Dart B.Dart

theorem shuffle_price (s : P.Orders) (T : Pairing P.Port) :
    (draws P.mark).prob (fun g => P.compatible R (T.shifted g.val) s) ≤
      Real.exp P.pairError * P.price s := by
  let G := fun g : Shuffle P.mark => Good T.layout R.rev (P.recolor s ∘ g.val)
  refine (Law.prob_mono (draws P.mark) (q := G) (P.compatible_good R s T)).trans ?_
  have y : card (Allowed P.mark (P.recolor s) T.layout R.rev) =
      (Finset.univ.filter G).card := Fintype.card_subtype _
  have t := pairing_count P.mark (P.recolor s) T.layout R.rev
  rw [y] at t
  unfold draws price pairError
  rw [Law.prob_uniform,div_le_iff₀ (Nat.cast_pos.mpr (shuffle_pos _)),
    Real.exp_neg,mul_comm _ (card (Shuffle P.mark) : ℝ),←mul_assoc,←div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]
  exact t

def colorings (Q : Pairing P.Port) : ℝ := ∑ s : P.Orders, if P.compatible R Q s then 1 else 0

theorem coloring_nn (Q : Pairing P.Port) : 0 ≤ P.colorings R Q :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

include u
theorem planted_price (s : P.Orders) :
    (Law.uniform (P.marked_pos R u)).prob (fun Q => P.compatible R Q.val s) ≤
      Real.exp P.pairError * P.price s := by
  let B' := P.marks_balanced R u
  exact (B'.pairing.uniform_mean B'.respects (P.marked_pos R u)
    (fun Q => if P.compatible R Q s then 1 else 0)).symm.le.trans
    (P.shuffle_price R s B'.pairing)

theorem planted_count :
    (Law.uniform (P.marked_pos R u)).mean (fun Q => P.colorings R Q.val) ≤
      Real.exp P.pairError * (card P.Histograms * ((card P.Orders:ℝ) * P.baseScore)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left P.total_price (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun s _ => P.planted_price R u s))
  unfold Law.prob
  rw [←map_sum]
  exact le_of_eq (congrArg (Law.uniform (P.marked_pos R u)).mean
    (funext fun Q => by simp only [colorings,Finset.sum_apply]))

end Parts
end Types
end GaussianWave
end
