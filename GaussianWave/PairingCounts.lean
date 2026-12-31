import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Shuffling distinguishable half-edges within type classes

A shuffle is a permutation preserving a finite color map. The map may
be refined by a labeling. The ratio of shuffle counts will control the
probability of a compatible labeling.
-/

noncomputable section
namespace GaussianWave.Counting
open Fintype
open scoped Classical BigOperators

variable {A C S : Type*}

abbrev Shuffle (c : A → C) := {p : Equiv.Perm A // ∀ i, c (p i) = c i}

def regroup (c : A → C) : Shuffle c ≃ ((b : C) → Equiv.Perm {i // c i = b}) where
  toFun p b := p.val.subtypePerm (fun i => by rw [p.property])
  invFun g := ⟨(Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv c)),
    fun i => (g (c i) ⟨i,rfl⟩).property⟩
  left_inv p := by ext i; rfl
  right_inv g := by
    funext b
    ext ⟨i,u⟩
    subst b
    rfl

variable [Fintype A] [Fintype C] [Fintype S]

def count (c : A → C) (b : C) := card {i // c i = b}

theorem shuffle_count (c : A → C) :
    card (Shuffle c) = ∏ b, (count c b).factorial := by
  rw [card_congr (regroup c),Fintype.card_pi]
  simp only [Fintype.card_perm,count]

omit [Fintype C] in
theorem shuffle_pos (c : A → C) : 0 < card (Shuffle c) :=
  card_pos_iff.mpr ⟨⟨Equiv.refl _, fun _ => rfl⟩⟩

omit [Fintype C] in
theorem count_self (c : A → C) (i : A) : 0 < count c (c i) :=
  card_pos_iff.mpr ⟨⟨i,rfl⟩⟩

omit [Fintype C] in
theorem count_le (c : A → C) (b : C) : count c b ≤ card A :=
  Fintype.card_subtype_le _

theorem sum_counts (c : A → C) : ∑ b, count c b = card A := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv c),Fintype.card_sigma]
  rfl

def refineBy (c : A → C) (w : A → S) (i : A) := (c i,w i)

theorem same_card {α : Type*} {f g : Fintype α} : @Fintype.card α f = @Fintype.card α g := by
  rw [Subsingleton.elim f g]

omit [Fintype C] in
theorem row_count (c : A → C) (w : A → S) (b : C) :
    ∑ s, count (refineBy c w) (b,s) = count c b := by
  let e : (Σ s : S, {i // refineBy c w i = (b,s)}) ≃ {i // c i = b} :=
    { toFun := fun x => ⟨x.2,congrArg Prod.fst x.2.property⟩
      invFun := fun x => ⟨w x, x, Prod.ext x.property rfl⟩
      left_inv := by
        rintro ⟨s,i,h⟩
        have q : w i = s := congrArg Prod.snd h
        subst s
        rfl
      right_inv := by intro x; rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_sigma] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  exact same_card

omit [Fintype C] [Fintype S] in
/-- A fixed word has at most as many preimages as shuffles preserving
both the initial colors and the original word. -/
theorem multiplicity (c : A → C) (w y : A → S) :
    card {p : Shuffle c // w ∘ p.val = y} ≤ card (Shuffle (refineBy c w)) := by
  let F := {p : Shuffle c // w ∘ p.val = y}
  by_cases g : Nonempty F
  · let q := g.some
    let u : F → Shuffle (refineBy c w) := fun p =>
      ⟨q.val.val.symm.trans p.val.val,fun i => by
        let j := q.val.val.symm i
        have a : q.val.val j = i := q.val.val.apply_symm_apply _
        change (c (p.val.val j),w (p.val.val j)) = (c i,w i)
        rw [p.val.property,← q.val.property j]
        have h : w (p.val.val j) = w (q.val.val j) :=
          congrFun (p.property.trans q.property.symm) _
        rw [h,a]⟩
    refine Fintype.card_le_of_injective u ?_
    intro p r h
    apply Subtype.ext
    apply Subtype.ext
    ext i
    have e := congrArg (fun z : Shuffle (refineBy c w) => z.val (q.val.val i)) h
    simpa only [u,Equiv.trans_apply,Equiv.symm_apply_apply] using e
  · letI := not_nonempty_iff.mp g
    exact (Fintype.card_eq_zero (α := F)).le.trans (Nat.zero_le _)

end GaussianWave.Counting

end

/-!
# Uniform logarithmic error for factorials, including zero counts

Elementary one-step inequalities suffice. The resulting error is
explicit and independent of the empirical distribution.
-/

noncomputable section
namespace GaussianWave.Counting
open Real

def mainTerm (n : ℕ) := (n : ℝ) * log n - n
def err (n : ℕ) := 1 + log ((n:ℝ)+1)

theorem err_nonneg (n : ℕ) : 0 ≤ err n := by
  have a := log_nonneg (show 1 ≤ (n : ℝ) + 1 by simp)
  unfold err
  linarith

theorem err_mono : Monotone err := by
  intro n m h
  have a : (n:ℝ) ≤ m := by exact_mod_cast h
  unfold err
  exact add_le_add le_rfl (log_le_log (by positivity) (by linarith))

theorem fac_lower (n : ℕ) : mainTerm n ≤ log (n.factorial : ℝ) := by
  induction n with
  | zero => simp [mainTerm]
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos n).ne')]
    unfold mainTerm at *
    rw [Nat.cast_succ]
    by_cases h : n = 0
    · subst n
      norm_num
    have a : 0 < (n:ℝ) := by positivity
    have b := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [log_div (by positivity) a.ne'] at b
    field_simp at b
    linarith

theorem upper_aux (n : ℕ) (h : 0 < n) :
    log (n.factorial : ℝ) ≤ mainTerm n + (1 + log n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      simp [mainTerm]
    have a : 0 < (n:ℝ) := by positivity
    specialize ih (Nat.pos_of_ne_zero e)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos n).ne')]
    unfold mainTerm at *
    rw [Nat.cast_succ]
    have b := log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [log_div a.ne' (by positivity)] at b
    field_simp at b
    linarith

theorem fac_upper {n N : ℕ} (h : n ≤ N) :
    log (n.factorial : ℝ) ≤ mainTerm n + err N := by
  by_cases e : n = 0
  · subst n
    simpa [mainTerm] using err_nonneg N
  apply (upper_aux n (Nat.pos_of_ne_zero e)).trans
  have a : (n:ℝ) ≤ N := by exact_mod_cast h
  exact add_le_add le_rfl (add_le_add le_rfl (log_le_log (by positivity) (by linarith)))

end GaussianWave.Counting

end

/-!
# Type-class entropy of a finite word

All logarithms are natural. Only occupied cells appear in the sum
over samples. Empty rows are assigned zero frequencies.
-/

noncomputable section
namespace GaussianWave.Counting
open Real Fintype
open scoped Classical
variable {A C S : Type*} [Fintype A] [Fintype C] [Fintype S]

def freq (c : A → C) (w : A → S) (b : C) (s : S) :=
  (count (refineBy c w) (b,s) : ℝ) / count c b

def info (c : A → C) (w : A → S) :=
  -∑ i, log (freq c w (c i) (w i))

def cap (c : A → C) := ∑ b, mainTerm (count c b)

def loss (A C S : Type*) [Fintype A] [Fintype C] [Fintype S] :=
  (card (C × S) : ℝ) * err (card A)

omit [Fintype C] [Fintype S] in
theorem freq_nonneg (c : A → C) (w : A → S) (b : C) (s : S) : 0 ≤ freq c w b s := by
  unfold freq
  positivity

omit [Fintype C] [Fintype S] in
theorem freq_self (c : A → C) (w : A → S) (i : A) : 0 < freq c w (c i) (w i) :=
  div_pos (Nat.cast_pos.mpr (count_self (refineBy c w) i)) (Nat.cast_pos.mpr (count_self c i))

omit [Fintype C] in
theorem freq_sum (c : A → C) (w : A → S) (i : A) : ∑ s, freq c w (c i) s = 1 := by
  unfold freq
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul,← Nat.cast_sum,row_count,mul_inv_cancel₀]
  exact (Nat.cast_pos.mpr (count_self c i)).ne'

omit [Fintype S] in
theorem cap_eq (c : A → C) : cap c = (∑ i, log (count c (c i))) - card A := by
  have a (b : C) : (∑ i : {i // c i = b}, log (count c (c i))) =
      count c b * log (count c b) := by
    simp_rw [show ∀ i : {i // c i = b}, c i = b from fun i => i.property]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count]
  rw [← Fintype.sum_fiberwise c (fun i => log (count c (c i)))]
  simp_rw [a]
  simp only [cap,mainTerm,Finset.sum_sub_distrib,← Nat.cast_sum,sum_counts]

theorem info_eq (c : A → C) (w : A → S) :
    info c w = cap c - cap (refineBy c w) := by
  have a (i : A) : log (freq c w (c i) (w i)) =
      log (count (refineBy c w) (refineBy c w i)) - log (count c (c i)) :=
    log_div (Nat.cast_pos.mpr (count_self (refineBy c w) i)).ne'
      (Nat.cast_pos.mpr (count_self c i)).ne'
  simp only [info,a,cap_eq,Finset.sum_sub_distrib]
  ring

omit [Fintype S] in
theorem shuffle_lower (c : A → C) : cap c ≤ log (card (Shuffle c)) := by
  rw [shuffle_count,Nat.cast_prod,Real.log_prod]
  · exact Finset.sum_le_sum (fun _ _ => fac_lower _)
  · exact fun _ _ => by exact_mod_cast (Nat.factorial_pos _).ne'

omit [Fintype S] in
theorem shuffle_upper (c : A → C) :
    log (card (Shuffle c)) ≤ cap c + card C * err (card A) := by
  rw [shuffle_count,Nat.cast_prod,Real.log_prod]
  · have u := Finset.sum_le_sum (s := Finset.univ) (fun b _ => fac_upper (count_le c b))
    simpa only [cap,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using u
  · exact fun _ _ => by exact_mod_cast (Nat.factorial_pos _).ne'

theorem log_multiplicity (c : A → C) (w : A → S) :
    log (card (Shuffle (refineBy c w))) + info c w ≤ log (card (Shuffle c)) + loss A C S := by
  rw [info_eq,loss]
  have a : log (card (Shuffle (refineBy c w))) ≤ cap (refineBy c w) + card (C × S) * err (card A) := by
    refine le_trans ?_ (shuffle_upper (refineBy c w))
    exact le_of_eq (congrArg (fun n : ℕ => log n) same_card)
  linarith [shuffle_lower c]

end GaussianWave.Counting

end

/-!
# Square-root weights on a pairing

Distinguish the two positions of each edge in the template. A compatible
assignment is determined by its first labels. For any probability rows
on the half-edges, its product of square roots has total sum at most one.
This argument works for pairs within a type and between distinct types.
-/

noncomputable section
namespace GaussianWave.Counting
open Real Fintype
open scoped Classical

variable {A E S : Type*} [Fintype A] [Fintype E] [Fintype S]

theorem sum_embedding {I J : Type*} [Fintype I] [Fintype J] (e : I → J)
    (a : Function.Injective e) (f : J → ℝ) (b : ∀ j, 0 ≤ f j) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  rw [← Finset.sum_image a.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => b _)

def Good (L : E × Bool ≃ A) (σ : Equiv.Perm S) (y : A → S) : Prop :=
  ∀ e, y (L (e,false)) = σ (y (L (e,true)))

def score (p : A → S → ℝ) (y : A → S) := ∏ i, √(p i (y i))

def edgeWeight (L : E × Bool ≃ A) (σ : Equiv.Perm S) (p : A → S → ℝ) (e : E) (s : S) :=
  √(p (L (e,true)) s) * √(p (L (e,false)) (σ s))

variable (L : E × Bool ≃ A) (σ : Equiv.Perm S) (p : A → S → ℝ)

omit [Fintype A] [Fintype E] in
theorem edge_sum (a : ∀ i s, 0 ≤ p i s) (b : ∀ i, ∑ s, p i s = 1) (e : E) :
    ∑ s, edgeWeight L σ p e s ≤ 1 := by
  let i := L (e,true)
  let j := L (e,false)
  calc
    _ ≤ ∑ s, (p i s + p j (σ s)) * (2:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro s _
      change √(p i s) * √(p j (σ s)) ≤ _
      nlinarith [sq_nonneg (√(p i s) - √(p j (σ s))),Real.sq_sqrt (a i s),Real.sq_sqrt (a j (σ s))]
    _ = 1 := by rw [← Finset.sum_mul,Finset.sum_add_distrib,Equiv.sum_comp σ (p j),b,b]; norm_num

def first (y : {y // Good L σ y}) (e : E) := y.val (L (e,true))

omit [Fintype A] [Fintype E] [Fintype S] in
theorem first_injective : Function.Injective (first L σ) := by
  intro y z h
  apply Subtype.ext
  funext i
  obtain ⟨⟨e,u⟩,rfl⟩ := L.surjective i
  cases u with
  | true => exact congrFun h e
  | false => rw [y.property,z.property,show y.val (L (e,true)) = z.val (L (e,true)) from congrFun h e]

omit [Fintype S] in
theorem score_eq (y : {y // Good L σ y}) :
    score p y.val = ∏ e, edgeWeight L σ p e (first L σ y e) := by
  rw [score,← L.prod_comp (fun i => √(p i (y.val i))),Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro e _
  rw [Fintype.prod_bool,y.property e]
  rfl

theorem pair_bound (a : ∀ i s, 0 ≤ p i s) (b : ∀ i, ∑ s, p i s = 1) :
    (∑ y : {y // Good L σ y}, score p y.val) ≤ 1 := by
  simp_rw [score_eq L σ]
  have h := sum_embedding _ (first_injective L σ)
    (fun x => ∏ e, edgeWeight L σ p e (x e))
    (fun _ => Finset.prod_nonneg (fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
  rw [← Fintype.prod_sum (edgeWeight L σ p)] at h
  exact h.trans (Finset.prod_le_one (fun _ _ => Finset.sum_nonneg
    (fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) (fun e _ => edge_sum L σ p a b e))

end GaussianWave.Counting

end

/-!
# A uniform compatibility bound for typed pairings

The argument needs only an upper bound, so it bypasses diagonal parity
case splits in exact matching formulas. It permits arbitrary color maps,
including one color for each directed edge of a base graph.
-/

noncomputable section
namespace GaussianWave.Counting
open Real Fintype
open scoped Classical

variable {A C E S : Type*} [Fintype A] [Fintype C] [Fintype E] [Fintype S]

theorem sum_multiplicity {I J : Type*} [Fintype I] [Fintype J] (f : I → J) (p : J → ℝ)
    (a : ∀ j, 0 ≤ p j) (B : ℕ) (h : ∀ j, card {i // f i = j} ≤ B) :
    (∑ i, p (f i)) ≤ B * ∑ j, p j := by
  rw [← Fintype.sum_fiberwise f (fun i => p (f i)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simp_rw [show ∀ i : {i // f i = j}, f i = j from fun i => i.property]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h j)) (a j)

variable (c : A → C) (w : A → S) (L : E × Bool ≃ A) (σ : Equiv.Perm S)

abbrev Allowed := {p : Shuffle c // Good L σ (w ∘ p.val)}

def word (p : Allowed c w L σ) : {y // Good L σ y} :=
  ⟨w ∘ p.val.val,p.property⟩

omit [Fintype C] [Fintype S] [Fintype E] in
theorem word_bound (y : {y // Good L σ y}) :
    card {p // word c w L σ p = y} ≤ card (Shuffle (refineBy c w)) := by
  refine le_trans ?_ (multiplicity c w y.val)
  let u : {p // word c w L σ p = y} → {p : Shuffle c // w ∘ p.val = y.val} :=
    fun p => ⟨p.val.val,congrArg Subtype.val p.property⟩
  apply card_le_of_injective u
  intro p q e
  have a := congrArg Subtype.val e
  exact Subtype.ext (Subtype.ext a)

omit [Fintype C] [Fintype S] in
theorem score_shuffle (p : Shuffle c) :
    score (fun i => freq c w (c i)) (w ∘ p.val) = exp (-(info c w / 2)) := by
  have a : score (fun i => freq c w (c i)) (w ∘ p.val) = score (fun i => freq c w (c i)) w := by
    unfold score
    rw [← Equiv.prod_comp p.val (fun i => √(freq c w (c i) (w i)))]
    simp only [p.property,Function.comp_apply]
  rw [a,score,← Real.exp_log (show 0 < ∏ i, √(freq c w (c i) (w i)) from
      Finset.prod_pos (fun i _ => sqrt_pos.mpr (freq_self c w i))),
    log_prod _ _ (fun i _ => (sqrt_pos.mpr (freq_self c w i)).ne')]
  simp only [log_sqrt (freq_nonneg c w _ _),div_eq_mul_inv,← Finset.sum_mul,info,neg_mul,neg_neg]

omit [Fintype C] in
theorem weighted_bound :
    card (Allowed c w L σ) * exp (-(info c w / 2)) ≤ card (Shuffle (refineBy c w)) := by
  let d := fun i => freq c w (c i)
  have b := pair_bound L σ d (fun _ _ => freq_nonneg c w _ _) (freq_sum c w)
  let B := card (Shuffle (refineBy c w))
  have z : ∀ y : {y // Good L σ y}, 0 ≤ score d y.val :=
    fun y => Finset.prod_nonneg (fun _ _ => sqrt_nonneg _)
  have a := sum_multiplicity (word c w L σ) (fun y => score d y.val) z B (fun y => le_trans same_card.le (word_bound c w L σ y))
  have k (p : Allowed c w L σ) : score d (word c w L σ p).val = exp (-(info c w / 2)) :=
    score_shuffle c w p.val
  simp_rw [k] at a
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at a
  have q := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg B)
  rw [mul_one] at q
  exact a.trans q

theorem pairing_count :
    card (Allowed c w L σ) * exp (info c w / 2) ≤ card (Shuffle c) * exp (loss A C S) := by
  have a := log_multiplicity c w
  have b := Real.exp_le_exp.mpr a
  rw [exp_add,exp_add,exp_log (Nat.cast_pos.mpr (shuffle_pos c))] at b
  have r : 0 < card (Shuffle (refineBy c w)) :=
    card_pos_iff.mpr ⟨⟨Equiv.refl _,fun _ => rfl⟩⟩
  rw [exp_log (Nat.cast_pos.mpr r)] at b
  apply le_trans _ b
  have e := mul_le_mul_of_nonneg_right (weighted_bound c w L σ) (exp_pos (info c w)).le
  rw [mul_assoc,← exp_add,show -(info c w / 2) + info c w = info c w / 2 by ring] at e
  exact e

end GaussianWave.Counting

end

/-!
# Finite conditional entropy bound for random labels

An encoding is a recoverable star word for each pairing and labeling,
together with edge labels read from the word. The proof sums exponential
weights over all compatible pairs. The labels can depend arbitrarily on
the pairing. In particular no independence across vertices is assumed.
-/

noncomputable section
namespace GaussianWave.Counting
open Fintype Real
open scoped Classical

theorem gibbs_exp {I : Type*} [Fintype I] (u g : I → ℝ) (a : ∀ i, 0 ≤ u i)
    (b : (∑ i, exp (g i)) ≤ ∑ i, u i) :
    (∑ i, u i * (g i - log (u i))) ≤ 0 := by
  have h (i : I) : u i * (g i - log (u i)) ≤ exp (g i) - u i := by
    rcases (a i).eq_or_lt with e|e
    · rw [← e,zero_mul,sub_zero]
      exact (exp_pos _).le
    have q := log_le_sub_one_of_pos (div_pos (exp_pos (g i)) e)
    rw [log_div (exp_pos _).ne' e.ne',log_exp] at q
    field_simp at q
    linarith
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans ?_
  rw [Finset.sum_sub_distrib]
  exact sub_nonpos.mpr b

variable {A C E S Y T : Type*}

structure Encoding (c : A → C) (L : E × Bool ≃ A) (σ : Equiv.Perm S) (Y T : Type*) where
  star : Shuffle c → Y → T
  edge : T → A → S
  recover : ∀ u, Function.Injective (star u)
  good : ∀ u y, Good L σ (edge (star u y) ∘ u.val)

namespace Encoding
variable {c : A → C} {L : E × Bool ≃ A} {σ : Equiv.Perm S} (K : Encoding c L σ Y T)

def record (z : Shuffle c × Y) : Σ t, Allowed c (K.edge t) L σ :=
  ⟨K.star z.1 z.2, z.1,K.good z.1 z.2⟩

theorem injective : Function.Injective K.record := by
  rintro ⟨u,y⟩ ⟨v,x⟩ h
  have e : u = v := congrArg (fun z : Σ t, Allowed c (K.edge t) L σ => z.2.val) h
  subst v
  exact Prod.ext rfl (K.recover u (congrArg Sigma.fst h))

variable [Fintype A] [Fintype E] [Fintype C] [Fintype S] [Fintype Y] [Fintype T]

def weight (r : T → ℝ) (t : T) :=
  exp (r t + info c (K.edge t) / 2 - loss A C S)

omit [Fintype Y] [Fintype T] in
theorem weight_bound (r : T → ℝ) (t : T) :
    (∑ _ : Allowed c (K.edge t) L σ, K.weight r t) ≤ exp (r t) * card (Shuffle c) := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,weight,exp_sub,exp_add,
    ← mul_div_assoc,div_le_iff₀ (exp_pos _)]
  have b := mul_le_mul_of_nonneg_left (pairing_count c (K.edge t) L σ) (exp_pos (r t)).le
  convert b using 1 <;> ring

theorem partition (r : T → ℝ) (h : ∑ t, exp (r t) ≤ 1) :
    (∑ z : Shuffle c × Y, K.weight r (K.star z.1 z.2)) ≤ card (Shuffle c) := by
  have a := sum_embedding _ K.injective (fun z => K.weight r z.1) (fun _ => (exp_pos _).le)
  rw [Fintype.sum_sigma] at a
  apply a.trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun t _ => K.weight_bound r t)).trans
  rw [← Finset.sum_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (card (Shuffle c)) : (0:ℝ) ≤ _)

/-- The conditional probabilities are indexed by shuffles. The function r
can be any log subprobability on the set of all star words. -/
theorem count_labels (r : T → ℝ) (h : ∑ t, exp (r t) ≤ 1)
    (u : Shuffle c → Y → ℝ) (a : ∀ p y, 0 ≤ u p y) (b : ∀ p, ∑ y, u p y = 1) :
    (∑ p, ∑ y, u p y * (-log (u p y) + info c (K.edge (K.star p y)) / 2 + r (K.star p y))) ≤
    card (Shuffle c) * loss A C S := by
  let U := fun z : Shuffle c × Y => u z.1 z.2
  let R := fun z : Shuffle c × Y => r (K.star z.1 z.2) +
    info c (K.edge (K.star z.1 z.2)) / 2 - loss A C S
  have s : ∑ z, U z = card (Shuffle c) := by simp [U,Fintype.sum_prod_type,b]
  have q := gibbs_exp U R (fun z => a z.1 z.2) ((K.partition r h).trans s.ge)
  rw [← s,Finset.sum_mul,← sub_nonpos]
  apply le_trans _ q
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_sub_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  unfold U R
  ring

end Encoding
end GaussianWave.Counting

end

/-!
# Coding the empirical star table

There are at most (N+1)^(number of cells) possible tables. Conditional
on a table we use the empirical product law. This replaces the use of
concavity in the manuscript by a second uniform logarithmic error.
-/

noncomputable section
namespace GaussianWave.Counting
open Real Fintype
open scoped Classical

variable {A C S : Type*} [Fintype A] [Fintype C] [Fintype S]

abbrev Table (A C S : Type*) [Fintype A] := C × S → Fin (card A + 1)

def table (c : A → C) (w : A → S) : Table A C S :=
  fun q => ⟨count (refineBy c w) q,Nat.lt_succ_of_le (count_le _ _)⟩

def tableCost (A C S : Type*) [Fintype A] [Fintype C] [Fintype S] :=
  log (card (Table A C S))

theorem table_cost :
    tableCost A C S = (card (C × S) : ℝ) * log ((card A : ℝ)+1) := by
  rw [tableCost,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]

omit [Fintype C] [Fintype S] in
theorem table_freq (c : A → C) (x y : A → S) (a : table c x = table c y) :
    freq c x = freq c y := by
  funext b s
  have e : count (refineBy c x) (b,s) = count (refineBy c y) (b,s) :=
    congrArg Fin.val (congrFun a (b,s))
  rw [freq,freq,e]

omit [Fintype C] [Fintype S] in
theorem info_exp (c : A → C) (w : A → S) :
    exp (-info c w) = ∏ i, freq c w (c i) (w i) := by
  rw [info,neg_neg,Real.exp_sum]
  simp_rw [exp_log (freq_self c w _)]

omit [Fintype C] in
theorem word_mass (c : A → C) (w : A → S) :
    (∑ x : A → S, ∏ i, freq c w (c i) (x i)) = 1 := by
  rw [← Fintype.prod_sum (fun i => freq c w (c i))]
  simp [freq_sum]

theorem table_mass (c : A → C) (k : Table A C S) :
    (∑ x : {x // table c x = k}, exp (-info c x.val)) ≤ 1 := by
  by_cases h : Nonempty {x // table c x = k}
  · let w := h.some
    let p := fun x : A → S => ∏ i, freq c w.val (c i) (x i)
    have a : ∀ x, 0 ≤ p x := fun x => Finset.prod_nonneg (fun _ _ => freq_nonneg _ _ _ _)
    have f (x : {x // table c x = k}) : exp (-info c x.val) = p x.val := by
      rw [info_exp,table_freq c x.val w.val (x.property.trans w.property.symm)]
    simp_rw [f]
    exact (sum_embedding Subtype.val Subtype.val_injective p a).trans (word_mass c w.val).le
  · letI := not_nonempty_iff.mp h
    simp

theorem table_partition (c : A → C) :
    (∑ x : A → S, exp (-info c x - tableCost A C S)) ≤ 1 := by
  have e := Finset.sum_le_sum (s := Finset.univ) (fun k : Table A C S => fun _ => table_mass c k)
  rw [Fintype.sum_fiberwise (table c (S := S)) (fun x => exp (-info c x)),Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at e
  simp_rw [exp_sub,div_eq_mul_inv,← Finset.sum_mul,← div_eq_mul_inv]
  rw [div_le_iff₀ (exp_pos _),one_mul,tableCost,exp_log (by rw [Fintype.card_fun,Fintype.card_fin]; positivity)]
  exact e

def H (p : S → ℝ) := -∑ s, p s * log (p s)

theorem info_rows (c : A → C) (w : A → S) :
    info c w = ∑ b, count c b * H (freq c w b) := by
  let v := refineBy c w
  let f := fun z : C × S => log (freq c w z.1 z.2)
  have e (b : C) (s : S) : (count c b : ℝ) * freq c w b s = count v (b,s) := by
    by_cases u : count c b = 0
    · have t := row_count c w b
      rw [u,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at t
      rw [u,show count v (b,s) = 0 from t s (Finset.mem_univ _)]
      simp
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr u)
  have a (z : C × S) : (∑ i : {i // v i = z}, f (v i)) = count v z * f z := by
    simp_rw [show ∀ i : {i // v i = z}, v i = z from fun i => i.property]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact congrArg (fun n : ℕ => (n:ℝ) * f z) same_card
  change -(∑ i, f (v i)) = _
  rw [← Fintype.sum_fiberwise v (fun i => f (v i))]
  simp_rw [a]
  rw [Fintype.sum_prod_type]
  simp only [H,mul_neg,Finset.mul_sum,← mul_assoc,e,Finset.sum_neg_distrib,f]

end GaussianWave.Counting

end
