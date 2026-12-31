import GaussianWave.SupportUpgrade
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Repair a specified loop or multiple edge by switching with a distant edge. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

variable {P} (g : Shuffle P.color)

abbrev partner (P : B.Parts) (g : Shuffle P.color) := (P.draw g).mate
theorem twice (a : P.Port) : P.partner g (P.partner g a) = a := (P.draw g).back a

def NoLoop (a : P.Port) : Prop := (P.partner g a).1 ≠ a.1
def Single (a : P.Port) : Prop :=
  ∀ y, y.1 = a.1 → (P.partner g y).1 = (P.partner g a).1 → y = a
def SimpleDraw : Prop := (∀ a, NoLoop g a) ∧ (∀ a, Single g a)

def cage (a : P.Port) : Finset P.Site :=
  insert a.1 ((Finset.univ.filter (fun y : P.Port => y.1 = a.1)).image
    (fun y => (P.partner g y).1))
def guardSites (a : P.Port) := cage g a ∪ cage g (P.partner g a)

structure Distant (a c : P.Port) : Prop where
  right : c.1 ∉ guardSites g a
  left : (P.partner g c).1 ∉ guardSites g a

theorem in_cage (a : P.Port) : a.1 ∈ cage g a := Finset.mem_insert_self ..
theorem adj_cage {a u : P.Port} (e : u.1 = a.1) :
    (P.partner g u).1 ∈ cage g a := by
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩)

variable {g} {a c : P.Port} (e : P.color (P.partner g a) = P.color c)
  (h : Distant g a c)

theorem Distant.ac (h : Distant g a c) : a.1 ≠ c.1 :=
  fun s => h.right (s ▸ Finset.mem_union_left _ (in_cage g a))
theorem Distant.ad (h : Distant g a c) : a.1 ≠ (P.partner g c).1 :=
  fun s => h.left (s ▸ Finset.mem_union_left _ (in_cage g a))
theorem Distant.bc (h : Distant g a c) : (P.partner g a).1 ≠ c.1 :=
  fun s => h.right (s ▸ Finset.mem_union_right _ (in_cage g (P.partner g a)))
theorem Distant.bd (h : Distant g a c) : (P.partner g a).1 ≠ (P.partner g c).1 :=
  fun s => h.left (s ▸ Finset.mem_union_right _ (in_cage g (P.partner g a)))

def repair (e : P.color (P.partner g a) = P.color c) := trans P.color e g

local instance (priority := 3000) : DecidableEq P.Port := fun _ _ => Classical.propDecidable _
include h
theorem rewired : P.partner (repair e) a = c ∧
    P.partner (repair e) (P.partner g a) = P.partner g c := by
  constructor
  · have q := next_swap (P := P.template) e (x := a) ((P.draw g).free a).symm
      (fun v => h.ac (congrArg Sigma.fst v)) g
    exact q.trans (Equiv.swap_apply_left _ _)
  · have q := next_swap (P := P.template) e (x := P.partner g c)
      (fun v => h.bd (congrArg Sigma.fst v.symm)) ((P.draw g).free c) g
    change P.partner (repair e) (P.partner g c) =
      Equiv.swap (P.partner g a) c (P.partner g (P.partner g c)) at q
    rw [twice,Equiv.swap_apply_right] at q
    rw [← q,twice]

omit h in
theorem unchanged {u : P.Port} (hu : u ≠ a) (v : u ≠ P.partner g a)
    (w : u ≠ c) (x : u ≠ P.partner g c) :
    P.partner (repair e) u = P.partner g u := by
  have q := next_swap (P := P.template) e v w g
  exact q.trans (Equiv.swap_apply_of_ne_of_ne ((P.draw g).back.injective.ne hu)
    (fun b => x (by rw [← show P.partner g u = c from b,twice])))

omit h in
theorem split_repair (u : P.Port) :
    P.partner (repair e) u = P.partner g u ∨
    u = a ∨ u = P.partner g a ∨ u = c ∨ u = P.partner g c := by
  by_cases s : u = a ∨ u = P.partner g a ∨ u = c ∨ u = P.partner g c
  · exact .inr s
  simp only [not_or] at s
  exact .inl (unchanged e s.1 s.2.1 s.2.2.1 s.2.2.2)

omit h in
theorem Single.rev {x : P.Port} (t : Single g x) : Single g (P.partner g x) := by
  intro y eq q
  rw [twice] at q
  have r := t (P.partner g y) q (by rw [twice];exact eq)
  rw [← r,twice]

theorem other_wires : P.partner (repair e) c = a ∧
    P.partner (repair e) (P.partner g c) = P.partner g a := by
  obtain ⟨u,v⟩ := rewired e h
  exact ⟨(congrArg (P.partner (repair e)) u.symm).trans (twice _ _),by rw [←v,twice]⟩

theorem no_new_loop (u : P.Port) (t : NoLoop g u) : NoLoop (repair e) u := by
  unfold NoLoop
  rcases split_repair e u with s|rfl|rfl|rfl|rfl
  · rw [s]; exact t
  · rw [(rewired e h).1];exact h.ac.symm
  · rw [(rewired e h).2];exact h.bd.symm
  · rw [(other_wires e h).1];exact h.ac
  · rw [(other_wires e h).2];exact h.bd

theorem wires_single (t : NoLoop g a) :
    Single (repair e) a ∧ Single (repair e) (P.partner g a) := by
  constructor
  · intro y p q
    rw [(rewired e h).1] at q
    rcases split_repair e y with s|rfl|rfl|rfl|rfl
    · rw [s] at q
      exact False.elim (h.right (Finset.mem_union_left _ (q ▸ adj_cage g p)))
    · rfl
    · exact (t p).elim
    · exact (h.ac p.symm).elim
    · exact (h.ad p.symm).elim
  · intro y p q
    rw [(rewired e h).2] at q
    rcases split_repair e y with s|rfl|rfl|rfl|rfl
    · rw [s] at q
      exact False.elim (h.left (Finset.mem_union_right _ (q ▸ adj_cage g p)))
    · exact (t p.symm).elim
    · rfl
    · exact (h.bc p.symm).elim
    · exact (h.bd p.symm).elim

theorem safe_side (t : NoLoop g a) (u : P.Port) :
    P.partner (repair e) u = P.partner g u ∨ Single (repair e) u := by
  obtain ⟨s,r⟩ := wires_single e h t
  rcases split_repair e u with z|rfl|rfl|rfl|rfl
  · exact .inl z
  · exact .inr s
  · exact .inr r
  · exact .inr (Eq.mp (congrArg (Single (repair e)) (rewired e h).1) s.rev)
  · exact .inr ((rewired e h).2 ▸ r.rev)

theorem no_new_duplicate (t : NoLoop g a) (u : P.Port) (q : Single g u) :
    Single (repair e) u := by
  rcases safe_side e h t u with f|f
  · intro y p r
    rcases safe_side e h t y with b|b
    · rw [f,b] at r; exact q y p r
    · exact (b u p.symm r.symm).symm
  exact f

theorem companion {y : P.Port} (t : NoLoop g a) (yu : y ≠ a) (y1 : y.1 = a.1) :
    P.partner (repair e) y = P.partner g y := by
  exact unchanged e yu (fun z => t ((congrArg Sigma.fst z).symm.trans y1))
    (fun z => h.ac (y1.symm.trans (congrArg Sigma.fst z)))
    (fun z => h.ad (y1.symm.trans (congrArg Sigma.fst z)))

end Types.Parts
end GaussianWave
end

/-! A uniform lower bound on the number of switches at a prescribed port. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

variable {P} (g : Shuffle P.color)

theorem cage_card (a : P.Port) : (cage g a).card ≤ card B.Address + 1 := by
  refine (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans ?_) 1)
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn P.address (fun _ _ => Finset.mem_univ _)
  intro y u z v t
  exact P.port_ext ((Finset.mem_filter.mp u).2.trans (Finset.mem_filter.mp v).2.symm) t

theorem guard_card (a : P.Port) : (guardSites g a).card ≤ 2 * (card B.Address + 1) := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (cage_card g _) (cage_card g _))

theorem prohibited (s : Finset P.Site) (f : P.Port → P.Port) (u : Function.Injective f) :
    (Finset.univ.filter (fun c => (f c).1 ∈ s)).card ≤ s.card * card B.Address := by
  rw [← Finset.card_univ,← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun i => ((f i).1,P.address (f i)))
  · exact fun i hi => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2,Finset.mem_univ _⟩
  intro i _ j _ t
  exact u (P.port_ext (congrArg Prod.fst t) (congrArg Prod.snd t))

def donors (a : P.Port) :=
  Finset.univ.filter fun c => P.color (P.partner g a) = P.color c ∧ Distant g a c

def donorCost (B : Types I) := 4 * (card B.Address + 1) * card B.Address

theorem donor_count (a : P.Port) {δ : ℝ} (h : ∀ i, δ ≤ B.w i) :
    δ * P.N ≤ (donors g a).card + (donorCost B : ℝ) := by
  let s := guardSites g a
  let A := Finset.univ.filter fun c : P.Port => c.1 ∈ s
  let R := Finset.univ.filter fun c => (P.partner g c).1 ∈ s
  have e : (Finset.univ.filter (fun c => P.color c = P.color (P.partner g a))) ⊆
      donors g a ∪ (A ∪ R) := by
    intro c hc
    by_cases v : c.1 ∈ s
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩))
    by_cases w : (P.partner g c).1 ∈ s
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hc).2.symm,⟨v,w⟩⟩)
  have m : A.card ≤ s.card * card B.Address := prohibited s id Function.injective_id
  have r : R.card ≤ s.card * card B.Address := prohibited s _ (P.draw g).back.injective
  have b : (A ∪ R).card ≤ donorCost B := by
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add m r).trans ?_)
    have t := Nat.mul_le_mul_right (card B.Address) (guard_card g a)
    change s.card * _ ≤ _ at t
    unfold donorCost
    nlinarith
  refine (P.occupied h (P.partner g a)).trans ?_
  rw [Counting.count,Fintype.card_subtype]
  exact_mod_cast (Finset.card_le_card e).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left b _))

end Types.Parts
end GaussianWave
end

/-!
# Counting switches with bounded multiplicity

The new partner of the designated port reveals the donor. Its former partner
is recovered from the site of the edge parallel to it and one address.
For a loop only the designated site and an address are needed.
-/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

variable {P} (g : Shuffle P.color)

def FreeAt (k : Bool) (a : P.Port) : Prop := if k then Single g a else NoLoop g a
def Passed (k : Bool) (s : Finset P.Port) : Prop :=
  (k = true → ∀ u, NoLoop g u) ∧ ∀ a ∈ s, FreeAt g k a

variable {g} {k : Bool} {s : Finset P.Port} {a c : P.Port}

theorem Passed.after (p : Passed g k s) (e : P.color (P.partner g a) = P.color c)
    (h : Distant g a c) : Passed (repair e) k s := by
  refine ⟨fun b u => no_new_loop e h u (p.1 b u),fun u hu => ?_⟩
  have w := p.2 u hu
  unfold FreeAt at w ⊢
  split at w
  · next t => rw [if_pos t]; exact no_new_duplicate e h (p.1 t a) u w
  · next t => rw [if_neg t]; exact no_new_loop e h u w

def Flagged (s : Finset P.Port) (k : Bool) (a : P.Port) (g : Shuffle P.color) :=
  Passed g k s ∧ ¬FreeAt g k a

theorem Flagged.witness (p : Flagged s k a g) :
    ∃ y : P.Port, y.1 = a.1 ∧
      ∀ c : P.Port, ∀ e : P.color (P.partner g a) = P.color c, Distant g a c →
        (P.partner g a).1 = if k then (P.partner (repair e) y).1 else a.1 := by
  obtain ⟨hp,hu⟩ := p
  unfold FreeAt at hu
  split at hu
  · next t =>
    unfold Single at hu
    push_neg at hu
    obtain ⟨y,l,v,r⟩ := hu
    refine ⟨y,l,fun c e d => ?_⟩
    rw [if_pos t,companion e d (hp.1 t a) r l,v]
  · next t =>
    exact ⟨a,rfl,fun _ _ _ => by rw [if_neg t];exact not_ne_iff.mp hu⟩

abbrev Trouble (s : Finset P.Port) (k : Bool) (a : P.Port) :=
  {g // Flagged s k a g}

abbrev Exchanges (s : Finset P.Port) (k : Bool) (a : P.Port) :=
  Σ v : Trouble s k a, ↥(donors v.val a)

def Exchanges.wire (m : Exchanges s k a) : P.color (P.partner m.1.val a) = P.color m.2.val :=
  (Finset.mem_filter.mp m.2.property).2.1

theorem Exchanges.dist (m : Exchanges s k a) : Distant m.1.val a m.2.val :=
  (Finset.mem_filter.mp m.2.property).2.2

def repairMap (m : Exchanges s k a) :
    {r : Shuffle P.color // Passed r k s} × B.Address × B.Address :=
  (⟨repair m.wire,m.1.property.1.after m.wire m.dist⟩, P.address m.1.property.witness.choose,
    P.address (P.partner m.1.val a))

theorem repair_injective : Function.Injective (repairMap (s := s) (a := a) (k := k)) := by
  intro m n t
  have u : repair m.wire = repair n.wire := congrArg (fun z => z.1.val) t
  have v : m.2.val = n.2.val := (rewired m.wire m.dist).1.symm.trans
    ((congrArg (fun r => P.partner r a) u).trans (rewired n.wire n.dist).1)
  obtain ⟨x,X⟩ := m.1.property.witness.choose_spec
  obtain ⟨y,Y⟩ := n.1.property.witness.choose_spec
  have l := P.port_ext (x.trans y.symm) (congrArg (fun z => z.2.1) t)
  have b : P.partner m.1.val a = P.partner n.1.val a := by
    refine P.port_ext ?_ (congrArg (fun z => z.2.2) t)
    rw [X _ m.wire m.dist,Y _ n.wire n.dist,u,l]
  have q : m.1.val = n.1.val := by
    have eq : trans P.color m.wire = trans P.color n.wire := by
      unfold Config.trans
      apply congrArg
      apply Subtype.ext
      exact congrArg₂ (fun i j : P.Port => @Equiv.swap _ (fun _ _ => Classical.propDecidable _) i j) b v
    unfold repair at u
    rw [eq] at u
    exact (trans P.color n.wire).injective u
  exact Sigma.ext (Subtype.ext q) (by
    obtain ⟨m,i⟩ := m
    obtain ⟨n,j⟩ := n
    change m.val = n.val at q
    have w : m = n := Subtype.ext q
    subst n
    exact heq_of_eq (Subtype.ext v))

def passing (k : Bool) (s : Finset P.Port) : Finset (Shuffle P.color) :=
  Finset.univ.filter fun g => Passed g k s

theorem switched_bound (s : Finset P.Port) (k : Bool) (a : P.Port)
    {δ : ℝ} (h : ∀ i, δ ≤ B.w i) :
    (card (Trouble s k a) : ℝ) * (δ * P.N - donorCost B) ≤
      (passing k s).card * ((card B.Address : ℝ) * card B.Address) := by
  have q := Fintype.card_le_of_injective _ (repair_injective (s := s) (k := k) (a := a))
  simp only [Exchanges,card_sigma,Fintype.card_coe,card_prod] at q
  rw [Fintype.card_subtype] at q
  calc
    _ = ∑ _ : Trouble s k a, (δ * P.N - donorCost B) := by
       rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ ∑ v : Trouble s k a, ((donors v.val a).card : ℝ) :=
       Finset.sum_le_sum fun v _ => sub_le_iff_le_add.mpr (donor_count v.val a h)
    _ ≤ _ := by unfold passing Types.Address; rw [card_prod]; exact_mod_cast q

theorem passing_diff (s : Finset P.Port) (k : Bool) (a : P.Port) :
    (passing k s).card = (passing k (insert a s)).card + card (Trouble s k a) := by
  have w : passing k (insert a s) = (passing k s).filter (fun g => FreeAt g k a) := by
    ext g
    simp [passing,Passed]
    tauto
  have t : (passing k s).filter (fun g => ¬ FreeAt g k a) =
      Finset.univ.filter (Flagged s k a) := by
    ext g
    simp [passing,Flagged]
  unfold Trouble
  rw [w,Fintype.card_subtype,←t]
  exact (Finset.filter_card_add_filter_neg_card_eq_card (s := passing k s) (fun g => FreeAt g k a)).symm

end Types.Parts
end GaussianWave
end

/-! Accumulating losses in the loop and multiplicity restrictions. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

variable {P} (g : Shuffle P.color)

theorem exp_one_loss (x : ℝ) (p : 0 ≤ x) (h : x ≤ 1/2) :
    Real.exp (-(2*x)) ≤ 1 - x := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have t := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) (show 0 ≤ 1-x by linarith)
  nlinarith [mul_nonneg p (show 0 ≤ 1/2-x by linarith)]

variable {δ : ℝ} (h : ∀ i, δ ≤ B.w i)
def entropyLoss (B : Types I) (δ : ℝ) := 2 * (card B.Address : ℝ) * card B.Address / δ

theorem restriction {A H L K x : ℝ}
    (a : 0 ≤ A) (v : 0 < L) (u : A * K = A * x * L)
    (p : 0 ≤ x) (sx : x ≤ 1/2) (t : H * L ≤ A * K) :
    Real.exp (-(2*x)) * A ≤ A - H := by
  have q := le_of_mul_le_mul_right (t.trans_eq u) v
  nlinarith [mul_le_mul_of_nonneg_right (exp_one_loss x p sx) a]

variable (P) (d : 0 < δ) (l : 2 * (donorCost B : ℝ) ≤ δ * P.N)
  (t : entropyLoss B δ / P.N ≤ 1/2)
include h d l t
theorem pass_step (s : Finset P.Port) (k : Bool) (a : P.Port) :
    Real.exp (-(2 * (entropyLoss B δ / P.N))) * (passing k s).card ≤
      ((passing k (insert a s)).card : ℝ) := by
  have v := switched_bound s k a h
  have z : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  have y : 0 < δ * P.N / 2 := by positivity
  have w := restriction (A := ((passing k s).card : ℝ)) (Nat.cast_nonneg _) y
    (K := (card B.Address:ℝ) * card B.Address)
    (by unfold entropyLoss; field_simp) (by unfold entropyLoss; positivity) t
    ((mul_le_mul_of_nonneg_left (show δ * P.N / 2 ≤ δ * P.N - donorCost B by linarith)
      (Nat.cast_nonneg _)).trans v)
  have m := congrArg (Nat.cast (R := ℝ)) (passing_diff s k a)
  push_cast at m
  linarith

theorem pass_rate (k : Bool) (s : Finset P.Port) :
    Real.exp (s.card * (-(2 * (entropyLoss B δ / P.N)))) *
      (passing k (∅ : Finset P.Port)).card ≤ ((passing k s).card : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s u ih =>
    rw [Finset.card_insert_of_notMem u,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Real.exp_add,mul_comm (Real.exp _),mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (pass_step P h d l t s k a)

set_option maxHeartbeats 700000 in
theorem simplicity_lower :
    Real.exp (-(4 * entropyLoss B δ * B.maxDegree)) ≤
      (draws P.color).prob SimpleDraw := by
  have u := pass_rate P h d l t false Finset.univ
  have v := pass_rate P h d l t true Finset.univ
  have w : passing false (∅ : Finset P.Port) = Finset.univ := by
    ext g; simp [passing,Passed]
  have j : passing false (Finset.univ : Finset P.Port) = passing true ∅ := by
    ext g; simp [passing,Passed,FreeAt]
  have q : passing true (Finset.univ : Finset P.Port) =
      Finset.univ.filter (fun g : Shuffle P.color => SimpleDraw g) := by
    ext g; simp [passing,Passed,FreeAt,SimpleDraw]
  rw [j,w,Finset.card_univ,Finset.card_univ] at u
  rw [q,Finset.card_univ] at v
  unfold draws
  rw [Law.prob_uniform,le_div_iff₀ (Nat.cast_pos.mpr (shuffle_pos P.color))]
  have x := (mul_le_mul_of_nonneg_left u (Real.exp_pos _).le).trans v
  rw [← mul_assoc,← Real.exp_add] at x
  refine le_trans ?_ x
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  have hb : (card P.Port:ℝ) ≤ P.N * (B.maxDegree:ℝ) := by exact_mod_cast P.port_bound
  have hn : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  have he : 0 ≤ entropyLoss B δ := by unfold entropyLoss; positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb he]

omit h d l t in
theorem simplicity (B : Types I) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ P : B.Parts, N₀ ≤ P.N →
      c ≤ (draws P.color).prob SimpleDraw := by
  obtain ⟨δ,d,h⟩ := B.weight_floor
  obtain ⟨n,u⟩ := exists_nat_ge (max (2 * (donorCost B : ℝ) / δ) (2 * entropyLoss B δ))
  refine ⟨_,Real.exp_pos _,n,fun P p => simplicity_lower P h d ?_ ?_⟩
  · exact (div_le_iff₀' d).mp ((le_max_left _ _).trans (u.trans (by exact_mod_cast p)))
  · rw [div_le_iff₀ (Nat.cast_pos.mpr P.size)]
    have j := (le_max_right _ _).trans (u.trans (show (n:ℝ) ≤ P.N by exact_mod_cast p))
    linarith

end Types.Parts
end GaussianWave
end

/-! Coupling fresh orders across one switch. This argument also applies
to noninjective balls. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

variable {P} (g : Shuffle P.color)

open Sampling
variable {D : TypedTree B V} {x y r : V} {a b : P.Port}
  (e : P.color a = P.color b) (A : P.Chart D r) (s : V → P.Orders)

theorem across_same (h : D.graph.Adj x y) (X : P.Chart D x) (u : P.Orders)
    (v : incoming g X h = incoming (trans P.color e g) X h) :
    nextMarked g X h u = nextMarked (trans P.color e g) X h u := by
  have q : (next_chart g X h u).choose = (next_chart (trans P.color e g) X h u).choose :=
    choose_eq _ _ (congrArg (P.rotate u) v)
  unfold nextMarked
  rw [q]
  where
  choose_eq (p q : P.Port) (e : p = q)
    {u : ∃ Y : P.Chart D y, Y.port h.symm = p ∧ Y.Aligned (some ⟨x,h.symm⟩)}
    {v : ∃ Y : P.Chart D y, Y.port h.symm = q ∧ Y.Aligned (some ⟨x,h.symm⟩)} :
      u.choose = v.choose := by subst q; rfl

theorem fresh_stable {k : ℕ} (d : ∀ y ∈ D.ball r k,
    (markedCover g A s).map y ≠ a.1 ∧ (markedCover g A s).map y ≠ b.1) :
    Set.EqOn (markedCover g A s).map (markedCover (trans P.color e g) A s).map (D.ball r k) := by
  suffices w : ∀ m y, D.depth y r = m → m ≤ k →
      followMarks g A s y = followMarks (trans P.color e g) A s y by
    intro y v
    exact congrArg Chart.atSite (w _ y rfl (by rw [D.depth_comm]; exact v))
  intro m
  induction m with
  | zero =>
    intro y u _
    obtain rfl := D.depth_zero.mp u
    rw [startMarks,startMarks]
  | succ n ih =>
    intro y u hy
    obtain ⟨j,w⟩ := D.depth_first (x := y) (z := r) (by intro q; simp [q] at u)
    have h := (D.nbr_adj y j).symm
    have q := d y (by show D.depth r y ≤ k; rw [D.depth_comm,u]; exact hy)
    have t := d (D.nbr y j) (by show D.depth r _ ≤ k; rw [D.depth_comm];omega)
    rw [descendMarks g A s h w,descendMarks _ A s h w,← ih _ (by omega) (by omega)]
    apply across_same
    apply Eq.symm
    apply trans_mate _ _ _ t
    change (followMarks g A s y).atSite ≠ _ ∧ (followMarks g A s y).atSite ≠ _ at q
    rwa [descendMarks g A s h w,next_site] at q

variable (D : TypedTree B V) (E : Expanding B) (k : ℕ) (i : I)

theorem fixed_trace (v : Fin (P.n i)) (s : P.FreshTable D E k i)
    (u : ¬ touched D E k i g a.1 v) (w : ¬ touched D E k i g b.1 v) :
    P.markedTrace D E k i g v s = P.markedTrace D E k i (trans P.color e g) v s := by
  let X := P.chart D ⟨i,v⟩ (D.root_type E i)
  let L := markedCover g X (P.expandTable D E k i s)
  let U := (P.star_lift D E i g v).choose
  have p : L.map (D.root E i) = U.map (D.root E i) :=
    (marked_root _ _ _).trans (P.star_lift D E i g v).choose_spec.2.1.symm
  have q : ∀ y ∈ D.ball (D.root E i) k, L.map y ≠ a.1 ∧ L.map y ≠ b.1 := by
    intro y hy
    obtain ⟨z,hz,r⟩ := L.same_ball U p k ⟨y,hy,rfl⟩
    exact ⟨fun t => u ⟨⟨z,hz⟩,r.trans t⟩,fun t => w ⟨⟨z,hz⟩,r.trans t⟩⟩
  exact funext fun y => fresh_stable g e X _ q y.property

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

abbrev Readings (Y : Type) [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] :=
  ∀ i : I, ProbabilityMeasure (Fin (card (region D E k i)) → Y)

def readBall (f : P.Site → Y) (z : Fin (P.n i) × P.FreshTable D E k i) :=
  f ∘ P.markedTrace D E k i g z.1 z.2 ∘ (equivFin (region D E k i)).symm

def readings (f : P.Site → Y) : Readings D E k Y :=
  fun i => uniformImage (P.fresh_total D E k i) (readBall g D E k i f)

def readLP : Readings D E k Y ≃ₜ (∀ i : I,
    LevyProkhorov (ProbabilityMeasure (Fin (card (region D E k i)) → Y))) :=
  Homeomorph.piCongrRight fun _ => homeomorph_probabilityMeasure_levyProkhorov

theorem fresh_lipschitz (f : P.Site → Y) :
    dist (readLP D E k (readings g D E k f))
      (readLP D E k (readings (trans P.color e g) D E k f)) ≤ switchCost D E k / P.N := by
  apply (dist_pi_le_iff (div_nonneg (switch_nonneg D E k) (by positivity))).mpr
  intro i
  have m : 2 * reachCost D E k i ≤ switchCost D E k :=
    Finset.single_le_sum (f := fun j => 2 * reachCost D E k j)
      (fun j _ => mul_nonneg (by norm_num) (reach_nonneg D E k j)) (Finset.mem_univ i)
  refine le_trans ?_ (div_le_div_of_nonneg_right m (Nat.cast_nonneg _))
  apply lp_couple (P.fresh_total D E k i) (readBall g D E k i f)
    (readBall (trans P.color e g) D E k i f)
  let U := Law.uniform (P.root_pos i)
  rw [Law.prob,LawUniform_prod (P.root_pos i) (P.fresh_pos D E k i),two_mul,add_div]
  refine le_trans ?_ ((Law.avg_const (Law.uniform (P.fresh_pos D E k i)) _).le)
  apply Law.mono
  intro s
  refine le_trans ?_ (add_le_add (touched_rate D E k i g a.1) (touched_rate D E k i g b.1))
  unfold Law.prob
  rw [← map_add]
  apply U.mono
  intro v
  simp only [Pi.add_apply]
  split_ifs <;> try norm_num
  next p u w =>
    have q := fixed_trace g e D E k i v s u w
    exact (p (by unfold readBall; simp only [q])).elim

end Types.Parts
end GaussianWave
end

/-! Exponential bounded differences for shuffles. The proof uses a
small-parameter Laplace bound at each successive exposure. -/
noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

namespace Config
variable {A C : Type} [Fintype A] {c : A → C}

theorem finite_mgf (Q : Law A) (f : A → ℝ) {t b L : ℝ}
    (h : ∀ x, |f x - b| ≤ L) (u : |t| * (2*L) ≤ 1) :
    Q.mean (fun x => Real.exp (t * f x)) ≤ Real.exp (t * Q.mean f + (t*L)^2) := by
  have v : |Q.mean f - b| ≤ L := by
    rw [← Q.avg_const b,← map_sub]
    exact Types.Parts.law_abs _ _ h
  have r : Q.mean (fun x => (f x - Q.mean f)^2) ≤ L^2 := by
    have d : Q.mean (fun x => (f x - b)^2) ≤ L^2 := by
      refine le_trans (Q.mono ?_) (Q.avg_const _).le
      exact fun x => sq_le_sq' (abs_le.mp (h x)).1 (abs_le.mp (h x)).2
    rw [sq_avg] at d ⊢
    nlinarith [sq_nonneg (Q.mean f - b)]
  let z := fun x => t * (f x - Q.mean f)
  have y : Q.mean z = 0 := by
    unfold z
    rw [Law.mean_const_mul,show (fun x => f x - Q.mean f) = f - (fun _ => Q.mean f) by rfl,
      map_sub,Q.avg_const,sub_self,mul_zero]
  have m : Q.mean (fun x => Real.exp (z x)) ≤ Real.exp ((t*L)^2) := by
    refine le_trans (Q.mono (g := (fun _ => 1) + z + (fun x => (z x)^2)) ?_) ?_
    · intro x
      have a : |z x| ≤ 1 := by
        unfold z
        rw [abs_mul]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)) u
        rw [two_mul]
        exact (abs_sub_le _ b _).trans (add_le_add (h _) (by rwa [abs_sub_comm]))
      simp only [Pi.add_apply]
      linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le a)).2]
    · rw [map_add,map_add,Q.avg_const,y,add_zero]
      have d : Q.mean (fun x => (z x)^2) ≤ (t*L)^2 := by
        simp only [z,mul_pow,Law.mean_const_mul]
        exact mul_le_mul_of_nonneg_left r (sq_nonneg _)
      linarith [Real.add_one_le_exp ((t*L)^2)]
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m (Real.exp_pos _).le)
  rw [← Law.mean_const_mul]
  apply Q.mono
  intro i
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by unfold z; ring))

variable {f : Shuffle c → ℝ} {L t : ℝ} {S : Finset A} {x : A}

theorem smooth_exp (a : x ∉ S) (h : SwitchBound f L) (u : |t| * (2*L) ≤ 1) (p : Shuffle c) :
    smooth a (fun i => Real.exp (t * f i)) p ≤ Real.exp ((t*L)^2) *
      Real.exp (t * smooth a f p) := by
  rw [mul_comm,← Real.exp_add]
  exact finite_mgf (expose c S x a) _ (b := f p) (fun y => h p _ _ y.property.2) u

theorem Depends.laplace (h : Depends f S) (s : SwitchBound f L) (u : |t| * (2*L) ≤ 1) :
    (draws c).mean (fun p => Real.exp (t * f p)) ≤
      Real.exp (t * (draws c).mean f + S.card * (t*L)^2) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    let q : Shuffle c := ⟨Equiv.refl _,fun _ => rfl⟩
    have r : f = fun _ => f q := funext fun i => h i q (by simp)
    rw [r,Law.avg_const,Law.avg_const]
    simp
  | @insert x S a ih =>
    have d := ih (h.smooth a) (s.smooth a)
    have r := (draws c).mono (smooth_exp a s u)
    rw [smooth_mean,Law.mean_const_mul] at r
    rw [smooth_mean] at d
    refine r.trans ((mul_le_mul_of_nonneg_left d (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,Finset.card_insert_of_notMem a,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (congrArg Real.exp (by ring))

theorem SwitchBound.laplace (s : SwitchBound f L) (u : |t| * (2*L) ≤ 1) :
    (draws c).mean (fun p => Real.exp (t * f p)) ≤
      Real.exp (t * (draws c).mean f + card A * (t*L)^2) := by
  have v : Depends f Finset.univ := by
    intro p q h
    have e : p.val.symm = q.val.symm := Equiv.ext fun i => h i (Finset.mem_univ i)
    exact congrArg f (Subtype.ext (Equiv.symm_bijective.injective e))
  simpa only [Finset.card_univ] using v.laplace s u

theorem SwitchBound.one_tail (s : SwitchBound f L) (u : |t| * (2*L) ≤ 1) (b : ℝ) :
    (draws c).prob (fun g => b ≤ t * (f g - (draws c).mean f)) ≤
      Real.exp (card A * (t*L)^2 - b) := by
  have q := (draws c).markov (f := fun i => Real.exp (t * f i))
    (fun _ => (Real.exp_pos _).le) (fun g => b ≤ t * (f g - (draws c).mean f))
    (b := Real.exp (b + t * (draws c).mean f))
    (fun i h => Real.exp_le_exp.mpr (by linarith))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (b + t * (draws c).mean f))
  rw [← Real.exp_add]
  exact q.trans ((s.laplace u).trans (Real.exp_le_exp.mpr (by linarith)))

theorem SwitchBound.two_tail (s : SwitchBound f L) (p : 0 < t)
    (u : t * (2*L) ≤ 1) (b : ℝ) :
    (draws c).prob (fun g => b ≤ |f g - (draws c).mean f|) ≤
      2 * Real.exp (card A * (t*L)^2 - t*b) := by
  have v := s.one_tail (t := t) (by rwa [abs_of_pos p]) (t*b)
  have w := s.one_tail (t := -t) (by rwa [abs_neg,abs_of_pos p]) (t*b)
  rw [neg_mul,neg_sq] at w
  rw [two_mul]
  refine le_trans ?_ (add_le_add v w)
  unfold Law.prob
  rw [← map_add]
  apply Law.mono
  intro g
  simp only [Pi.add_apply]
  have q : b ≤ |f g - (draws c).mean f| → b ≤ f g - (draws c).mean f ∨
      b ≤ -(f g - (draws c).mean f) := le_abs.mp
  split_ifs <;> norm_num
  all_goals rcases q (by assumption) with h|h <;> nlinarith

end Config
end GaussianWave
end

/-! Uniform exponential tails at every fixed accuracy for Lipschitz graph observables. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

theorem scaled_tail {M N L b K : ℝ} (n : 0 < N) (p : 0 < b) (d : 0 < K)
    (u : 2*L ≤ K) (v : 2*M*L^2 / b ≤ K) :
    N/K * (2*(L/N)) ≤ 1 ∧
    N*M * (N/K * (L/N))^2 - N/K * b ≤ -(b/(2*K))*N := by
  have y := (div_le_iff₀ p).mp v
  constructor
  · field_simp; exact u
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left y n.le]

theorem exp_concentration (B : Types I) (L : ℝ) {b : ℝ} (p : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ ∀ (P : B.Parts) (f : Shuffle P.color → ℝ), SwitchBound f (L/P.N) →
      (draws P.color).prob (fun g => b ≤ |f g - (draws P.color).mean f|) ≤
        2 * Real.exp (-r * P.N) := by
  let K := max 1 (max (2*L) (2*(B.maxDegree:ℝ)*L^2/b))
  have d : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨b/(2*K),by positivity,fun P f h => ?_⟩
  have z := Nat.cast_pos (α := ℝ) |>.mpr P.size
  obtain ⟨u,w⟩ := scaled_tail z p d ((le_max_left _ _).trans (le_max_right _ _))
    (M := B.maxDegree) ((le_max_right _ _).trans (le_max_right _ _))
  have m : (card P.Port:ℝ) ≤ P.N * (B.maxDegree:ℝ) := by exact_mod_cast P.port_bound
  refine (h.two_tail (div_pos z d) u b).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by norm_num))
  exact (sub_le_sub (mul_le_mul_of_nonneg_right m (sq_nonneg _)) le_rfl).trans w

end Types.Parts
end GaussianWave
end

/-! A summable metric for all radii, with a uniform switch bound. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling
variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

abbrev Marginals (D : TypedTree B V) (E : Expanding B) (Y : Type)
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] :=
  ∀ k, Readings D E k Y

def readAll (g : Shuffle P.color) (f : P.Site → Y) : Marginals D E Y :=
  fun k => readings g D E k f

variable (X Z : Marginals D E Y)
def radiusFactor (k : ℕ) := (1/2:ℝ)^k / (1 + switchCost D E k)

theorem radius_pos (k : ℕ) : 0 < radiusFactor D E k := by
  have := switch_nonneg D E k
  unfold radiusFactor
  positivity

def ballGap (k : ℕ) := radiusFactor D E k *
  dist (readLP D E k (X k)) (readLP D E k (Z k))

def fullGap := ∑' k, ballGap D E X Z k

theorem gap_nn (k : ℕ) : 0 ≤ ballGap D E X Z k :=
  mul_nonneg (radius_pos D E k).le dist_nonneg

theorem dist_limit (a b : ProbabilityMeasure Y) :
    dist (homeomorph_probabilityMeasure_levyProkhorov a)
      (homeomorph_probabilityMeasure_levyProkhorov b) ≤ 1 := by
  change levyProkhorovDist (a : Measure Y) (b : Measure Y) ≤ (1:ℝ)
  refine levyProkhorovDist_le_of_forall_le _ _ zero_le_one ?_
  intro ε S v m
  have h : (a : Measure Y) S ≤ 1 := by
    rw [← measure_univ (μ := (a : Measure Y))]
    exact measure_mono (Set.subset_univ _)
  have w : (1 : ENNReal) ≤ ENNReal.ofReal ε := by simpa using ENNReal.ofReal_le_ofReal v.le
  exact h.trans (w.trans (le_add_self))

theorem gap_bound (k : ℕ) : ‖ballGap D E X Z k‖ ≤ (1/2:ℝ)^k := by
  rw [Real.norm_eq_abs,abs_of_nonneg (gap_nn D E X Z k)]
  have u : dist (readLP D E k (X k)) (readLP D E k (Z k)) ≤ 1 := by
    apply (dist_pi_le_iff zero_le_one).mpr
    intro i
    exact dist_limit (X k i) (Z k i)
  have t := switch_nonneg D E k
  refine (mul_le_of_le_one_right (radius_pos D E k).le u).trans ?_
  exact div_le_self (by positivity) (by linarith)

theorem gap_sum : Summable (ballGap D E X Z) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (gap_bound D E X Z)

theorem full_nonneg : 0 ≤ fullGap D E X Z := tsum_nonneg (gap_nn D E X Z)

theorem full_continuous : Continuous (fun U : Marginals D E Y => fullGap D E U Z) := by
  refine continuous_tsum (u := fun n => (1/2:ℝ)^n) (f := fun k U => ballGap D E U Z k) ?_
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun n U => gap_bound D E U Z n)
  exact fun k => continuous_const.mul
    (((readLP D E k).continuous.comp (continuous_apply k)).dist continuous_const)

theorem full_zero : fullGap D E X X = 0 := by simp [fullGap,ballGap]

theorem full_limit {U : ℕ → Marginals D E Y} :
    Tendsto U atTop (𝓝 Z) ↔ Tendsto (fun n => fullGap D E (U n) Z) atTop (𝓝 0) := by
  constructor
  · intro h
    have t := (full_continuous D E Z).continuousAt.tendsto.comp h
    rw [full_zero] at t
    exact t
  intro h
  apply tendsto_pi_nhds.mpr
  intro k
  let H := readLP (Y := Y) D E k
  have t := h.div_const (radiusFactor D E k)
  rw [zero_div] at t
  have d : Tendsto (fun n => H (U n k)) atTop (𝓝 (H (Z k))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => dist_nonneg)
    exact fun n => (le_div_iff₀' (radius_pos D E k)).mpr
      ((gap_sum D E (U n) Z).le_tsum k (fun j _ => gap_nn _ _ _ _ j))
  simpa using (H.symm.continuous.tendsto _).comp d

end Types.Parts
end GaussianWave
end

/-! One statistic for existence of labelings at all radii. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling
variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

variable (X : Marginals D E Y) (g : Shuffle P.color) {a b : P.Port} (e : P.color a = P.color b)

theorem full_add (L M : Marginals D E Y) :
    fullGap D E L X ≤ fullGap D E M X + fullGap D E L M := by
  unfold fullGap
  rw [← (gap_sum D E M X).tsum_add (gap_sum D E L M)]
  refine (gap_sum D E L X).tsum_le_tsum ?_ ((gap_sum D E M X).add (gap_sum D E L M))
  intro k
  unfold ballGap
  rw [←mul_add,add_comm]
  exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (radius_pos D E k).le

theorem full_comm (L : Marginals D E Y) : fullGap D E L X = fullGap D E X L := by
  apply tsum_congr
  intro k
  exact congrArg (radiusFactor D E k * ·) (dist_comm _ _)

theorem full_lipschitz (f : P.Site → Y) :
    fullGap D E (P.readAll D E g f) (P.readAll D E (trans P.color e g) f) ≤ 2 / P.N := by
  have t := (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).div_const (P.N:ℝ)
  refine ((gap_sum _ _ _ _).tsum_le_tsum (fun k => ?_) t).trans ?_
  swap
  · rw [tsum_div_const,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  unfold ballGap
  refine (mul_le_mul_of_nonneg_left (fresh_lipschitz g e D E k f) (radius_pos D E k).le).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have u := switch_nonneg D E k
  rw [radiusFactor,div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [show (0:ℝ) ≤ (1/2:ℝ)^k by positivity])

variable [Nonempty Y]
theorem full_approx : ∃ f : P.Site → Y, ∀ v,
    fullGap D E (P.readAll D E g f) X ≤ fullGap D E (P.readAll D E g v) X + 1/P.N :=
  near_min (fun f => fullGap D E (P.readAll D E g f) X)
    (fun _ => full_nonneg _ _ _ _) (one_div_pos.mpr (Nat.cast_pos.mpr P.size))

def realizeAll := (P.full_approx D E X g).choose
def attainable := fullGap D E (P.readAll D E g (P.realizeAll D E X g)) X

theorem attain_bound (f : P.Site → Y) :
    P.attainable D E X g ≤ fullGap D E (P.readAll D E g f) X + 1/P.N :=
  (P.full_approx D E X g).choose_spec f

theorem attain_nn : 0 ≤ P.attainable D E X g := full_nonneg D E _ X

theorem attainable_switch : SwitchBound (fun g => P.attainable D E X g) (3/P.N) := by
  intro p a b u
  let q := trans P.color u p
  have h (f : P.Site → Y) := full_lipschitz D E P p u f
  have r := P.attain_bound D E X p (P.realizeAll D E X q)
  have t := P.attain_bound D E X q (P.realizeAll D E X p)
  have x := full_add D E X (P.readAll D E p (P.realizeAll D E X q))
    (P.readAll D E q (P.realizeAll D E X q))
  have y := full_add D E X (P.readAll D E q (P.realizeAll D E X p))
    (P.readAll D E p (P.realizeAll D E X p))
  rw [full_comm _ _ (P.readAll D E p _)] at y
  have m : (3:ℝ)/P.N = 2/P.N + 1/P.N := by rw [← add_div]; norm_num
  rw [abs_le,m]
  change -_ ≤ P.attainable D E X q - P.attainable D E X p ∧ _
  have bq := h (P.realizeAll D E X q)
  have bp := h (P.realizeAll D E X p)
  dsimp only [q] at bq bp r t x y ⊢
  unfold attainable at r t ⊢
  constructor <;> linarith

end Types.Parts
end GaussianWave
end

/-! Change of law in exponential concentration estimates. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

abbrev Experiment (Z : ℕ → B.Parts) := ∀ n, Law (Shuffle (Z n).color)

def Subexponential (Z : ℕ → B.Parts) (U : Experiment Z) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ A : Shuffle (Z n).color → Prop,
    ((U n).prob A)^2 ≤ Real.exp (r*(Z n).N) * (draws (Z n).color).prob A

variable (Z : ℕ → B.Parts) (U : Experiment Z) (g : StrictMono fun n => (Z n).N)

theorem growing (g : StrictMono fun n => (Z n).N) :
    Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp g.tendsto_atTop

theorem transfer_tail {p q r x : ℝ} (a : p^2 ≤ Real.exp (r/2*x) * q)
    (b : q ≤ 2 * Real.exp (-r*x)) : p ≤ 2 * Real.exp (-(r/4)*x) := by
  have w := a.trans (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le)
  rw [mul_left_comm,← Real.exp_add] at w
  have h : p^2 ≤ (2 * Real.exp (-(r/4)*x))^2 := by
    rw [mul_pow,← Real.exp_nat_mul]
    norm_num
    rw [show -(2 * (r/4*x)) = r/2*x + -r*x by ring]
    nlinarith [Real.exp_pos (r/2*x + -r*x)]
  exact le_of_sq_le_sq h (by positivity)

variable (d : Subexponential Z U)
include g d
theorem summable_failure (A : ∀ n, Shuffle (Z n).color → Prop)
    {r : ℝ} (p : 0 < r)
    (a : ∀ n, (draws (Z n).color).prob (A n) ≤ 2 * Real.exp (-r * (Z n).N)) :
    Summable (fun n => (U n).prob (A n)) := by
  have t : Real.exp (-(r/4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have w := (summable_geometric_of_lt_one (Real.exp_pos _).le t).mul_left 2
  refine w.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [d (r/2) (half_pos p)] with n u
  rw [Real.norm_eq_abs,abs_of_nonneg ((U n).prob_nonneg _)]
  refine (transfer_tail (u (A n)) (a n)).trans ?_
  rw [← Real.exp_nat_mul,mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (show (n:ℝ) ≤ (Z n).N by exact_mod_cast (show n ≤ (Z n).N from g.id_le n))
    (by linarith))) (by norm_num)

theorem summable_errors (f : ∀ n, Shuffle (Z n).color → ℝ) {L : ℝ}
    (s : ∀ n, SwitchBound (f n) (L/(Z n).N)) {b : ℝ} (p : 0 < b) :
    Summable fun n => (U n).prob
      (fun i => b ≤ |f n i - (draws (Z n).color).mean (f n)|) := by
  obtain ⟨r,j,w⟩ := exp_concentration B L p
  exact summable_failure Z U g d _ j (fun n => w _ _ (s n))

open Sampling Quant
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ∀ n, Ω → Shuffle (Z n).color}

theorem ae_errors (a : DrawsAs μ G U) (f : ∀ n, Shuffle (Z n).color → ℝ) {L : ℝ}
    (s : ∀ n, SwitchBound (f n) (L/(Z n).N)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n (G n ω) - (draws (Z n).color).mean (f n)) atTop (𝓝 0) := by
  let S (k n : ℕ) := {ω | (step k)⁻¹ ≤ |f n (G n ω) - (draws (Z n).color).mean (f n)|}
  have m (k : ℕ) : Summable fun n => μ.real (S k n) := by
    exact (summable_errors Z U g d f s (inv_pos.mpr (step_pos k))).congr
      fun n => (a n (fun i => (step k)⁻¹ ≤ |f n i - (draws (Z n).color).mean (f n)|)).2.symm
  have h : ∀ᵐ ω ∂μ, ∀ k, ∀ᶠ n in atTop, ω ∉ S k n := by
    refine ae_all_iff.mpr fun k => ae_eventually_notMem ?_
    have u := (m k).tsum_ofReal_ne_top
    simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at u
    exact u
  filter_upwards [h] with ω t
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨k,u⟩ := (fine.eventually (gt_mem_nhds p)).exists
  filter_upwards [t k] with n q
  rw [Real.dist_eq,sub_zero]
  exact (lt_of_not_ge q).trans u

end Types.Parts
end GaussianWave
end
