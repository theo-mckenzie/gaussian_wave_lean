import GaussianWave.Compactness

/-!
# Uniformity of the chart at a specified image site
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y z r : V} {g : Shuffle P.color}

theorem align_sigma {v : P.Site} (p q : D.graph.neighborSet x ≃ P.Out v)
    (h : ∀ i, (p i).1 = (q i).1) :
    ∃! u : P.OrderingAt v, p.trans (Equiv.sigmaCongrRight u) = q := by
  have a (i : I) (j : Fin (B.degTo v.1 i)) :
      ∃ t : Fin (B.degTo v.1 i), q (p.symm ⟨i,j⟩) = ⟨i,t⟩ := by
    have e := h (p.symm ⟨i,j⟩)
    rw [Equiv.apply_symm_apply] at e
    generalize q (p.symm ⟨i,j⟩) = w at *
    obtain ⟨b,k⟩ := w
    change i = b at e
    subst b
    exact ⟨k,rfl⟩
  choose f t using a
  have b (i) : Function.Injective (f i) := by
    intro j k e
    have m := t i j
    rw [e,← t] at m
    exact eq_of_heq (Sigma.mk.inj (p.symm.injective (q.injective m))).2
  let u : P.OrderingAt v := fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (b i))
  have s : p.trans (Equiv.sigmaCongrRight u) = q := by
    apply Equiv.ext
    intro j
    obtain ⟨⟨i,k⟩,rfl⟩ := p.symm.surjective j
    rw [Equiv.trans_apply,Equiv.apply_symm_apply]
    exact (t i k).symm
  refine ⟨u,s,?_⟩
  intro w e
  funext i
  apply Equiv.ext
  intro k
  have m := DFunLike.congr_fun (e.trans s.symm) (p.symm ⟨i,k⟩)
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply] at m
  exact eq_of_heq (Sigma.mk.inj m).2

theorem chart_match (C Y : P.Chart D x) (t : C.atSite = Y.atSite) :
    ∃ u : P.OrderingAt C.atSite, ∀ s, C.turn s = Y ↔ s C.atSite = u := by
  obtain ⟨v,h,p,a⟩ := C
  obtain ⟨w,k,q,b⟩ := Y
  change v = w at t
  subst w
  obtain ⟨u,r,f⟩ := align_sigma (P := P) p q (fun i => (a i).trans (b i).symm)
  refine ⟨u,fun s => ?_⟩
  change Chart.mk v h (p.trans (Equiv.sigmaCongrRight (s v))) _ = Chart.mk v k q _ ↔ s v = u
  constructor
  · intro e
    cases e
    exact f _ rfl
  intro e
  cases e
  congr

theorem uniform_fiber {A J : Type} [Fintype A] [Fintype J] (p : 0 < card A)
    (f : A → J) (h : ∀ x y, ∃ u : Equiv.Perm A, ∀ i, f (u i) = x ↔ f i = y) (j : J) :
    (Law.uniform p).prob (fun i => f i = j) = (card J : ℝ)⁻¹ := by
  let U := Law.uniform p
  have w (x : J) : U.prob (fun i => f i = x) = U.prob (fun i => f i = j) := by
    obtain ⟨u,a⟩ := h x j
    rw [Law.prob,← Law.uniform_reindex p u]
    simp_rw [a,Law.prob]
    rfl
  have m : (∑ x, U.prob fun i => f i = x) = 1 := by
    simp only [Law.prob,← map_sum]
    convert U.avg_const 1 using 2
    funext i
    simp [Finset.sum_apply]
  simp_rw [w] at m
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans m)

theorem lookup (v : P.Site) (u : P.OrderingAt v) :
    P.orders.prob (fun s => s v = u) = (card (P.OrderingAt v) : ℝ)⁻¹ := by
  apply uniform_fiber P.orders_pos (fun s => s v)
  intro x y
  let e (i : P.Site) : Equiv.Perm (P.OrderingAt i) :=
    if h : i = v then h.symm ▸ Equiv.swap x y else Equiv.refl _
  refine ⟨Equiv.piCongrRight e,fun i => ?_⟩
  change e v (i v) = x ↔ i v = y
  rw [show e v = Equiv.swap x y by simp [e],← Equiv.eq_symm_apply,Equiv.symm_swap,
    Equiv.swap_apply_left]

def chartWeight (D : TypedTree B V) (x : V) : ℝ :=
  (card (∀ b, Equiv.Perm (Fin (B.degTo (D.ty x) b))) : ℝ)⁻¹

theorem chance_turn (C Y : P.Chart D x) (t : C.atSite = Y.atSite) :
    P.orders.prob (fun s => C.turn s = Y) = chartWeight D x := by
  obtain ⟨u,m⟩ := chart_match C Y t
  have e := lookup (P := P) C.atSite u
  simp_rw [m]
  rw [e,chartWeight,C.typed]

end Types.Parts
end GaussianWave

end

/-!
# Uniform conditional choice after deleting the incoming port
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y z r : V} {g : Shuffle P.color}

theorem turn_inv (C : P.Chart D x) (s : P.Orders) :
    (C.turn s).turn (P.inverseOrder s) = C := by
  exact C.turn_back (P.inverseOrder s)

theorem turn_root (C A : P.Chart D x) (t : C.atSite = A.atSite) :
    P.orders.prob (fun s => A.turn (P.inverseOrder s) = C) = chartWeight D x := by
  have h (s : P.Orders) : A.turn (P.inverseOrder s) = C ↔ C.turn s = A :=
    ⟨fun e => by rw [← e,A.turn_back],fun e => by rw [← e,turn_inv]⟩
  simp_rw [h]
  exact chance_turn C A t

variable (C : P.Chart D y) (a : D.graph.Adj x y)

def sideAt (j : Fin (B.degTo C.atSite.1 (D.ty x))) :=
  (chart_side P a.symm ⟨C.atSite,D.ty x,j⟩ C.typed rfl).choose

theorem side_port (j : Fin (B.degTo C.atSite.1 (D.ty x))) :
    (sideAt C a j).port a.symm = ⟨C.atSite,D.ty x,j⟩ :=
  (chart_side P a.symm ⟨C.atSite,D.ty x,j⟩ C.typed rfl).choose_spec.1

theorem side_site (j : Fin (B.degTo C.atSite.1 (D.ty x))) :
    (sideAt C a j).atSite = C.atSite := congrArg Sigma.fst (side_port C a j)

theorem side_injective : Function.Injective (sideAt C a) := by
  intro i j e
  have q := side_port C a i
  rw [e,side_port] at q
  exact (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj q).2)).2).symm

theorem next_side (A : P.Chart D x) (e : Link (P.draw g) a A C) (s : P.Orders) :
    nextMarked g A a s = C ↔ ∃ j, C.turn s = sideAt C a j := by
  have u (j : Fin (B.degTo C.atSite.1 (D.ty x)))
      (t : P.rotate s (incoming g A a) = ⟨C.atSite,D.ty x,j⟩) :
      (next_chart g A a s).choose = sideAt C a j := choose_eq _ _ t
  constructor
  · intro h
    have p : P.rotate s (incoming g A a) = (C.turn s).port a.symm := by
      rw [Chart.turn_port]; exact congrArg (P.rotate s) e
    obtain ⟨j,r⟩ := arrange ((C.turn s).ports ⟨x,a.symm⟩)
      ((C.turn s).port_type ⟨x,a.symm⟩)
    have w : P.rotate s (incoming g A a) = ⟨C.atSite,D.ty x,j⟩ :=
      p.trans (congrArg (P.send C.atSite) r)
    refine ⟨j,?_⟩
    conv_lhs => rw [← h,nextMarked,Chart.turn_back]
    exact u j w
  rintro ⟨j,t⟩
  have w : P.rotate s (incoming g A a) = ⟨C.atSite,D.ty x,j⟩ := by
    rw [show incoming g A a = C.port a.symm from e,← Chart.turn_port,t,side_port]
  rw [nextMarked,u j w,← t,turn_inv]
  where
  arrange {v : P.Site} (p : P.Out v) (h : p.1 = D.ty x) :
      ∃ j, p = ⟨D.ty x,j⟩ := by
    obtain ⟨b,k⟩ := p
    dsimp at h
    subst b
    exact ⟨_,rfl⟩
  choose_eq (p q : P.Port) (t : p = q)
    {u : ∃ Y : P.Chart D y, Y.port a.symm = p ∧ Y.Aligned (some ⟨x,a.symm⟩)}
    {v : ∃ Y : P.Chart D y, Y.port a.symm = q ∧ Y.Aligned (some ⟨x,a.symm⟩)} :
      u.choose = v.choose := by subst q; rfl

theorem turn_child (A : P.Chart D x) (e : Link (P.draw g) a A C) :
    P.orders.prob (fun s => nextMarked g A a s = C) =
      B.degTo (D.ty y) (D.ty x) * chartWeight D y := by
  have w := fun j => chance_turn C _ (side_site C a j).symm
  have q : P.orders.prob (fun s => nextMarked g A a s = C) =
      ∑ j, P.orders.prob (fun s => C.turn s = sideAt C a j) := by
    simp only [Law.prob,← map_sum]
    apply congrArg P.orders.mean
    funext s
    simp only [Finset.sum_apply,next_side C a A e]
    by_cases p : ∃ j, C.turn s = sideAt C a j
    · rw [if_pos p]
      obtain ⟨j,b⟩ := p
      simp [b,(side_injective C a).eq_iff]
    simp only [if_neg p]
    push_neg at p
    simp [p]
  rw [q]
  simp_rw [w]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_fin,C.typed]

end Types.Parts
end GaussianWave

end

/-!
# Specifying a covering by local conditions on a finite region
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y z r : V} {g : Shuffle P.color}

structure Rooted (D : TypedTree B V) (r : V) (S : Set V) : Prop where
  root : r ∈ S
  parent : ∀ x ∈ S, x ≠ r →
    ∃ y ∈ S, D.graph.Adj y x ∧ D.depth x r = D.depth y r + 1

theorem rooted_ball {n : ℕ} (h : r ∈ D.ball z n) : Rooted D r (D.ball z n) := by
  refine ⟨h,?_⟩
  intro x hx t
  obtain ⟨i,u⟩ := D.depth_first t
  let y := D.nbr x i
  have a : D.graph.Adj y x := (D.nbr_adj _ _).symm
  refine ⟨y,?_,a,u⟩
  change D.depth x r = D.depth y r + 1 at u
  change D.depth z x ≤ n at hx
  change D.depth z r ≤ n at h
  change D.depth z y ≤ n
  by_contra! p
  have e : D.depth y z = D.depth x z + 1 := by
    have b := D.depth_move a z
    rw [D.depth_comm z y] at p
    rw [D.depth_comm z x] at hx
    omega
  have m : y ∉ (D.path z r).support := by
    intro f
    have b := D.through f
    omega
  have v : D.depth y r = D.depth x r + 1 := by
    unfold TypedTree.depth
    rw [D.redirect a e m,SimpleGraph.Walk.length_cons]
  omega

variable {S : Set V} {i : I}

def tableAt (P : B.Parts) (s : S → P.Orders) (x : V) : P.Orders :=
  if h : x ∈ S then s ⟨x,h⟩ else fun _ _ => Equiv.refl _

def Match (S : Set V) (L T : P.Cover D (P.draw g)) := ∀ x ∈ S, L.chart x = T.chart x

namespace Rooted
variable (H : Rooted D r S) (A : P.Chart D r)
    (T : P.Cover D (P.draw g))

def condition (u : S) (s : P.Orders) : Prop :=
  if h : (u : V) = r then A.turn (P.inverseOrder s) = T.chart r
  else
    let p := H.parent u u.property h
    nextMarked g (T.chart p.choose) p.choose_spec.2.1 s = T.chart u

theorem condition_root (s : P.Orders) :
    H.condition A T ⟨r,H.root⟩ s ↔ A.turn (P.inverseOrder s) = T.chart r := by
  simp [condition]

theorem describes (s : S → P.Orders) :
    Match S (markedCover g A (P.tableAt s)) T ↔ ∀ u : S, H.condition A T u (s u) := by
  have t (u : S) : P.tableAt s u = s u := dif_pos u.property
  have b : followMarks g A (P.tableAt s) r = A.turn (P.inverseOrder (s ⟨r,H.root⟩)) := by
    rw [startMarks,t ⟨r,H.root⟩]
  have c (u : S) (h : u.val ≠ r) :
      let p := H.parent u u.property h
      followMarks g A (P.tableAt s) u = nextMarked g
        (followMarks g A (P.tableAt s) p.choose) p.choose_spec.2.1 (s u) := by
    dsimp
    rw [descendMarks g A (P.tableAt s) (H.parent u u.property h).choose_spec.2.1
      (H.parent u u.property h).choose_spec.2.2,t u]
  change (∀ x ∈ S, followMarks g A (P.tableAt s) x = T.chart x) ↔ _
  constructor
  · intro m u
    unfold condition
    split
    next h =>
      have a : u = ⟨r,H.root⟩ := Subtype.ext h
      rw [a,← b,m r H.root]
    next h =>
      let p := H.parent u u.property h
      have a := m u u.property
      rw [c u h,m _ p.choose_spec.1] at a
      exact a
  intro m x hx
  suffices w : ∀ n (u : S), D.depth u r = n → followMarks g A (P.tableAt s) u = T.chart u from
    w _ ⟨x,hx⟩ rfl
  intro n
  induction n with
  | zero =>
    intro u h
    have a : u = ⟨r,H.root⟩ := Subtype.ext (D.depth_zero.mp h)
    rw [a]
    exact b.trans ((H.condition_root A T _).mp (m _))
  | succ n ih =>
    intro u h
    have q : (u : V) ≠ r := by intro e; rw [e,D.depth_self] at h; omega
    let p := H.parent u u.property q
    have e := p.choose_spec.2.2
    have z := ih ⟨p.choose,p.choose_spec.1⟩ (by dsimp; omega)
    have v := m u
    rw [condition,dif_neg q] at v
    rw [c u q,z]
    exact v
end Rooted

end Types.Parts
end GaussianWave

end

/-!
# Each prescribed covering has the same cylinder probability
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y z r : V} {g : Shuffle P.color}

theorem independent_all {A T : Type} [Fintype A] [Fintype T] [DecidableEq A]
    (p : 0 < card (A → T)) (h : 0 < card T) (f : A → T → Prop) :
    (Law.uniform p).prob (fun s => ∀ i, f i (s i)) =
      ∏ i, (Law.uniform h).prob (f i) := by
  have a (s : A → T) : (@ite ℝ (∀ i, f i (s i)) (Classical.propDecidable _) 1 0) =
      ∏ i, (if f i (s i) then (1:ℝ) else 0) := by
    split
    next t => simp [t]
    next t =>
      push_neg at t
      obtain ⟨i,m⟩ := t
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg m)).symm
  simp only [Law.prob,Law.mean_uniform,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fun,Nat.cast_pow]
  rw [Fintype.prod_sum (fun i s => if f i s then (1:ℝ) else 0)]
  exact congrArg (· / (card T:ℝ)^card A) (Finset.sum_congr rfl fun s _ => a s)

variable {S : Set V} [Fintype S] {i : I}

abbrev Inputs (P : B.Parts) (S : Set V) (i : I) := Fin (P.n i) × (S → P.Orders)

theorem table_pos (P : B.Parts) (S : Set V) [Fintype S] :
    0 < card (S → P.Orders) := card_pos_iff.mpr ⟨fun _ _ _ => Equiv.refl _⟩

theorem inputs_pos (P : B.Parts) (S : Set V) [Fintype S] (i : I) :
    0 < card (P.Inputs S i) := by
  rw [card_prod]
  exact Nat.mul_pos (P.root_pos _) (P.table_pos S)

def sampleCover (g : Shuffle P.color) (h : D.ty r = i) (w : P.Inputs S i) :=
  markedCover g (P.chart D ⟨i,w.1⟩ h) (P.tableAt w.2)

namespace Rooted
variable (H : Rooted D r S) (h : D.ty r = i) (T : P.Cover D (P.draw g))

def coeff (u : S) : ℝ :=
  if q : (u : V) = r then chartWeight D r else
    B.degTo (D.ty u) (D.ty (H.parent u u.property q).choose) * chartWeight D u

omit [Fintype S] in
theorem condition_chance (A : P.Chart D r) (e : (T.chart r).atSite = A.atSite) (u : S) :
    P.orders.prob (H.condition A T u) = H.coeff u := by
  by_cases q : (u : V) = r
  · obtain rfl : u = ⟨r,H.root⟩ := Subtype.ext q
    unfold condition coeff
    simp only [dite_true]
    exact turn_root _ _ e
  unfold condition coeff
  simp only [dif_neg q]
  exact turn_child (T.chart u) (H.parent u u.property q).choose_spec.2.1 _ (T.linked _)

def startIndex : Fin (P.n i) :=
  (P.sitesOf i).symm ⟨(T.chart r).atSite, (T.chart r).typed.symm.trans h⟩

omit [Fintype S] in
theorem index_site : (⟨i,startIndex h T⟩ : P.Site) = (T.chart r).atSite :=
  congrArg Subtype.val ((P.sitesOf i).apply_symm_apply _)

theorem chance_at (v : Fin (P.n i)) :
    (Law.uniform (P.table_pos S)).prob (fun s =>
      Match S (sampleCover g h (v,s)) T) =
      if v = startIndex h T then ∏ u, H.coeff u else 0 := by
  split
  next q =>
    subst v
    let A := P.chart D ⟨i,startIndex h T⟩ h
    change (Law.uniform (P.table_pos S)).prob (fun s =>
      Match S (markedCover g A (P.tableAt s)) T) = _
    simp_rw [H.describes A T]
    rw [independent_all (A := S) (T := P.Orders) (P.table_pos S) P.orders_pos (H.condition A T)]
    have t : (T.chart r).atSite = A.atSite := (index_site h T).symm
    exact Finset.prod_congr rfl (fun u _ => H.condition_chance T A t u)
  next q =>
    have p (s : S → P.Orders) : ¬ Match S (sampleCover g h (v,s)) T := by
      intro m
      have e := congrArg Chart.atSite (m r H.root)
      change (markedCover g (P.chart D ⟨i,v⟩ h) (P.tableAt s)).map r = _ at e
      rw [marked_root,← index_site h T] at e
      exact q (eq_of_heq (Sigma.mk.inj e).2)
    simp only [Law.prob,if_neg (p _),Law.avg_const]

theorem chance :
    (Law.uniform (P.inputs_pos S i)).prob (fun w => Match S (sampleCover g h w) T) =
      (∏ u, H.coeff u) / card (Fin (P.n i)) := by
  rw [Law.prob,LawUniform_prod (P.root_pos i) (P.table_pos S),Law.swap _
    (Law.uniform (P.root_pos i)) (fun v s => if Match S (sampleCover g h (v,s)) T then 1 else 0)]
  change (Law.uniform (P.root_pos i)).mean (fun v => (Law.uniform (P.table_pos S)).prob
    (fun s => Match S (sampleCover g h (v,s)) T)) = _
  simp_rw [H.chance_at h T]
  rw [Law.mean_uniform,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]

end Rooted

end Types.Parts
end GaussianWave

end

/-!
# Double counting the overlap of two finite samplers
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y z r : V} {g : Shuffle P.color}

section
variable {A T : Type} [Fintype A] [Fintype T] (p : 0 < card A) (q : 0 < card T)
    (R : A → T → Prop) {a b : ℝ}

theorem overlap_identity (h : ∀ t, (Law.uniform p).prob (fun j => R j t) = a)
    (u : ∀ j, (Law.uniform q).prob (R j) = b)
    (F : A → ℝ) (G : T → ℝ) (e : ∀ j t, R j t → F j = G t) :
    b * (Law.uniform p).mean F = a * (Law.uniform q).mean G := by
  let U := Law.uniform p
  let W := Law.uniform q
  let m (t : T) (j : A) := (if R j t then (1:ℝ) else 0) * F j
  have x (j) : W.mean (fun t => m t j) = b * F j := by
    rw [← u j,Law.prob]
    exact W.mean_mul_const _ _
  have y (t) : U.mean (m t) = a * G t := by
    rw [← h t,Law.prob,← U.mean_mul_const]
    apply congrArg U.mean
    funext j
    unfold m
    split
    next g => rw [e j t g]
    simp
  have w := U.swap W m
  simp_rw [x,y,Law.mean_const_mul] at w
  exact w

theorem compare_means (h : ∀ t, (Law.uniform p).prob (fun j => R j t) = a)
    (u : ∀ j, (Law.uniform q).prob (R j) = b) (good : ∃ j t, R j t)
    (F : A → ℝ) (G : T → ℝ) (e : ∀ j t, R j t → F j = G t) :
    (Law.uniform p).mean F = (Law.uniform q).mean G := by
  have d := overlap_identity p q R h u (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
  rw [Law.avg_const,Law.avg_const,mul_one,mul_one] at d
  obtain ⟨j,t,v⟩ := good
  have z : 0 < a := by
    rw [← h t,Law.prob_uniform]
    exact div_pos (Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩⟩)) (Nat.cast_pos.mpr p)
  have y := overlap_identity p q R h u F G e
  rw [d] at y
  exact mul_left_cancel₀ z.ne' y
end

variable {S : Set V} {i j : I}

theorem match_symm {L T : P.Cover D (P.draw g)} : Match S L T ↔ Match S T L :=
  ⟨fun h u v => (h u v).symm,fun h u v => (h u v).symm⟩

def ReadsOn (S : Set V) (F : P.Cover D (P.draw g) → ℝ) :=
  ∀ L T, Match S L T → F L = F T

variable (g : Shuffle P.color) (S : Set V) [Fintype S]

def average (h : D.ty r = i) (F : P.Cover D (P.draw g) → ℝ) :=
  (Law.uniform (P.inputs_pos S i)).mean (fun v => F (sampleCover g h v))

theorem reroot (h : D.ty r = i) (p : D.ty x = j)
    (w : Rooted D r S) (v : Rooted D x S)
    {F : P.Cover D (P.draw g) → ℝ} (a : ReadsOn S F) :
    average g S h F = average g S p F := by
  let R (u : P.Inputs S i) (t : P.Inputs S j) :=
    Match S (sampleCover g h u) (sampleCover g p t)
  have e := fun t : P.Inputs S j => w.chance h (sampleCover g p t)
  have b (u : P.Inputs S i) : (Law.uniform (P.inputs_pos S j)).prob (R u) =
      (∏ y, v.coeff y) / card (Fin (P.n j)) := by
    rw [← v.chance p (sampleCover g h u)]
    apply congrArg (Law.uniform _).prob
    funext t
    exact propext match_symm
  refine compare_means _ _ R e b ?_ _ _ (fun _ _ t => a _ _ t)
  obtain ⟨t⟩ := card_pos_iff.mp (P.inputs_pos S j)
  by_contra! m
  have u := e t
  have d := w.chance h (sampleCover g h (Classical.choice (card_pos_iff.mp (P.inputs_pos S i))))
  let y := Classical.choice (card_pos_iff.mp (P.inputs_pos S i))
  have z : (Law.uniform (P.inputs_pos S i)).prob (fun l => R l t) = 0 := by
    simp only [Law.prob,if_neg (m _ t),Law.avg_const]
  have c : (Law.uniform (P.inputs_pos S i)).prob (fun l =>
      Match S (sampleCover g h l) (sampleCover g h y)) = 0 :=
    d.trans (u.symm.trans z)
  rw [Law.prob_uniform] at c
  exact (ne_of_gt (div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ => rfl⟩⟩))
      (Nat.cast_pos.mpr (P.inputs_pos S i)))) c

end Types.Parts
end GaussianWave

end

/-!
# The uniform distribution of chart restrictions is equivariant
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y z r : V} {g : Shuffle P.color}

variable (e : D.graph ≃g D.graph) (p : D.Preserves e)
    (L T : P.Cover D (P.draw g))

def Cover.pullAuto (e : D.graph ≃g D.graph) (p : D.Preserves e)
    (L : P.Cover D (P.draw g)) : P.Cover D (P.draw g) where
  chart v := {
    atSite := L.map (e v)
    typed := (p v).symm.trans (L.chart _).typed
    ports := (neighborPerm e v).trans (L.chart _).ports
    port_type := fun i => ((L.chart _).port_type (neighborPerm e v i)).trans (p i.val) }
  linked a := L.linked (autoAdj e a)

theorem inverse_typed (e : D.graph ≃g D.graph) (p : D.Preserves e) :
    D.Preserves e.symm := by
  intro v
  have t := p (e.symm v)
  rw [e.apply_symm_apply] at t
  exact t.symm

theorem chart_ext {A C : P.Chart D x} (h : A.atSite = C.atSite)
    (u : ∀ y (a : D.graph.Adj x y), A.port a = C.port a) : A = C := by
  obtain ⟨v,l,w,a⟩ := A
  obtain ⟨v',l',w',a'⟩ := C
  change v = v' at h
  subst v'
  have q : w = w' := by
    apply Equiv.ext
    rintro ⟨y,r⟩
    exact eq_of_heq (Sigma.mk.inj (u y r)).2
  subst w'
  rfl

theorem pull_back :
    (L.pullAuto e p).pullAuto e.symm (inverse_typed e p) = L := by
  have q (x : V) :
      ((L.pullAuto e p).pullAuto e.symm (inverse_typed e p)).chart x = L.chart x := by
    apply chart_ext
    · exact congrArg L.map (e.apply_symm_apply _)
    intro y a
    change L.port (autoAdj e (autoAdj e.symm a)) = L.port a
    have t {x' y' : V} (b : D.graph.Adj x' y') (h : x' = x) (j : y' = y) :
        L.port b = L.port a := by subst x' y'; rfl
    exact t _ (e.apply_symm_apply _) (e.apply_symm_apply _)
  have extC : ∀ A C : P.Cover D (P.draw g), A.chart = C.chart → A = C := by
    rintro ⟨A,s⟩ ⟨C,t⟩ u
    dsimp at u
    subst C
    rfl
  exact extC _ _ (funext q)

theorem match_pull {S : Set V} {U : Set V} (h : ∀ x, x ∈ S ↔ e x ∈ U)
    (m : Match U L T) : Match S (L.pullAuto e p) (T.pullAuto e p) := by
  intro x a
  have q := m (e x) ((h x).mp a)
  apply chart_ext
  · exact congrArg (Chart.atSite (P := P) (D := D) (x := e x)) q
  intro y b
  exact congrArg (fun X : P.Chart D (e x) => X.port (autoAdj e b)) q

theorem auto_match {S : Set V} {U : Set V} (h : ∀ x, x ∈ S ↔ e x ∈ U) :
    Match S L (T.pullAuto e p) ↔ Match U T (L.pullAuto e.symm (inverse_typed e p)) := by
  constructor
  · intro m
    have q := match_pull e.symm (inverse_typed e p) _ _ (S := U)
      (fun x => by rw [h,e.apply_symm_apply]) (match_symm.mp m)
    rwa [pull_back] at q
  intro m
  have q := match_pull e p _ _ h (match_symm.mp m)
  have w : (L.pullAuto e.symm (inverse_typed e p)).pullAuto e p = L :=
    pull_back e.symm (inverse_typed e p) L
  rwa [w] at q

variable {S U : Set V} [Fintype S] [Fintype U] {i j : I}

theorem automorphism_average (g : Shuffle P.color)
    (h : D.ty r = i) (t : D.ty x = j)
    (w : Rooted D r S) (v : Rooted D x U) (a : ∀ x, x ∈ S ↔ e x ∈ U)
    {F : P.Cover D (P.draw g) → ℝ} (b : ReadsOn S F) :
    average g S h F = average g U t (fun T => F (T.pullAuto e p)) := by
  let R (s : P.Inputs S i) (l : P.Inputs U j) :=
    Match S (sampleCover g h s) ((sampleCover g t l).pullAuto e p)
  have f := fun l : P.Inputs U j => w.chance h ((sampleCover g t l).pullAuto e p)
  have d (s : P.Inputs S i) : (Law.uniform (P.inputs_pos U j)).prob (R s) =
      (∏ y, v.coeff y) / card (Fin (P.n j)) := by
    rw [← v.chance t ((sampleCover g h s).pullAuto e.symm (inverse_typed e p))]
    apply congrArg (Law.uniform _).prob
    funext l
    exact propext (auto_match e p _ _ a)
  refine compare_means _ _ R f d ?_ _ _ (fun _ _ u => b _ _ u)
  obtain ⟨l⟩ := card_pos_iff.mp (P.inputs_pos U j)
  obtain ⟨s⟩ := card_pos_iff.mp (P.inputs_pos S i)
  by_contra! m
  have z : (Law.uniform (P.inputs_pos S i)).prob (fun k => R k l) = 0 := by
    simp only [Law.prob,if_neg (m _ l),Law.avg_const]
  have c : (Law.uniform (P.inputs_pos S i)).prob (fun k =>
      Match S (sampleCover g h k) (sampleCover g h s)) = 0 :=
    (w.chance h _).trans ((f l).symm.trans z)
  rw [Law.prob_uniform] at c
  exact (ne_of_gt (div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ => rfl⟩⟩))
      (Nat.cast_pos.mpr (P.inputs_pos S i)))) c

end Types.Parts
end GaussianWave

end

/-!
# Restricting uniform local orders to a smaller ball
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y z r : V} {g : Shuffle P.color}

theorem mean_uniform_map {A J : Type} [Fintype A] [Fintype J] (a : 0 < card A)
    (u : 0 < card J) (f : A → J) (F : J → ℝ)
    (h : ∀ x y, ∃ e : Equiv.Perm A, ∀ i, f (e i) = x ↔ f i = y) :
    (Law.uniform a).mean (fun i => F (f i)) = (Law.uniform u).mean F := by
  have w (j : J) := uniform_fiber a f h j
  change _ = ∑ j, (card J:ℝ)⁻¹ * F j
  simp_rw [← show ∀ j, (Law.uniform a).prob (fun i => f i = j) * F j =
    (card J:ℝ)⁻¹ * F j from fun j => by rw [w j]]
  simp only [Law.prob,← Law.mean_mul_const,← map_sum]
  apply congrArg (Law.uniform a).mean
  funext i
  simp [Finset.sum_apply]

variable {S T : Set V} [Fintype S] [Fintype T] {i : I}

def shrink (p : S ⊆ T) (u : T → P.Orders) : S → P.Orders :=
  fun y => u ⟨y,p y.property⟩

theorem shrink_mean (p : S ⊆ T) (F : (S → P.Orders) → ℝ) :
    (Law.uniform (P.table_pos T)).mean (fun u => F (shrink p u)) =
      (Law.uniform (P.table_pos S)).mean F := by
  apply mean_uniform_map _ _ (shrink p)
  intro l m
  let q (v : T) : Equiv.Perm P.Orders :=
    if k : (v : V) ∈ S then Equiv.swap (l ⟨v,k⟩) (m ⟨v,k⟩) else Equiv.refl _
  refine ⟨Equiv.piCongrRight q,fun z => ?_⟩
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro v
  change q ⟨v,p v.property⟩ (z ⟨v,p v.property⟩) = l v ↔ z ⟨v,p v.property⟩ = m v
  rw [show q ⟨v,p v.property⟩ = Equiv.swap (l v) (m v) by simp [q,v.property],
    ← Equiv.eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_left]

def DependsOn (S : Set V) (F : P.Cover D (P.draw g) → ℝ) :=
  ∀ L T, Set.EqOn L.map T.map S → F L = F T

omit [Fintype T] in
theorem DependsOn.reads {S : Set V} {F : P.Cover D (P.draw g) → ℝ}
    (u : DependsOn S F) (h : S ⊆ T) : ReadsOn T F :=
  fun L M t => u L M (fun _ e => congrArg Chart.atSite (t _ (h e)))

theorem average_small (g : Shuffle P.color) (h : D.ty r = i)
    {n : ℕ} (k : S = D.ball r n) (p : S ⊆ T)
    {F : P.Cover D (P.draw g) → ℝ} (u : DependsOn S F) :
    average g T h F = average g S h F := by
  have m (v : Fin (P.n i)) (s : T → P.Orders) :
      F (sampleCover g h (v,s)) = F (sampleCover g h (v,shrink p s)) := by
    apply u
    subst S
    apply marked_agree
    intro y hy
    simp only [tableAt,dif_pos (p hy),dif_pos hy,shrink]
  rw [average,average,LawUniform_prod (P.root_pos i) (P.table_pos T),
    LawUniform_prod (P.root_pos i) (P.table_pos S)]
  simp_rw [m]
  exact shrink_mean p (fun s => (Law.uniform (P.root_pos i)).mean
    (fun v => F (sampleCover g h (v,s))))

end Types.Parts
end GaussianWave

end

/-!
# A limiting law of actual marked coverings of one fixed graph
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y z r : V} {g : Shuffle P.color}

local instance finite_ball (D : TypedTree B V) (r : V) (n : ℕ) :
    Fintype (D.ball r n) := (D.ball_finite r n).fintype

variable {i : I} (g : Shuffle P.color) (f : P.Site → ℝ) (h : D.ty r = i)
    [Countable V]

def partialLaw (n : ℕ) :=
  uniformImage (P.inputs_pos (D.ball r n) i) (fun w => f ∘ (sampleCover g h w).map)

theorem partial_extract :
    ∃ (μ : ProbabilityMeasure (V → ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (partialLaw g f h ∘ φ) atTop (𝓝 μ) := by
  obtain ⟨C,u⟩ := (Set.finite_range (fun v => f v ^ 2)).bddAbove
  apply CompactLaw.extract _ (fun _ => C)
  · intro n y
    apply (memLp_two_iff_integrable_sq (measurable_pi_apply y).aestronglyMeasurable).mpr
    unfold partialLaw
    let H := fun w : P.Inputs (D.ball r n) i => f ∘ (sampleCover g h w).map
    change Integrable _ ((card (P.Inputs (D.ball r n) i) : ENNReal)⁻¹ •
      ∑ w, Measure.dirac (H w))
    apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr
      (Nat.cast_ne_zero.mpr (P.inputs_pos _ _).ne'))
    exact integrable_finset_sum_measure.mpr fun _ _ => integrable_dirac (by finiteness)
  intro n y
  rw [partialLaw,uniform_integral]
  exact (Law.mono _ fun w => u (Set.mem_range_self ((sampleCover g h w).map y))).trans
    (Law.avg_const _ _).le

omit [Countable V] in
theorem eventual_subset (r x : V) (k : ℕ) :
    ∀ᶠ n in atTop, D.ball x k ⊆ D.ball r n := by
  obtain ⟨N,p⟩ := ((D.ball_finite x k).image (D.depth r)).bddAbove
  exact (eventually_ge_atTop N).mono (fun _ b y m => (p ⟨y,m,rfl⟩).trans b)

def Represents (μ : ProbabilityMeasure (V → ℝ)) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (partialLaw g f h ∘ φ) atTop (𝓝 μ)

theorem Represents.read {μ : ProbabilityMeasure (V → ℝ)}
    (w : Represents g f h μ) {j : I} (p : D.ty x = j)
    {S : Set V} [Fintype S] {k : ℕ} (a : S = D.ball x k)
    (F : BoundedContinuousFunction (V → ℝ) ℝ)
    (m : ∀ l v, Set.EqOn l v S → F l = F v) :
    (∫ z, F z ∂(μ : Measure (V → ℝ))) =
      average g S p (fun L => F (f ∘ L.map)) := by
  obtain ⟨φ,b,t⟩ := w
  let G := fun L : P.Cover D (P.draw g) => F (f ∘ L.map)
  have u : DependsOn S G := fun L T e => m _ _ (fun _ hv => congrArg f (e hv))
  have y := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp t F
  refine tendsto_nhds_unique y (tendsto_const_nhds.congr' ?_)
  filter_upwards [b.tendsto_atTop.eventually (eventual_subset (D := D) r x k)] with n d
  have l : S ⊆ D.ball r (φ n) := a.symm ▸ d
  have z : r ∈ D.ball r (φ n) := by show D.depth r r ≤ _; simp
  have z' : x ∈ D.ball r (φ n) := d (by show D.depth x x ≤ _; simp)
  dsimp only [Function.comp_apply,partialLaw]
  rw [uniform_integral]
  exact (average_small g p a l u).symm.trans
    (reroot g _ p h (rooted_ball z') (rooted_ball z) (u.reads l))

end Types.Parts
end GaussianWave

end

/-!
# Exact realization and invariance of the fresh-order empirical profiles
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y z r : V} {g : Shuffle P.color}

attribute [local instance] finite_ball

variable {i : I} (g : Shuffle P.color) (f : P.Site → ℝ) (h : D.ty r = i)
    [Countable V] {μ : ProbabilityMeasure (V → ℝ)}

theorem Represents.invariant (w : Represents g f h μ) (e : D.graph ≃g D.graph)
    (p : D.Preserves e) :
    (μ : Measure _).map (restrictLabels e) = (μ : Measure _) := by
  apply law_ext
  intro d v
  rw [Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _)]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let u := e ∘ v
  change (∫ z, F z ∂(μ : Measure _).map (restrictLabels u)) = _
  rw [integral_map (measurable_restrictLabels _).aemeasurable F.continuous.aestronglyMeasurable,
    integral_map (measurable_restrictLabels _).aemeasurable F.continuous.aestronglyMeasurable]
  let G (a : Fin d → V) := F.compContinuous
    (⟨restrictLabels a,continuous_pi fun _ => continuous_apply _⟩ : C(V → ℝ,Vec d))
  let H (a : Fin d → V) := fun L : P.Cover D (P.draw g) => G a (f ∘ L.map)
  obtain ⟨k,t⟩ := (Set.finite_range (D.depth r ∘ v)).bddAbove
  have l (j) : v j ∈ D.ball r k := t (Set.mem_range_self j)
  have b (j) : u j ∈ D.ball (e r) k := (D.depth_map e _ _).le.trans (l j)
  have c {a : Fin d → V} {S : Set V} (q : ∀ j, a j ∈ S)
      (z z' : V → ℝ) (m : Set.EqOn z z' S) : G a z = G a z' :=
    congrArg F (funext fun j => m (q j))
  change (∫ z, G u z ∂(μ : Measure _)) = ∫ z, G v z ∂(μ : Measure _)
  rw [w.read g f h rfl (S := D.ball (e r) k) rfl (G u) (c b),
    w.read g f h h (S := D.ball r k) rfl (G v) (c l)]
  have m : ReadsOn (D.ball r k) (H v) := by
    intro L T q
    exact c l _ _ (fun _ s => congrArg f (congrArg Chart.atSite (q _ s)))
  have j : ∀ z, z ∈ D.ball r k ↔ e z ∈ D.ball (e r) k := by
    intro z
    change D.depth r z ≤ k ↔ D.depth (e r) (e z) ≤ k
    rw [D.depth_map]
  exact (automorphism_average e p g h rfl
    (rooted_ball (by show D.depth r r ≤ k; simp))
    (rooted_ball (by show D.depth (e r) (e r) ≤ k; simp)) j m).symm

theorem Represents.exact (w : Represents g f h μ) (E : Expanding B)
    (X : Process D) (b : X.μ = μ.val) :
    P.empirical D E g f = profile D E X := by
  funext k j
  apply Subtype.ext
  change ((P.freshObserved D E k g f j : Measure _) = regionLaw X (region D E k j))
  rw [reg_eq,b]
  haveI : IsProbabilityMeasure μ.val := μ.property
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [freshObserved,uniform_integral,integral_map (measurable_restrictLabels _).aemeasurable
    F.continuous.aestronglyMeasurable]
  let v := orderOfSet (region D E k j)
  let G := F.compContinuous (⟨restrictLabels v,continuous_pi fun _ => continuous_apply _⟩ :
    C(V → ℝ,Vec (card (region D E k j))))
  have m : ∀ l t, Set.EqOn l t (region D E k j) → G l = G t := by
    intro l t a
    exact congrArg F (funext fun x => a ((equivFin _).symm x).property)
  exact (w.read g f h (D.root_type E j) (S := region D E k j) (k := k) rfl G m).symm

theorem invariant_realization (E : Expanding B) :
    ∃ X : Process D, P.empirical D E g f = profile D E X := by
  obtain ⟨x⟩ := D.tree.isConnected.nonempty
  obtain ⟨ν,φ,u,t⟩ := partial_extract g f (D := D) (r := x) rfl
  have w : Represents g f (D := D) (r := x) rfl ν := ⟨φ,u,t⟩
  let X : Process D := ⟨ν.val,ν.property,w.invariant g f rfl⟩
  exact ⟨X,w.exact g f rfl E X rfl⟩

omit [Countable V] in
theorem realizes (D : TypedTree B V) (E : Expanding B) : Realizes D E := by
  haveI := D.countable
  exact fun _ g f _ => invariant_realization g f E

end Types.Parts
end GaussianWave

end
