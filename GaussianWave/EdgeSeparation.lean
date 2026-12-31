import GaussianWave.RelativeEntropy
import Mathlib.Probability.Kernel.CondDistrib

/-! Finite truncations of the two components across an edge, retaining
both endpoint labels in each half. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set Region MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u : V} {l : ℝ} {k j : ℕ}

def flank (x y : V) := {v | v = y ∨ D.depth x v < D.depth y v}

def piece (x y : V) (k : ℕ) := D.flank x y ∩ D.lens x y k

theorem depth_step (a : D.graph.Adj x y) (z : V) :
    D.depth x z = D.depth y z + 1 ∨ D.depth y z = D.depth x z + 1 := by
  unfold depth
  rcases D.path_step a (z := z) with h|h <;> rw [h,length_cons] <;> omega

theorem piece_mem (a : D.graph.Adj x y) :
    z ∈ D.piece x y k ↔ z = y ∨ D.depth y z = D.depth x z + 1 ∧ D.depth x z ≤ k := by
  simp only [piece,flank,lens,ball,mem_inter_iff,mem_setOf_eq,mem_union]
  by_cases e : z = y
  · simp [e]
  have := D.depth_step a z
  simp only [e,false_or]
  omega

theorem flank_inter (a : D.graph.Adj x y) :
    D.flank x y ∩ D.flank y x = D.lens x y 0 := by
  ext z
  simp only [flank,mem_inter_iff,mem_setOf_eq,lens,ball_zero,mem_union,mem_singleton_iff]
  by_cases h : z = x
  · simp [h,D.depth_adj a.symm]
  by_cases b : z = y
  · simp [b,D.depth_adj a]
  simp only [h,b,false_or]
  exact ⟨fun p => lt_asymm p.1 p.2,False.elim⟩

theorem piece_finite (x y : V) (k : ℕ) : (D.piece x y k).Finite :=
  (D.lens_finite x y k).subset inter_subset_right

theorem piece_mono (x y : V) (u : j ≤ k) : D.piece x y j ⊆ D.piece x y k :=
  inter_subset_inter (Subset.refl _) (union_subset_union (D.ball_mono _ u) (D.ball_mono _ u))

theorem piece_zero (a : D.graph.Adj x y) : D.piece x y 0 = D.lens x y 0 :=
  inter_eq_right.mpr ((D.flank_inter a) ▸ inter_subset_left)

theorem shared (a : D.graph.Adj x y) (k : ℕ) : D.lens x y 0 ⊆ D.piece x y k := by
  rw [← D.piece_zero a]
  exact D.piece_mono x y (Nat.zero_le _)

theorem flip_lens (x y : V) (k : ℕ) : D.lens x y k = D.lens y x k := union_comm _ _

theorem shared_inter (a : D.graph.Adj x y) {A U : Set V}
    (m : D.lens x y 0 ⊆ A) (n : D.lens x y 0 ⊆ U) (b : A ⊆ D.flank x y)
    (c : U ⊆ D.flank y x) : A ∩ U = D.lens x y 0 :=
  Subset.antisymm ((inter_subset_inter b c).trans (D.flank_inter a).subset) (subset_inter m n)

theorem piece_inter (a : D.graph.Adj x y) (k j : ℕ) :
    D.piece x y k ∩ D.piece y x j = D.lens x y 0 :=
  D.shared_inter a (D.shared a k) ((D.flip_lens x y 0).subset.trans (D.shared a.symm j))
    inter_subset_left inter_subset_left

theorem piece_union (a : D.graph.Adj x y) (k : ℕ) :
    D.piece x y k ∪ D.piece y x k = D.lens x y k := by
  ext z
  simp only [piece,flank,lens,ball,mem_inter_iff,mem_setOf_eq,mem_union]
  have := D.depth_step a z
  omega

theorem piece_ball (a : D.graph.Adj x y) (k : ℕ) :
    D.piece x y (k+1) ∪ D.piece y x k = D.ball x (k+1) := by
  ext z
  simp only [mem_union,D.piece_mem a,D.piece_mem a.symm,ball,mem_setOf_eq]
  have := D.depth_step a z
  by_cases e : z = x
  · simp [e]
  by_cases b : z = y
  · simp [b,D.depth_adj a]
  simp only [e,b,false_or]
  omega

theorem flank_step (a : D.graph.Adj x y) (b : D.graph.Adj x w) (n : w ≠ y) :
    D.flank w x ⊆ D.flank x y := by
  intro z hz
  rcases hz with rfl|q
  · exact Or.inr (by rw [D.depth_self,D.depth_adj a.symm]; norm_num)
  apply Or.inr
  by_contra l
  have t := D.depth_next a (z := z) (by have := D.depth_step a z; omega)
  have u := D.depth_next b (z := z) (by have := D.depth_step b z; omega)
  exact n (cons.inj (u.symm.trans t)).1

theorem star_flank (a : D.graph.Adj x y) : D.ball x 1 ⊆ D.flank x y := by
  intro z h
  change D.depth x z ≤ 1 at h
  by_cases e : z = y
  · exact Or.inl e
  have b := mt (D.depth_zero (x := y) (z := z)).mp (Ne.symm e)
  have := D.depth_step a z
  exact Or.inr (by omega)

end GaussianWave.TypedTree

end

/-! Two-endpoint regression for arbitrary finite observations on opposite
sides of a cut. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set Region MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u : V} {l : ℝ} {k j : ℕ}

def Regresses (K : V → V → ℝ) := ∀ {x y w : V}, D.graph.Adj y w → D.graph.Adj y x →
  w ≠ x → ∃ a b : ℝ, ∀ z ∈ D.flank x y, K z w = a * K z x + b * K z y

theorem flank_path (h : D.graph.Adj y x) (a : z ∈ D.flank x y) :
    z = y ∨ D.path y z = cons h (D.path x z) := by
  rcases a with rfl|p
  · exact .inl rfl
  have := D.depth_step h z
  exact .inr (D.depth_next h (by omega))

theorem wave_regression (C : Boundary B l) : D.Regresses (D.kernel C) := by
  intro x y w h a n
  obtain ⟨r,s,e⟩ := D.parent_regression C h a n
  exact ⟨r,s,fun z p => e z (D.flank_path a p)⟩

theorem height_regression (l : ℝ) {η : ℝ} (b : 0 < η) : D.Regresses (D.imEntry l η) := by
  intro x y w h a n
  obtain ⟨r,s,e⟩ := D.im_predict l b h a n
  exact ⟨r,s,fun z p => e z (D.flank_path a p)⟩

variable {K : V → V → ℝ} (r : D.Regresses K)
include r

theorem across_cut (a : D.graph.Adj x y) {w : V} (b : w ∈ D.flank y x) :
    ∃ p q : ℝ, ∀ z ∈ D.flank x y, K z w = p * K z x + q * K z y := by
  suffices j : ∀ n : ℕ, ∀ {x y}, D.graph.Adj x y → w ∈ D.flank y x → D.depth y w ≤ n →
      ∃ p q : ℝ, ∀ z ∈ D.flank x y, K z w = p * K z x + q * K z y from j _ a b le_rfl
  intro n
  induction n with
  | zero =>
    intro u v _ _ c
    have := D.depth_zero.mp (Nat.eq_zero_of_le_zero c)
    exact ⟨0,1,fun z _ => by simp [this]⟩
  | succ n ih =>
    intro u v h e c
    by_cases m : v = w
    · exact ⟨0,1,fun z _ => by simp [m]⟩
    rcases e with e|t
    · exact ⟨1,0,fun z _ => by simp [e]⟩
    obtain ⟨i,g⟩ := D.depth_first m
    have l := D.nbr_adj v i
    have d : D.nbr v i ≠ u := by intro p; rw [p] at g; omega
    obtain ⟨p,q,f⟩ := ih l (Or.inr (by omega)) (by omega)
    obtain ⟨p',q',f'⟩ := r l h.symm d
    refine ⟨q*p',p+q*q',fun z hz => ?_⟩
    rw [f z (D.flank_step l h.symm d.symm hz),f' z hz]
    ring

theorem predicts_flanks (a : D.graph.Adj x y) {A U : Set V}
    (m : D.lens x y 0 ⊆ A) (n : D.lens x y 0 ⊆ U)
    (p : A ⊆ D.flank x y) (q : U ⊆ D.flank y x) : Predicts K A U := by
  have t : x ∈ D.lens x y 0 := Or.inl (by simp [ball])
  have j : y ∈ D.lens x y 0 := Or.inr (by simp [ball])
  intro w
  obtain ⟨b,c,e⟩ := D.across_cut r a (q w.property)
  exact ⟨⟨x,m t,n t⟩,⟨y,m j,n j⟩,b,c,fun z h => e z (p h)⟩

theorem gaussian_cut (a : D.graph.Adj x y) {A U : Set V}
    (m : D.lens x y 0 ⊆ A) (n : D.lens x y 0 ⊆ U)
    (p : A ⊆ D.flank x y) (q : U ⊆ D.flank y x)
    (f : A.Finite) (g : U.Finite) {ν : Measure (V → ℝ)} [IsProbabilityMeasure ν]
    (G : GaussianRef ν K) : Separated ν A U (D.lens x y 0) := by
  have t := gaussian_separation G f g (D.predicts_flanks r a m n p q)
  rwa [D.shared_inter a m n p q] at t

end GaussianWave.TypedTree

end

/-! Splitting a ball or a directed half into its central star and the
finite outward branches. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set Region MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u : V} {l : ℝ} {k j : ℕ}

def sprout (x : V) (k : ℕ) (J : Finset (Fin (B.deg (D.ty x)))) :=
  D.ball x 1 ∪ ⋃ i ∈ J, D.piece (D.nbr x i) x k

theorem sprout_mem {J : Finset (Fin (B.deg (D.ty x)))} :
    z ∈ D.sprout x k J ↔ z ∈ D.ball x 1 ∨ ∃ i ∈ J, z ∈ D.piece (D.nbr x i) x k := by
  simp [sprout]

theorem sprout_empty (x : V) (k : ℕ) : D.sprout x k ∅ = D.ball x 1 := by simp [sprout]

theorem sprout_insert (x : V) (k : ℕ) (J) (i) :
    D.sprout x k (insert i J) = D.sprout x k J ∪ D.piece (D.nbr x i) x k := by
  ext
  simp only [sprout_mem,mem_union,Finset.mem_insert]
  grind

theorem sprout_subset (x : V) (k : ℕ) (J) : D.sprout x k J ⊆ D.ball x (k+1) := by
  intro z hz
  rcases D.sprout_mem.mp hz with h|⟨i,_,h⟩
  · exact D.ball_mono _ (by omega : 1 ≤ k+1) h
  rw [← D.piece_ball (D.nbr_adj x i) k]
  exact Or.inr h

theorem sprout_finite (x : V) (k : ℕ) (J) : (D.sprout x k J).Finite :=
  (D.ball_finite x (k+1)).subset (D.sprout_subset _ _ _)

theorem sprout_all (x : V) (k : ℕ) : D.sprout x k Finset.univ = D.ball x (k+1) := by
  apply Subset.antisymm (D.sprout_subset _ _ _)
  intro z hz
  apply D.sprout_mem.mpr
  by_cases e : x = z
  · exact Or.inl (by simp [ball,e])
  obtain ⟨i,h⟩ := D.depth_first e
  exact .inr ⟨i,Finset.mem_univ _,
    (D.piece_mem (D.nbr_adj x i).symm).mpr (.inr ⟨h,by
      change D.depth x z ≤ k+1 at hz
      omega⟩)⟩

theorem sprout_flank (x : V) (k : ℕ) (J : Finset (Fin (B.deg (D.ty x)))) (i) (b : i ∉ J) :
    D.sprout x k J ⊆ D.flank x (D.nbr x i) := by
  intro z h
  rcases D.sprout_mem.mp h with p|⟨j,hj,q⟩
  · exact D.star_flank (D.nbr_adj x i) p
  exact D.flank_step (D.nbr_adj x i) (D.nbr_adj x j)
    (fun e => b ((D.nbr_inj x e) ▸ hj)) q.1

theorem star_shared (a : D.graph.Adj x y) : D.lens x y 0 ⊆ D.ball x 1 := by
  rw [lens,ball_zero,ball_zero]
  exact union_subset (singleton_subset_iff.mpr (by simp [ball]))
    (singleton_subset_iff.mpr (by simp [ball,D.depth_adj a]))

theorem sprout_shared (x : V) (k : ℕ) (J) (i) :
    D.lens x (D.nbr x i) 0 ⊆ D.sprout x k J :=
  (D.star_shared (D.nbr_adj x i)).trans subset_union_left

theorem sprout_inter (x : V) (k : ℕ) (J : Finset (Fin (B.deg (D.ty x)))) (i) (b : i ∉ J) :
    D.sprout x k J ∩ D.piece (D.nbr x i) x k = D.lens x (D.nbr x i) 0 :=
  D.shared_inter (D.nbr_adj x i) (D.sprout_shared x k J i)
    ((D.flip_lens _ _ _).subset.trans (D.shared (D.nbr_adj x i).symm k))
    (D.sprout_flank x k J i b) inter_subset_left

theorem sprout_erase (x : V) (k : ℕ) (i) :
    D.sprout x k (Finset.univ.erase i) = D.piece x (D.nbr x i) (k+1) := by
  have h := D.nbr_adj x i
  have u := D.sprout_flank x k (Finset.univ.erase i) i (Finset.notMem_erase i _)
  refine Subset.antisymm (subset_inter u
    ((D.sprout_subset _ _ _).trans subset_union_left)) ?_
  intro z hz
  have p : z ∈ D.sprout x k (insert i (Finset.univ.erase i)) := by
    rw [Finset.insert_erase (Finset.mem_univ _),D.sprout_all,← D.piece_ball h k]
    exact Or.inl hz
  rw [D.sprout_insert] at p
  apply p.elim id
  intro q
  have v : z ∈ D.flank x (D.nbr x i) ∩ D.flank (D.nbr x i) x := ⟨hz.1,q.1⟩
  rw [D.flank_inter h] at v
  exact D.sprout_shared x k _ i v

end GaussianWave.TypedTree

end

/-! Relative entropy inequalities along cuts and the cost of adding
all branches, or all but the incoming branch. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set Region MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u : V} {l : ℝ} {k j : ℕ}

variable (F : Set V → ℝ)

def OnCuts (R : ℝ → ℝ → Prop) : Prop :=
  ∀ ⦃x y : V⦄, D.graph.Adj x y → ∀ ⦃A U : Set V⦄, A.Finite → U.Finite →
    D.lens x y 0 ⊆ A → D.lens x y 0 ⊆ U → A ⊆ D.flank x y → U ⊆ D.flank y x →
      R (F A + F U) (F (A ∪ U) + F (D.lens x y 0))

def branchCost (x y : V) (k : ℕ) := F (D.piece y x k) - F (D.lens x y 0)

def branchSum (x : V) (k : ℕ) (J : Finset (Fin (B.deg (D.ty x)))) :=
  F (D.ball x 1) + ∑ i ∈ J, D.branchCost F x (D.nbr x i) k

theorem branch_zero (a : D.graph.Adj x y) : D.branchCost F x y 0 = 0 := by
  rw [branchCost,D.piece_zero a.symm,D.flip_lens y x,sub_self]

theorem branch_insert (x : V) (k : ℕ) (J : Finset (Fin (B.deg (D.ty x)))) (i) (h : i ∉ J) :
    D.branchSum F x k (insert i J) =
      D.branchSum F x k J + D.branchCost F x (D.nbr x i) k := by
  simp only [branchSum,Finset.sum_insert h]
  ring

variable {D F}

theorem OnCuts.pieces {R : ℝ → ℝ → Prop} (p : D.OnCuts F R)
    (a : D.graph.Adj x y) (k j : ℕ) :
    R (F (D.piece x y k) + F (D.piece y x j))
      (F (D.piece x y k ∪ D.piece y x j) + F (D.lens x y 0)) :=
  p a (D.piece_finite _ _ _) (D.piece_finite _ _ _) (D.shared a k)
    ((D.flip_lens x y _).subset.trans (D.shared a.symm _)) inter_subset_left inter_subset_left

theorem OnCuts.sprout {R : ℝ → ℝ → Prop} (p : D.OnCuts F R)
    (x : V) (k : ℕ) (J : Finset (Fin (B.deg (D.ty x)))) (i) (b : i ∉ J) :
    R (F (D.sprout x k J) + F (D.piece (D.nbr x i) x k))
      (F (D.sprout x k (insert i J)) + F (D.lens x (D.nbr x i) 0)) := by
  rw [D.sprout_insert]
  exact p (D.nbr_adj x i) (D.sprout_finite _ _ _) (D.piece_finite _ _ _)
    (D.sprout_shared x k _ i)
    ((D.flip_lens _ _ _).subset.trans (D.shared (D.nbr_adj x i).symm _))
    (D.sprout_flank x k _ i b) inter_subset_left

theorem OnCuts.sum_le (p : D.OnCuts F (· ≤ ·)) (x : V) (k : ℕ) (J) :
    D.branchSum F x k J ≤ F (D.sprout x k J) := by
  induction J using Finset.induction_on with
  | empty => simp [branchSum,D.sprout_empty]
  | @insert i J b ih =>
    rw [D.branch_insert F x k J i b,branchCost]
    linarith [p.sprout x k J i b]

theorem OnCuts.sum_eq (p : D.OnCuts F Eq) (x : V) (k : ℕ) (J) :
    D.branchSum F x k J = F (D.sprout x k J) := by
  induction J using Finset.induction_on with
  | empty => simp [branchSum,D.sprout_empty]
  | @insert i J b ih =>
    rw [D.branch_insert F x k J i b,branchCost]
    linarith [p.sprout x k J i b]

def BallSum (D : TypedTree B V) (F : Set V → ℝ) (k : ℕ) :=
  ∀ x, D.branchSum F x k Finset.univ = F (D.ball x (k+1))

def Peeled (D : TypedTree B V) (F : Set V → ℝ) (k : ℕ) :=
  ∀ ⦃x y⦄, D.graph.Adj x y →
    F (D.ball x (k+1)) = F (D.piece x y (k+1)) + D.branchCost F x y k

def LensSum (D : TypedTree B V) (F : Set V → ℝ) (k : ℕ) :=
  ∀ ⦃x y⦄, D.graph.Adj x y →
    F (D.lens x y k) = F (D.piece x y k) + D.branchCost F x y k

theorem BallSum.peel (b : D.BallSum F k) (p : D.OnCuts F (· ≤ ·)) : D.Peeled F k := by
  intro x y h
  obtain ⟨i,rfl⟩ := D.nbr_onto h
  have u := p.pieces h (k+1) k
  rw [D.piece_ball h] at u
  have t := p.sum_le x k (Finset.univ.erase i)
  rw [D.sprout_erase] at t
  have c := D.branch_insert F x k (Finset.univ.erase i) i (Finset.notMem_erase i _)
  rw [Finset.insert_erase (Finset.mem_univ _),b x] at c
  unfold branchCost at c ⊢
  linarith

end GaussianWave.TypedTree

end

/-! Equality at all levels forces exact additivity over every edge,
including cuts deep inside the finite covers used in the entropy proof. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set Region MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u : V} {l : ℝ} {k j : ℕ}

variable (F : Set V → ℝ)

structure AllSharp : Prop where
  pair : ∀ ⦃x y⦄, D.graph.Adj x y → ∀ k, F (D.lens x y (k+1)) + F (D.lens x y k) =
    F (D.ball x (k+1)) + F (D.ball y (k+1))
  fan : ∀ x k, F (D.ball x (k+2)) = F (D.ball x (k+1)) +
    ∑ i, (F (D.lens x (D.nbr x i) (k+1)) - F (D.ball x (k+1)))

variable {D F}

theorem peel_lens (p : D.Peeled F k) (r : D.LensSum F (k+1)) (h : D.graph.Adj x y) :
    F (D.lens x y (k+1)) - F (D.ball x (k+1)) =
    D.branchCost F x y (k+1) - D.branchCost F x y k := by
  rw [p h,r h]
  ring

theorem additive_pair (p : D.Peeled F k) (r : D.LensSum F k) (a : D.graph.Adj x y) :
    F (D.lens x y (k+1)) + F (D.lens x y k) =
    F (D.ball x (k+1)) + F (D.ball y (k+1)) ↔
    F (D.lens x y (k+1)) = F (D.piece x y (k+1)) + D.branchCost F x y (k+1) := by
  rw [r a,p a,p a.symm]
  unfold branchCost
  rw [D.flip_lens y x 0]
  constructor <;> intro c <;> linarith

theorem additive_fan (p : D.Peeled F k) (r : D.LensSum F (k+1)) (b : D.BallSum F k) (x : V) :
    F (D.ball x (k+2)) = F (D.ball x (k+1)) +
      (∑ i, (F (D.lens x (D.nbr x i) (k+1)) - F (D.ball x (k+1)))) ↔
      D.branchSum F x (k+1) Finset.univ = F (D.ball x (k+2)) := by
  have e := b x
  simp_rw [fun i => peel_lens p r (D.nbr_adj x i)]
  rw [Finset.sum_sub_distrib]
  unfold branchSum at e ⊢
  constructor <;> intro c <;> linarith

theorem AllSharp.decompose (u : D.AllSharp F) (p : D.OnCuts F (· ≤ ·)) (k : ℕ) :
    D.BallSum F k ∧ D.LensSum F k := by
  induction k with
  | zero =>
    constructor
    · intro x
      simp [branchSum,fun i => D.branch_zero F (D.nbr_adj x i)]
    intro x y h
    rw [D.branch_zero F h,D.piece_zero h,add_zero]
  | succ k ih =>
    have t := ih.1.peel p
    have v : D.LensSum F (k+1) := fun _ _ a => (additive_pair t ih.2 a).mp (u.pair a k)
    exact ⟨fun x => (additive_fan t v ih.1 x).mp (u.fan x k),v⟩

theorem OnCuts.sharp (p : D.OnCuts F Eq) : D.AllSharp F := by
  have b (k : ℕ) : D.BallSum F k := by
    intro x
    rw [p.sum_eq,D.sprout_all]
  have l (k : ℕ) : D.LensSum F k := by
    intro x y a
    have e := p.pieces a k k
    rw [D.piece_union a] at e
    unfold branchCost
    linarith
  have v (k : ℕ) : D.Peeled F k := by
    intro x y a
    have e := p.pieces a (k+1) k
    rw [D.piece_ball a] at e
    unfold branchCost
    linarith
  exact ⟨fun _ _ a k => (additive_pair (v k) (l k) a).mpr (l (k+1) a),
    fun x k => (additive_fan (v k) (l (k+1)) (b k) x).mpr (b (k+1) x)⟩

end GaussianWave.TypedTree

end

/-! Conditional independence checked against an actual conditional
distribution of the whole configuration given the overlap. -/
noncomputable section
namespace GaussianWave.Split
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
variable {Ω α β ι : Type} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace ι] {μ ν : Measure Ω}
  {A : Ω → α} {B : Ω → β} {W : Ω → ι}

open scoped MeasureTheory.Measure
variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]

def copies (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Measurable W) :=
  μ ⊗ₘ (condDistrib id W μ).comap W w

instance copies_prob (w : Measurable W) : IsProbabilityMeasure (copies μ w) := by
  unfold copies
  infer_instance

def expected (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → ι)
    (f : Ω → ℝ≥0∞) (z : ι) := ∫⁻ u, f u ∂condDistrib id W μ z

theorem read_expected (w : Measurable W) {f : Ω → ℝ≥0∞} (m : Measurable f) :
    Read μ W W f (expected μ W f) := by
  intro g a
  haveI := Measure.isProbabilityMeasure_map (μ := μ) w.aemeasurable
  let F (z : ι × Ω) := g z.1 * f z.2
  have b : Measurable F := (a.comp measurable_fst).mul (m.comp measurable_snd)
  have r := lintegral_map (μ := μ) b (w.prodMk measurable_id)
  rw [← compProd_map_condDistrib measurable_id.aemeasurable,Measure.lintegral_compProd b] at r
  have p : Measurable (expected μ W f) := m.lintegral_kernel
  rw [← lintegral_map (f := fun z => g z * expected μ W f z) (a.mul p) w]
  exact r.symm.trans (lintegral_congr_ae (Eventually.of_forall fun x =>
    lintegral_const_mul (μ := condDistrib id W μ x) (g x) m))

theorem copies_integral (w : Measurable W) {f g : Ω → ℝ≥0∞} (m : Measurable f)
    (n : Measurable g) :
    (∫⁻ z, g z.1 * f z.2 ∂copies μ w) = ∫⁻ x, g x * expected μ W f (W x) ∂μ := by
  rw [copies,Measure.lintegral_compProd (f := fun z => g z.1 * f z.2)
    ((n.comp measurable_fst).mul (m.comp measurable_snd))]
  exact lintegral_congr_ae (Eventually.of_forall fun x =>
    lintegral_const_mul (μ := condDistrib id W μ (W x)) (g x) m)

theorem joint_iff (a : Measurable A) (b : Measurable B) (w : Measurable W)
    {u : α → ι} (m : Measurable u) (e : u ∘ A = W) :
    Separate μ A B W ↔
      μ.map (fun x => (A x,B x)) = (copies μ w).map (fun z => (A z.1,B z.2)) := by
  have t (f : β → ℝ≥0∞) (n : Measurable f) (g : α → ℝ≥0∞) (p : Measurable g) :
      (∫⁻ z, g z.1 * f z.2 ∂μ.map (fun x => (A x,B x))) =
        ∫⁻ x, g (A x) * f (B x) ∂μ :=
    lintegral_map (f := fun z => g z.1 * f z.2)
      ((p.comp measurable_fst).mul (n.comp measurable_snd)) (a.prodMk b)
  have l (f : β → ℝ≥0∞) (n : Measurable f) (g : α → ℝ≥0∞) (p : Measurable g) :
      (∫⁻ z, g z.1 * f z.2 ∂(copies μ w).map (fun z => (A z.1,B z.2))) =
        ∫⁻ x, g (A x) * expected μ W (f ∘ B) (W x) ∂μ :=
    (lintegral_map (μ := copies μ w) (f := fun z : α × β => g z.1 * f z.2)
      ((p.comp measurable_fst).mul (n.comp measurable_snd))
      ((a.comp measurable_fst).prodMk (b.comp measurable_snd))).trans
        (copies_integral w (n.comp b) (p.comp a))
  constructor
  · intro h
    haveI := Measure.isProbabilityMeasure_map (μ := μ) (a.prodMk b).aemeasurable
    have r := tests_ext (μ := μ.map (fun x => (A x,B x)))
      (ν := (copies μ w).map (fun z => (A z.1,B z.2)))
      measurable_fst measurable_snd (fun f n g p => (t f n g p).trans
        ((h.test w m e n (show Measurable (expected μ W (f ∘ B)) from (n.comp b).lintegral_kernel)
          (read_expected w (n.comp b)) g p).trans (l f n g p).symm))
    exact (Measure.map_id).symm.trans (r.trans (Measure.map_id))
  intro h f n
  refine ⟨expected μ W (f ∘ B),(n.comp b).lintegral_kernel,fun g p => ?_⟩
  exact (t f n g p).symm.trans ((congrArg
    (fun ρ : Measure (α × β) => ∫⁻ z, g z.1 * f z.2 ∂ρ) h).trans (l f n g p))

end GaussianWave.Split

end
