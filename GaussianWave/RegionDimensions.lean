import GaussianWave.TreeNoise
import GaussianWave.CoverCharts

/-! The outermost supporting vertex has a forward neighbor with
exactly one neighbor in the support, independently of the energy. -/
noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) {x y r : V} {k : ℕ}
    {K : Type*} [Field K] {l : K}

include E

theorem outward (x r : V) : ∃ y, D.graph.Adj x y ∧ D.depth y r = D.depth x r + 1 := by
  have d := E.min_degree (D.ty x)
  by_cases t : x = r
  · subst r
    let i : Fin (B.deg (D.ty x)) := ⟨0,by omega⟩
    exact ⟨_,D.nbr_adj x i,by rw [D.depth_adj (D.nbr_adj x i).symm,D.depth_self]⟩
  obtain ⟨i,p⟩ := D.depth_first t
  obtain ⟨j,q⟩ : ∃ j : Fin (B.deg (D.ty x)), j ≠ i := by
    by_cases a : i.val = 0
    · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp [a] at this⟩
    exact ⟨⟨0,by omega⟩,fun e => a (congrArg Fin.val e.symm)⟩
  exact ⟨_,D.nbr_adj x j,Types.Parts.depth_opposite (D.nbr_adj x j) (D.nbr_adj x i)
    (fun e => q (D.nbr_inj x e)) p⟩

theorem support_pivot {S : Set V} (h : S.Finite) (n : S.Nonempty) :
    ∃ x ∈ S, ∃ y ∉ S, D.graph.Adj x y ∧ ∀ z ∈ S, D.graph.Adj z y → z = x := by
  let r := n.choose
  obtain ⟨x,u,a⟩ := S.exists_max_image (fun z => D.depth z r) h n
  obtain ⟨y,b,v⟩ := D.outward E x r
  refine ⟨x,u,y,fun t => ?_,b,?_⟩
  · have j : D.depth y r ≤ D.depth x r := a y t
    omega
  intro z t d
  by_contra w
  have j : D.depth z r ≤ D.depth x r := a z t
  have e := Types.Parts.depth_opposite d.symm b.symm w v
  omega

theorem no_finite_eigenfunction {f : V → K} (s : (Function.support f).Finite)
    (a : ∀ x, (∑ i, f (D.nbr x i)) = l * f x) : f = 0 := by
  by_contra b
  obtain ⟨x,u,y,v,w,j⟩ := D.support_pivot E s (Function.support_nonempty_iff.mpr b)
  obtain ⟨i,rfl⟩ := D.nbr_onto w.symm
  have n : f y = 0 := not_not.mp v
  have e := a y
  rw [n,mul_zero,Finset.sum_eq_single i] at e
  · exact u e
  · intro k _ q
    by_contra d
    exact q (D.nbr_inj y (j _ d (D.nbr_adj y k).symm))
  simp

end GaussianWave.TypedTree

end

/-! Independent interior equations for an arbitrary finite set and
every scalar, with no condition on the real spectral parameter. -/
noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) {x y r : V} {k : ℕ}
    {K : Type*} [Field K] {l : K}

def insideVertices (S : Set V) : Set V := {x | x ∈ S ∧ ∀ y, D.graph.Adj x y → y ∈ S}
def boundaryVertices (S : Set V) := S \ D.insideVertices S

theorem inside_sub (S : Set V) : D.insideVertices S ⊆ S := fun _ h => h.1

def constraintMatrix (S : Set V) (l : K) : Matrix (D.insideVertices S) S K :=
  Matrix.of fun x y => (if D.graph.Adj x.val y.val then 1 else 0) -
    (if x.val = y.val then l else 0)

variable (S : Set V) (l : K)

def innerSite (x : D.insideVertices S) : S := ⟨x,x.property.1⟩

def innerNeighbor (x : D.insideVertices S) (i : Fin (B.deg (D.ty x))) : S :=
  ⟨D.nbr x i,x.property.2 _ (D.nbr_adj x i)⟩

theorem constraint_apply [Fintype S] (f : S → K) (x : D.insideVertices S) :
    (D.constraintMatrix S l *ᵥ f) x =
    (∑ i, f (D.innerNeighbor S x i)) - l * f (D.innerSite S x) := by
  simp only [mulVec,dotProduct,constraintMatrix,of_apply,sub_mul,Finset.sum_sub_distrib]
  congr 1
  · symm
    apply Fintype.sum_of_injective (D.innerNeighbor S x)
      (fun i j e => D.nbr_inj x (congrArg (fun a : S => a.val) e))
    · intro y a
      rw [if_neg,mul_comm,mul_zero]
      intro h
      obtain ⟨i,t⟩ := D.nbr_onto h
      exact a ⟨i,Subtype.ext t⟩
    intro i
    simp [innerNeighbor,D.nbr_adj]
  rw [Finset.sum_eq_single (D.innerSite S x)]
  · simp [innerSite]
  · intro y _ h
    rw [if_neg (fun e : x.val = y.val => h (Subtype.ext e.symm)),zero_mul]
  simp

include E
theorem constraint_injective [Fintype (D.insideVertices S)] :
    Function.Injective (D.constraintMatrix S l)ᵀ.mulVecLin := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro f a
  by_contra b
  let A := Subtype.val '' Function.support f
  have n : A.Nonempty := (Function.support_nonempty_iff.mpr b).image _
  obtain ⟨x,⟨i,u,rfl⟩,y,v,w,j⟩ := D.support_pivot E ((Set.toFinite _).image _) n
  let z : S := ⟨y,i.property.2 y w⟩
  have e := congrFun a z
  change (∑ k, ((if D.graph.Adj k.val y then (1:K) else 0) -
    (if k.val = y then l else 0)) * f k) = 0 at e
  rw [Finset.sum_eq_single i,if_pos w,if_neg w.ne,sub_zero,one_mul] at e
  · exact u e
  · intro k _ q
    by_cases t : f k = 0
    · rw [t,mul_zero]
    have d : k.val ∈ A := ⟨k,t,rfl⟩
    rw [if_neg (fun g => q (Subtype.ext (j _ d g))),
      if_neg (fun h : k.val = y => v (h ▸ d)),sub_zero,zero_mul]
  simp

theorem independent_constraints [Fintype (D.insideVertices S)] :
    LinearIndependent K (D.constraintMatrix S l).row :=
  Matrix.mulVec_injective_iff.mp (D.constraint_injective E S l)

theorem constraint_rank [Fintype S] [Fintype (D.insideVertices S)] :
    (D.constraintMatrix S l).rank = Fintype.card (D.insideVertices S) := by
  rw [← Matrix.rank_transpose,Matrix.rank,LinearMap.finrank_range_of_inj
    (D.constraint_injective E S l),Module.finrank_pi]

theorem solution_rank [Fintype S] :
    Module.finrank K (LinearMap.ker (D.constraintMatrix S l).mulVecLin) =
    (D.boundaryVertices S).ncard := by
  have w := Set.toFinite S
  letI := (w.subset (D.inside_sub S)).fintype
  have a := (D.constraintMatrix S l).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,D.constraint_rank E,Module.finrank_pi] at a
  simp only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at a
  rw [boundaryVertices,ncard_diff (D.inside_sub S)]
  omega

end GaussianWave.TypedTree

end

/-! The actual interiors of balls and regions centered on an edge. -/
noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) {x y r : V} {k : ℕ}
    {K : Type*} [Field K] {l : K}
include E

theorem edge_outward (a : D.graph.Adj x y) (z : V) :
    ∃ w, D.graph.Adj z w ∧ D.depth w x = D.depth z x + 1 ∧
      D.depth w y = D.depth z y + 1 := by
  by_cases t : z = x
  · subst z
    obtain ⟨w,b,u⟩ := D.outward E x y
    exact ⟨w,b,by rw [D.depth_self,D.depth_adj b.symm],u⟩
  obtain ⟨w,b,u⟩ := D.outward E z x
  have v : w ∉ (D.path x y).support := by
    intro h
    have j := D.through h
    rw [D.depth_adj a,D.depth_comm x w] at j
    have := mt D.depth_zero.mp t
    omega
  refine ⟨w,b,u,?_⟩
  rw [depth,D.redirect b.symm u v,SimpleGraph.Walk.length_cons]
  rfl

theorem inside_ball (x : V) (k : ℕ) : D.insideVertices (D.ball x (k+1)) = D.ball x k := by
  ext z
  constructor
  · intro h
    obtain ⟨w,b,u⟩ := D.outward E z x
    have t : D.depth x w ≤ k+1 := h.2 _ b
    rw [D.depth_comm x w,u,← D.depth_comm x z] at t
    exact Nat.le_of_succ_le_succ t
  intro h
  refine ⟨D.ball_mono x (Nat.le_succ k) h,fun y a => ?_⟩
  obtain ⟨i,rfl⟩ := D.nbr_onto a
  exact D.ball_neighbors x k z h i

theorem inside_edge (a : D.graph.Adj x y) : D.insideVertices (D.lens x y 0) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro z h
  obtain ⟨w,b,u,v⟩ := D.edge_outward E a z
  have t : D.depth x w ≤ 0 ∨ D.depth y w ≤ 0 := h.2 _ b
  rw [D.depth_comm x w,D.depth_comm y w,u,v] at t
  omega

theorem inside_lens (a : D.graph.Adj x y) (k : ℕ) :
    D.insideVertices (D.lens x y (k+1)) = D.lens x y k := by
  ext z
  constructor
  · intro h
    obtain ⟨w,b,u,v⟩ := D.edge_outward E a z
    have t : D.depth x w ≤ k+1 ∨ D.depth y w ≤ k+1 := h.2 _ b
    rw [D.depth_comm x w,D.depth_comm y w,u,v,← D.depth_comm x z,← D.depth_comm y z] at t
    exact t.imp Nat.le_of_succ_le_succ Nat.le_of_succ_le_succ
  intro h
  refine ⟨h.imp (D.ball_mono x (Nat.le_succ k) (a := z)) (D.ball_mono y (Nat.le_succ k) (a := z)),
    fun u b => ?_⟩
  obtain ⟨i,rfl⟩ := D.nbr_onto b
  exact h.imp (fun r => D.ball_neighbors x k z r i) (fun r => D.ball_neighbors y k z r i)

end GaussianWave.TypedTree

end

/-! Both alternating size identities at all real energies, including
those outside the spectrum. -/
noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) {x y r : V} {k : ℕ}
    {K : Type*} [Field K] {l : K}

def innerCount : Statistic V := fun S => (D.insideVertices S.val).ncard

def solutionDimension (l : ℝ) : Statistic V := fun S =>
  letI := S.property.fintype
  (Module.finrank ℝ (LinearMap.ker (D.constraintMatrix S.val l).mulVecLin) : ℝ)

include E

theorem dimension_decomposition (l : ℝ) :
    D.solutionDimension l + D.innerCount = fun S => (S.val.ncard : ℝ) := by
  funext S
  letI := S.property.fintype
  simp only [Pi.add_apply,solutionDimension,innerCount,D.solution_rank E]
  exact_mod_cast ncard_diff_add_ncard_of_subset (D.inside_sub S.val) S.property

theorem interior_balance (k : ℕ) : D.L E k D.innerCount = 1 := by
  cases k with
  | zero =>
    rw [D.L_nbr]
    simp only [innerCount,D.inside_ball E,D.ball_zero,ncard_singleton,Nat.cast_one,
      fun x i => D.inside_edge E (D.nbr_adj x i),ncard_empty,Nat.cast_zero,Finset.sum_const_zero,
      zero_div,sub_zero,mul_one]
    exact B.normalized
  | succ k =>
    rw [← D.size_constant E k,D.L_nbr,D.L_nbr]
    simp only [innerCount,D.inside_ball E,fun x i => D.inside_lens E (D.nbr_adj x i)]

theorem sizes_ranks (l : ℝ) (k : ℕ) :
    D.L E k (fun S => S.val.ncard) = 1 ∧ D.L E k (D.solutionDimension l) = 0 := by
  have a := congrArg (D.L E k) (D.dimension_decomposition E l)
  rw [map_add,D.interior_balance E,D.size_constant E] at a
  exact ⟨D.size_constant E k,by linarith⟩

end GaussianWave.TypedTree

end
