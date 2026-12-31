import GaussianWave.NewEigenvectors
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Coloring

/-! At most one edge between each pair of types and a paired base imply
that the configuration law, the law conditioned to be simple and the
independent permutation lift induce exactly the same matrix law. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant

variable (R : B.Base) (m : ∀ i j, B.degTo i j ≤ 1)

include m in
theorem tag_injective : Function.Injective (Base.tag B) := by
  rintro ⟨a,b,t⟩ ⟨c,d,v⟩ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b) = (c,d) from e)
  have w : t = v := Fin.ext (by have := m a b; omega)
  rw [w]

include m in
theorem simple_compatible (g : Shuffle P.color) (s : P.Orders) :
    P.compatible R (P.draw g) s := by
  intro p
  apply tag_injective m
  rw [R.rev_tag]
  exact P.typed g p

include m in
theorem liftLaw_eq_draws (u : P.equalFibers) :
    P.liftLaw R u = draws P.color := by
  have z (g : Shuffle P.color) : P.Zcount R g = card P.Orders := by
    simp [Zcount,colorings,P.simple_compatible R m]
  have a : P.liftNorm R = card P.Orders := by
    rw [← P.mean_Z R u]
    rw [show P.Zcount R = fun _ => (card P.Orders : ℝ) from funext z]
    exact Law.avg_const _ _
  have r : (P.liftLaw R u).p = (draws P.color).p := by
    funext g
    change (draws P.color).p g * P.Zcount R g / P.liftNorm R = _
    rw [z,a,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr P.orders_pos).ne']
  exact (show ∀ U V : Law (Shuffle P.color), U.p = V.p → U = V by
    rintro ⟨p,_,_⟩ ⟨q,_,_⟩ e
    cases (show p = q from e)
    rfl) _ _ r

include R m in
theorem all_simple (g : Shuffle P.color) : SimpleDraw g := by
  constructor
  · rintro ⟨v,j,k⟩ t
    have e : (P.partner g ⟨v,j,k⟩).1.1 = j := congrArg Prod.fst (P.typed g ⟨v,j,k⟩)
    rw [t] at e
    change v.1 = j at e
    subst j
    obtain ⟨n,hn⟩ := R.diagonal v.1
    have h := m v.1 v.1
    have q := k.isLt
    omega
  rintro ⟨v,j,k⟩ ⟨w,i,l⟩ h t
  change w = v at h
  subst w
  have a : (P.partner g ⟨v,i,l⟩).1.1 = i := congrArg Prod.fst (P.typed g ⟨v,i,l⟩)
  have b : (P.partner g ⟨v,j,k⟩).1.1 = j := congrArg Prod.fst (P.typed g ⟨v,j,k⟩)
  have e : i = j := a.symm.trans ((congrArg Sigma.fst t).trans b)
  subst i
  rw [show l = k by apply Fin.ext; have := m v.1 j; omega]

include m in
theorem simple_lift_agreement (u : P.equalFibers) (i : I) (F : P.MatrixEvent) :
    P.graphProb (draws P.color) F = P.uniformLift R u i F ∧
    P.graphProb (draws P.color) F = P.uniformSimple F := by
  have a : (draws P.color).prob SimpleDraw = 1 := by
    simp only [Law.prob,P.all_simple R m,if_true]
    exact Law.avg_const _ _
  have t : 0 < (draws P.color).prob SimpleDraw := a.symm ▸ zero_lt_one
  rw [← P.lift_matrix_prob,P.liftLaw_eq_draws R m,← P.simple_matrix_prob F t]
  refine ⟨rfl,?_⟩
  unfold graphProb
  rw [Law.given_prob _ t,a,div_one]
  simp only [P.all_simple R m,true_and]

end Types.Parts
end GaussianWave

end

/-! A connected simple base in mathlib's graph language. Its natural
adjacency matrix supplies the expanding typed system. -/
noncomputable section
namespace GaussianWave.SimpleBase
open Fintype Matrix Types.Parts Config.Numbering Counting
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I)
  [DecidableRel G.Adj] (c : G.Connected)
  (d : ∀ i, 3 ≤ G.degree i)

omit [DecidableEq I] in
theorem row_sum (i : I) : (∑ j, G.adjMatrix ℕ i j) = G.degree i := by
  simp only [SimpleGraph.adjMatrix_apply,Finset.sum_boole,Nat.cast_id,
    ← G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]

def matrix (c : G.Connected) (d : ∀ i, 3 ≤ G.degree i) : DegreeMatrix I where
  d := G.adjMatrix ℕ
  q _ := (card I:ℝ)⁻¹
  positive _ := inv_pos.mpr (Nat.cast_pos.mpr (card_pos_iff.mpr c.nonempty))
  normalized := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr (card_pos_iff.mpr c.nonempty)).ne'
  balance i j := by rw [G.isSymm_adjMatrix.apply i j]
  connected i j := by
    have v := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (c i j)
    exact v.mono (fun a b e => by simp [SimpleGraph.adjMatrix_apply,e])
  minimum i := by rw [row_sum]; exact le_trans (by decide) (d i)
  branch := by
    obtain ⟨i⟩ := c.nonempty
    exact ⟨i,by rw [row_sum]; exact d i⟩

def pairing : (matrix G c d).types.Base :=
  Classical.choice ((matrix G c d).base_iff.mpr
    ⟨G.isSymm_adjMatrix,fun i => by simp [matrix,SimpleGraph.adjMatrix_apply]⟩)

theorem slots (i j : I) : (matrix G c d).types.degTo i j ≤ 1 := by
  rw [DegreeMatrix.count]
  by_cases h : G.Adj i j <;> simp [matrix,SimpleGraph.adjMatrix_apply,h]

theorem adjacent (i j : I) : (matrix G c d).types.adj i j ↔ G.Adj i j := by
  rw [← DegreeMatrix.positive_iff]
  by_cases h : G.Adj i j <;> simp [matrix,SimpleGraph.adjMatrix_apply,h]

theorem high (i : I) : 3 ≤ (matrix G c d).types.deg i := by
  change 3 ≤ ∑ j, G.adjMatrix ℕ i j
  rw [row_sum]
  exact d i

theorem bipartite_iff : (matrix G c d).types.BipartiteTypes ↔ G.Colorable 2 := by
  constructor
  · rintro ⟨P,a⟩
    refine ⟨SimpleGraph.Coloring.mk (fun i => if P i then (0:Fin 2) else 1) ?_⟩
    intro i j e
    obtain ⟨u,rfl⟩ := (adjacent G c d i j).mpr e
    by_cases b : P i
    · simp [b,(a i u).mp b]
    simp [b,not_not.mp (mt (a i u).mpr b)]
  rintro ⟨f⟩
  refine ⟨fun i => f i = 0,fun i u => ?_⟩
  have y := f.valid ((adjacent G c d _ _).mp ⟨u,rfl⟩)
  omega

theorem no_exceptions (a : ¬ G.Colorable 2) :
    (matrix G c d).expanding.exceptions = ∅ :=
  (matrix G c d).expanding.exceptions_empty (high G c d)
    (fun h => a ((bipartite_iff G c d).mp h))

def fibers (n : ℕ) (p : 0 < n) : (matrix G c d).types.Parts where
  N := n * card I
  n _ := n
  size := Nat.mul_pos p (card_pos_iff.mpr c.nonempty)
  ratio _ := by
    change (n:ℝ) = ((n * card I : ℕ):ℝ) * (card I:ℝ)⁻¹
    rw [Nat.cast_mul,mul_assoc,mul_inv_cancel₀ (Nat.cast_pos.mpr
      (card_pos_iff.mpr c.nonempty)).ne',mul_one]
  even i := by
    rw [DegreeMatrix.count]
    simp [matrix,SimpleGraph.adjMatrix_apply]

theorem three_laws (n : ℕ) (p : 0 < n) (i : I) (F : (fibers G c d n p).MatrixEvent) :
    let Q := fibers G c d n p
    Q.graphProb (draws Q.color) F = Q.uniformLift (pairing G c d) (fun _ _ => rfl) i F ∧
    Q.graphProb (draws Q.color) F = Q.uniformSimple F :=
  simple_lift_agreement _ _ (slots G c d) _ _ _

end GaussianWave.SimpleBase

end

/-! The simple-graph lift consequence of Theorem 1.9(i).
The test on unrestricted vectors uses the spectrum of the actual
real adjacency matrix of the base. The size parameter is the size of each fiber. -/

noncomputable section
namespace GaussianWave.SimpleBase
open Fintype Matrix Types.Parts Config.Numbering Counting
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I)
  [DecidableRel G.Adj] (c : G.Connected)
  (d : ∀ i, 3 ≤ G.degree i)

open Superposition
theorem spectrum_iff (l : ℝ) :
    (matrix G c d).types.meanOperator.HasEigenvalue l ↔
    l ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  have h : (matrix G c d).d.map (Nat.cast : ℕ → ℝ) = G.adjMatrix ℝ := by
    ext i j
    simp [matrix,SimpleGraph.adjMatrix_apply]
  rw [DegreeMatrix.old_spectrum,h]

variable {V : Type} (D : TypedTree (matrix G c d).types V)
    {Λ : Set ℝ} {ε p : ℝ}

theorem lift (a : ¬ G.Colorable 2) (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (j : ℕ) (e : 0 < ε) (pp : 0 < p) :
    ∃ n₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ (q : 0 < n) (i : I),
      let P := fibers G c d n q
      1 - p ≤ P.uniformLift (pairing G c d) (fun _ _ => rfl) i (fun A =>
        ∀ l ∈ Λ, ∀ ψ : P.Site → ℝ,
          ((∀ t, (∑ v, ψ ⟨t,v⟩) = 0) ∨ Disjoint Λ (spectrum ℝ (G.adjMatrix ℝ))) →
          length₂ ψ = 1 → length₂ (A *ᵥ ψ - l • ψ) ≤ δ →
          Xi D (matrix G c d).expanding j l
            (P.empiricalMatrix D (matrix G c d).expanding A (Real.sqrt P.N • ψ)) ≤ ε) := by
  obtain ⟨N,δ,h,z⟩ := nonbipartite_lift D (matrix G c d).expanding
    (pairing G c d) (high G c d) (fun t => a ((bipartite_iff G c d).mp t)) k r j e pp
  refine ⟨N,δ,h,fun n v q i => ?_⟩
  let P := fibers G c d n q
  have t : N ≤ P.N := v.trans (Nat.le_mul_of_pos_right n (card_pos_iff.mpr c.nonempty))
  simp only [Set.disjoint_left,← spectrum_iff G c d]
  exact z P t i

end GaussianWave.SimpleBase

end
