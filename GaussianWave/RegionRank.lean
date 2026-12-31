import GaussianWave.TypicalEntropy
import GaussianWave.RegionDimensions

/-! Identify the interior equations used for Gaussian covariance with the
constraints that define intrinsic entropy in Definition 2.4. -/

noncomputable section
namespace GaussianWave.Paper
open Matrix Region
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {k : ℕ} {S : Set V} {l : ℝ}

/-- Each region in the entropy contrast is finite, and the equations on
its actual interior suffice for the covariance calculation. -/
theorem region_geometry (E : Expanding B) (q : Process.AtRadius D E k S) :
    S.Finite ∧ D.Patch S (D.insideVertices S) := by
  obtain ⟨a,rfl|⟨i,rfl⟩⟩ := q
  · rw [D.inside_ball E]
    exact ⟨D.ball_finite _ _, D.ball_patch E _ _⟩
  have t : D.graph.Adj (D.root E a) (D.site (D.root_type E a) (some i)) :=
    (D.slots (D.root_type E a) i).property
  refine ⟨D.lens_finite _ _ _, ?_⟩
  cases k with
  | zero =>
    rw [D.inside_edge E t]
    exact D.edge_patch E t
  | succ j =>
    rw [D.inside_lens E t]
    exact D.lens_patch E t j

/-- Lemma 4.1. At a regular energy the Gaussian covariance on each
region has image equal to the solution space and rank equal to
the number of boundary vertices. -/
theorem lemma_4_1 (E : Expanding B) (h : D.IsRegular l) (q : Process.AtRadius D E k S) :
    letI := (region_geometry E q).1.fintype
    LinearMap.range (covMat (D.covariance l) S).mulVecLin =
      LinearMap.ker (D.constraintMatrix S l).mulVecLin ∧
    (covMat (D.covariance l) S).rank = (D.boundaryVertices S).ncard := by
  letI := (region_geometry E q).1.fintype
  have P := (region_geometry E q).2
  have eqs : (P.equations l).mulVecLin = (D.constraintMatrix S l).mulVecLin := by
    apply LinearMap.ext
    intro z
    funext i
    exact (P.evaluate l z i).trans (D.constraint_apply S l z i).symm
  have kernel_eq : D.covariance l = D.kernel (h.2.data.boundary E) := h.2.data.kernel_eq E
  have image : LinearMap.range (covMat (D.covariance l) S).mulVecLin =
      LinearMap.ker (D.constraintMatrix S l).mulVecLin := by
    rw [kernel_eq, P.range_eq, eqs]
  exact ⟨image, by rw [Matrix.rank, image, D.solution_rank E]⟩

end GaussianWave.Paper

end
