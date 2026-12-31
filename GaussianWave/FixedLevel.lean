import GaussianWave.MarkovIdentification

/-!
# Lemma 6.1 at one radius

The two laws incur the same volume correction in each region. After it
cancels, the quadratic and rank terms cancel in the weighted sum.
-/
noncomputable section
namespace GaussianWave.Process
open Matrix MeasureTheory ProbabilityTheory Region
open scoped Classical MatrixOrder

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ} (X : Process D) (E : Expanding B) (h : D.IsRegular l)
  (Y : Process D) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
  (M : X.SolutionL2 l) {k : ℕ} (f : X.IntrinsicFinite E h k)
include N G M f

/-- Equation (6.1), solved for the relative entropy on a contributing region. -/
theorem cross_entropy_at (S : Set V) (t : S.Finite) (w : AtRadius D E k S) :
    Region.F X.μ Y.μ S =
      entropy (Y.euclideanLaw E h S t) - entropy (X.euclideanLaw E h S t) +
        (moment (h.readLaw E X.μ S t) - h.dim E S t) / 2 := by
  letI := t.fintype
  let R := h.chart E S t
  obtain ⟨J, patch⟩ := w.patch E
  haveI : IsGaussian (law Y.μ S) := Y.gaussian_restriction G _
  have fx := (X.intrinsic_finite_iff E h k).mp f S t w
  have fy := (Y.read_wave E h N G S t).finite_entropy
  have volume (Z : Process D) (v : FiniteEntropy (h.readLaw E Z.μ S t)) :
      entropy (Z.euclideanLaw E h S t) =
        entropy (h.readLaw E Z.μ S t) + Real.log (R.compressed 1).det / 2 :=
    (R.volume_change 1 Matrix.PosDef.one v).2
  rw [volume Y fy, volume X fx, add_sub_add_right_eq_sub]
  have m := region_second M.square S
  have n := Y.region_moments E h N S
  exact R.cross_entropy m n ((R.finite_iff m n (X.supported_patch E h M patch R)).mpr fx)

/-- The signed identity (2.11) requires finite intrinsic entropy only at radius k. -/
theorem intrinsic_cost_at : X.difference E h Y k = -(X.levels Y E).value k := by
  let R : Statistic V := Y.intrinsicField E h - X.intrinsicField E h +
    (2 : ℝ)⁻¹ • (h.quadratic E X.μ - h.ranks E)
  have local_eq (S : Set V) (t : S.Finite) (w : AtRadius D E k S) :
      costField X.μ Y.μ ⟨S,t⟩ = R ⟨S,t⟩ := by
    have a := X.cross_entropy_at E h Y N G M f S t w
    rw [div_eq_inv_mul] at a
    exact a
  have total : D.L E k (costField X.μ Y.μ) = D.L E k R := by
    unfold TypedTree.L
    simp only [LinearMap.coe_mk, AddHom.coe_mk, contrast]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (congrArg₂ (· - ·)
      (local_eq _ _ ⟨i,.inl rfl⟩) (congrArg (· / 2) ?_))
    exact Finset.sum_congr rfl fun j _ => local_eq _ _ ⟨i,.inr ⟨j,rfl⟩⟩
  unfold difference intrinsic
  rw [← contrast_cost, total]
  unfold R
  rw [map_add, map_sub, map_smul, map_sub, X.quadratic_balance Y E h N G M,
    Y.rank_balance E h N G, sub_self, smul_zero, add_zero, neg_sub]

end GaussianWave.Process

end
