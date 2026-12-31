import GaussianWave.BipartiteObstruction
import GaussianWave.BranchPaths
import GaussianWave.SimpleLifts

/-! The two conclusions of Theorem 1.9 have different domains.
The second is unconditional on the compact regular set. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

open Config.Numbering Types.Parts Superposition
variable (D : TypedTree B V) (E : Expanding B) {l : ℝ}

theorem theorem_1_9 {Λ : Set ℝ} (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (j : ℕ) {ε : ℝ} (e : 0 < ε) :
    (Disjoint Λ E.exceptions → ∀ p : ℝ, 0 < p →
      ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, N₀ ≤ Q.N →
        1 - p ≤ (draws Q.color).prob (fun g => ∀ l ∈ Λ, ∀ ψ : Q.Site → ℝ,
          ((∀ i, (∑ v, ψ ⟨i,v⟩) = 0) ∨ Disjoint Λ (spectrum ℝ B.degreeMatrix)) →
          length₂ ψ = 1 → length₂ (Q.matrix (Q.draw g) *ᵥ ψ - l • ψ) ≤ δ →
          Xi D E j l (Q.empirical D E g (Real.sqrt Q.N • ψ)) ≤ ε)) ∧
    (∀ α : ℝ, 0 < α → Tendsto (fun Q : B.Parts => (draws Q.color).prob
      (fun g => ∃ b : Q.Modes g, α <
        ((Finset.univ.filter (fun i => b.energy i ∈ Λ ∧
          ε < Xi D E j (b.energy i) (Q.modeLaw D E g b i))).card : ℝ) / Q.N))
      (large B) (𝓝 0)) := by
  constructor
  · intro o p a
    simp only [Set.disjoint_left,← Types.degree_spectrum]
    exact theorem_1_9_i D E k r (fun _ h => Set.disjoint_left.mp o h) j e a
  intro α b
  have z := EverySize.configuration_basis D E Λ k r j e b
  simp only [graphProb,basisFailure,empiricalMatrix_eq] at z
  exact z

theorem independent_1_16 (h : D.IsRegular l) :
    ∃! Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧ Y.IndependentTypical E ∧
      (Y.unitWave E).rootSecond E = 1 ∧
      ∀ X : Process D, X.IndependentTypical E →
        (∀ x, (∫ z, z x ∂X.μ) = 0) →
        (∀ x, MemLp (fun z => z x) 2 X.μ) →
        (∀ x, ∀ᵐ z ∂X.μ, (∑ i, z (D.nbr x i)) = l * z x) →
        (∀ {J : Type} [Fintype J] (v : J → V), IsGaussian (X.μ.map (restrictLabels v))) ∧
        (l ∉ E.exceptions →
           X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ) := by
  obtain ⟨Y,G,N,u,identify⟩ := theorem_1_16 D E h
  have p : Y.IndependentTypical E := ⟨enumerate E,increasing E,
    (field_along D E _ (increasing E) Y G).2 _ h N⟩
  refine ⟨Y,⟨G,N,p,u,?_⟩,?_⟩
  · intro X w m s t
    haveI := D.countable
    exact identify X ((X.independent_iff_fresh E).mp w) ⟨m,s,ae_all_iff.mpr t⟩
  intro W z
  exact (h.unique_wave E).unique ⟨z.1,z.2.1⟩ ⟨G,N⟩

end GaussianWave

end
