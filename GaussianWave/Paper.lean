import GaussianWave.MainResults
import GaussianWave.SupportLimits
import GaussianWave.WindowSelection
import GaussianWave.FixedLevel
import GaussianWave.RegionRank

/-!
# Results in the order of the paper

Theorem 1.9 is stated in full in MainResults.lean. Here its second part
is isolated to display the exact hypotheses. The tree results below use
the independent draws of Definition 1.12. All process laws in this file
are invariant under type-preserving automorphisms by construction.
-/

noncomputable section
namespace GaussianWave.Paper
open Filter Topology Set MeasureTheory ProbabilityTheory Matrix Counting Config Fintype
open Config.Numbering Types.Parts Superposition
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) {l ε : ℝ}

/-- Even the largest bad fraction among all real eigenbases tends to zero.
The denominator is the number of vertices, including energies outside Λ. -/
theorem theorem_1_9_ii {Λ : Set ℝ} (c : IsCompact Λ) (r : ∀ t ∈ Λ, D.IsRegular t)
    (k : ℕ) (e : 0 < ε) (α : ℝ) (a : 0 < α) :
    Tendsto (fun Q : B.Parts => (draws Q.color).prob
      (fun g => ∃ b : Q.Modes g, α <
        ((Finset.univ.filter (fun i => b.energy i ∈ Λ ∧
          ε < Xi D E k (b.energy i) (Q.modeLaw D E g b i))).card : ℝ) / Q.N))
      (large B) (𝓝 0) := by
  have bound := EverySize.configuration_basis D E Λ c r k e a
  simpa only [graphProb, basisFailure, empiricalMatrix_eq] using bound

/-- Use the same ε for spectral mass loss and ball accuracy. The limit
runs through all admissible sizes. -/
theorem corollary_1_10 (k : ℕ) (e : 0 < ε) :
    ∃ Λ : Set ℝ, IsCompact Λ ∧ (∀ t ∈ Λ, D.IsRegular t) ∧
      Tendsto (fun Q : B.Parts => (draws Q.color).prob (fun g => ∃ b : Q.Modes g,
        ((Finset.univ.filter (fun i => b.energy i ∈ Λ ∧
          Xi D E k (b.energy i) (Q.modeLaw D E g b i) ≤ ε)).card : ℝ) <
          (1 - D.traceMass E D.nonregular - ε) * Q.N)) (large B) (𝓝 0) := by
  obtain ⟨Λ, c, r, mass⟩ := mass_corollary D E e
  refine ⟨Λ, c, r, (all_limit E).mp ?_⟩
  exact mass (enumerate E) (growing _ (increasing E)) k ε e

/-- Theorem 1.11 holds even at the interior exceptional energies of
the (d,2) case. The strict inequalities in bulk exclude zero. -/
theorem theorem_1_11 {C : Types Bool} (b : Biregular.Data C) (T : TypedTree C V)
    {Λ : Set ℝ} (c : IsCompact Λ) (r : Λ ⊆ Biregular.bulk C)
    (k : ℕ) (e : 0 < ε) {p : ℝ} (hp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : C.Parts, N₀ ≤ Q.N →
      1 - p ≤ (draws Q.color).prob (fun g => ∀ t ∈ Λ, ∀ ψ : Q.Site → ℝ,
        length₂ ψ = 1 → length₂ (Q.matrix (Q.draw g) *ᵥ ψ - t • ψ) ≤ δ →
        Xi T b.expanding k t (Q.empirical T b.expanding g (Real.sqrt Q.N • ψ)) ≤ ε) :=
  b.all_almost T c r k e hp

/-- Ψ at the normalization K, before dividing by the weighted root deviation. -/
def wave (h : D.IsRegular l) : Process D := (h.unique_wave E).exists.choose

/-- Here the mean and second kernel already specify the target.
The eigenvector equation follows from the kernel. -/
theorem theorem_1_13 (h : D.IsRegular l) (X : Process D) (p : X.IndependentTypical E)
    (mean : ∀ x, (∫ z, z x ∂X.μ) = 0)
    (kernel : ∀ x y, (∫ z, z x * z y ∂X.μ) = D.covariance l x y) :
    X.μ = (wave D E h).μ := by
  obtain ⟨G, N⟩ := (h.unique_wave E).exists.choose_spec
  exact X.typical_wave E h _ N G ((X.independent_iff_fresh E).mp p) ⟨mean, kernel⟩

/-- Joint Gaussianity needs only regularity. The extra exclusion
is inside the second conjunct, which identifies the particular wave. -/
theorem theorem_1_14 (h : D.IsRegular l) (X : Process D) (p : X.IndependentTypical E)
    (mean : ∀ x, (∫ z, z x ∂X.μ) = 0)
    (moment : ∀ x, MemLp (fun z => z x) 2 X.μ)
    (solve : ∀ x, ∀ᵐ z ∂X.μ, (∑ i, z (D.nbr x i)) = l * z x) :
    X.Gaussian ∧ (l ∉ E.exceptions →
      X.μ = (((wave D E h).unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ) := by
  obtain ⟨G, N⟩ := (h.unique_wave E).exists.choose_spec
  obtain ⟨gaussian, scale⟩ := X.independent_identification E h p mean moment solve
  exact ⟨fun v => gaussian v, fun ok => scale ok _ G N⟩

/-- The two experiments use one coefficient vector for the graph. Empty
windows count as failures. The last clause allows either normalization
and every perturbation within the stated vanishing norm bound. -/
theorem proposition_1_16 (r : D.IsRegular l) (k : ℕ) (e : 0 < ε) :
    Tendsto (fun h => limsup (fun Q : B.Parts => Q.chance (fun g ξ =>
      let A := Q.proj g (l-h) (l+h)
      A.rank = 0 ∨ ε < ballDist D E k
        (Q.empirical D E g (Real.sqrt Q.N • ((Real.sqrt A.rank)⁻¹ • (A *ᵥ ξ))))
        (waveProfile D E l 1))) (large B)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => limsup (fun Q : B.Parts => Q.chance (fun g ξ =>
      let A := Q.proj g (l-h) (l+h)
      A.rank = 0 ∨ ε < ballDist D E k
        (Q.empirical D E g (Real.sqrt Q.N • unitDir (Superposition.raw A ξ)))
        (waveProfile D E l 1))) (large B)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) →
      Tendsto (fun h => limsup (fun Q : B.Parts =>
        Q.chance (Q.superFailure D E k {l} h ε (τ Q.N))) (large B)) (𝓝[>] 0) (𝓝 0) :=
  ⟨EverySize.gaussian_superposition D E r k e, EverySize.haar_superposition D E r k e,
    EverySize.nested_common D E {l} isCompact_singleton (by simpa using r) k e⟩

/-- Proposition 2.7 identifies the star marginals at equality.
For equality of laws one also needs the separation in Lemma 2.8. -/
theorem full_law_of_equalities (h : D.IsRegular l) (X Y : Process D)
    (M : X.Eigen (D.covariance l)) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
    (finite : ∀ k, X.IntrinsicFinite E h k)
    (star : X.delta E (E.frames l) = Y.delta E (E.frames l))
    (levels : ∀ k, X.difference E h Y (k+1) = X.difference E h Y k) :
    X.μ = Y.μ := by
  have sol := M.solution E h
  have fin := X.finite_of_local Y E h M N G (E.frames l)
    (X.local_of_intrinsic E h Y N G sol finite)
  have same := (h.comparison E X Y (E.frames l) M N G fin).2.mp star
  have sep := (X.level_comparison E h Y N G sol finite).2.1.mp levels
  exact X.markov_unique Y sep (Y.gaussian_markov E h N G) same

end GaussianWave.Paper
