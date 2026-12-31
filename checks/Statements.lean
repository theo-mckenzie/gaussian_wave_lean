import GaussianWave

/-! Check the manuscript claims through the single public import. -/
noncomputable section
namespace GaussianWave.ReaderContracts
open Filter Topology Set MeasureTheory ProbabilityTheory Matrix Counting Config Fintype
open Config.Numbering Types.Parts Superposition
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) {l ε : ℝ}

-- 1.9(i). The thresholds precede the graph, energy, and vector.
example {Λ : Set ℝ} (c : IsCompact Λ) (r : ∀ t ∈ Λ, D.IsRegular t)
    (o : Disjoint Λ E.exceptions) (k : ℕ) (e : 0 < ε) {p : ℝ} (hp : 0 < p) :
    ∃ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, n ≤ Q.N →
      1 - p ≤ (draws Q.color).prob (fun g => ∀ t ∈ Λ, ∀ v : Q.Site → ℝ,
        ((∀ i, (∑ j, v ⟨i,j⟩) = 0) ∨ Disjoint Λ (spectrum ℝ B.degreeMatrix)) →
        length₂ v = 1 → length₂ (Q.matrix (Q.draw g) *ᵥ v - t • v) ≤ δ →
        Xi D E k t (Q.empirical D E g (Real.sqrt Q.N • v)) ≤ ε) :=
  (theorem_1_9 D E c r k e).1 o p hp

-- 1.9(ii). No excluded regular energies. A single bad basis is a failure.
example {Λ : Set ℝ} (c : IsCompact Λ) (r : ∀ t ∈ Λ, D.IsRegular t)
    (k : ℕ) (e : 0 < ε) {α : ℝ} (a : 0 < α) :
    Tendsto (fun Q : B.Parts => (draws Q.color).prob (fun g => ∃ b : Q.Modes g,
      α < ((Finset.univ.filter (fun j => b.energy j ∈ Λ ∧
        ε < Xi D E k (b.energy j) (Q.modeLaw D E g b j))).card : ℝ) / Q.N))
      (large B) (𝓝 0) :=
  Paper.theorem_1_9_ii D E c r k e α a

-- 1.10. The loss is measured by spectral mass.
example (k : ℕ) (e : 0 < ε) :
    ∃ Λ : Set ℝ, IsCompact Λ ∧ (∀ t ∈ Λ, D.IsRegular t) ∧
      Tendsto (fun Q : B.Parts => (draws Q.color).prob (fun g => ∃ b : Q.Modes g,
        ((Finset.univ.filter (fun i => b.energy i ∈ Λ ∧
          Xi D E k (b.energy i) (Q.modeLaw D E g b i) ≤ ε)).card : ℝ) <
          (1 - D.traceMass E D.nonregular - ε) * Q.N)) (large B) (𝓝 0) :=
  Paper.corollary_1_10 D E k e

-- 1.11. The open bands suffice for all unit vectors.
example {C : Types Bool} (b : Biregular.Data C) (T : TypedTree C V) {Λ : Set ℝ}
    (c : IsCompact Λ) (r : Λ ⊆ Biregular.bulk C) (k : ℕ) (e : 0 < ε) {p : ℝ} (hp : 0 < p) :
    ∃ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : C.Parts, n ≤ Q.N →
      1 - p ≤ (draws Q.color).prob (fun g => ∀ t ∈ Λ, ∀ v : Q.Site → ℝ,
        length₂ v = 1 → length₂ (Q.matrix (Q.draw g) *ᵥ v - t • v) ≤ δ →
        Xi T b.expanding k t (Q.empirical T b.expanding g (Real.sqrt Q.N • v)) ≤ ε) :=
  Paper.theorem_1_11 b T c r k e hp

-- 1.13. The prescribed kernel suffices without an equation hypothesis.
example (r : D.IsRegular l) (X : Process D) (p : X.IndependentTypical E)
    (mean : ∀ x, (∫ z, z x ∂X.μ) = 0)
    (K : ∀ x y, (∫ z, z x * z y ∂X.μ) = D.covariance l x y) :
    X.μ = ((r.unique_wave E).exists.choose).μ :=
  Paper.theorem_1_13 D E r X p mean K

-- 1.14. All finite tuples are Gaussian, even at exceptional regular energies.
example (r : D.IsRegular l) (X : Process D) (p : X.IndependentTypical E)
    (mean : ∀ x, (∫ z, z x ∂X.μ) = 0)
    (sq : ∀ x, MemLp (fun z => z x) 2 X.μ)
    (eqn : ∀ x, ∀ᵐ z ∂X.μ, (∑ i, z (D.nbr x i)) = l * z x) :
    (∀ {J : Type} [Fintype J] (v : J → V), IsGaussian (X.μ.map (fun z => z ∘ v))) ∧
    (l ∉ E.exceptions → X.μ = (((Paper.wave D E r).unitWave E).dilate
      (Real.sqrt (∑ i, B.w i * ∫ z, z (D.root E i) ^ 2 ∂X.μ))).μ) :=
  Paper.theorem_1_14 D E r X p mean sq eqn

-- 1.16. One draw, two normalizations and the same unit-variance target.
private def projectionLimit (t : ℝ) (k : ℕ) (δ : ℝ)
    (normalize : ∀ Q : B.Parts, (Q.Site → ℝ) → (Q.Site → ℝ)) : Prop :=
  Tendsto (fun h => limsup (fun Q : B.Parts => Q.chance (fun g ξ =>
    let A := Q.proj g (t-h) (t+h)
    let v := (Real.sqrt A.rank)⁻¹ • (A *ᵥ ξ)
    A.rank = 0 ∨ δ < ballDist D E k (Q.empirical D E g (Real.sqrt Q.N • normalize Q v))
      (waveProfile D E t 1))) (large B)) (𝓝[>] 0) (𝓝 0)

example (r : D.IsRegular l) (k : ℕ) (e : 0 < ε) :
    projectionLimit D E l k ε (fun _ v => v) ∧
    projectionLimit D E l k ε (fun _ v => unitDir v) ∧
    ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) →
      Tendsto (fun h => limsup (fun Q : B.Parts =>
        Q.chance (Q.superFailure D E k {l} h ε (τ Q.N))) (large B)) (𝓝[>] 0) (𝓝 0) :=
  Paper.proposition_1_16 D E r k e

-- 2.7 and 2.8. Compare every star first, then use equality at every level.
example (r : D.IsRegular l) (X Y : Process D)
    (M : X.Eigen (D.covariance l)) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
    (F : Frames B l) (finite : X.FiniteStars F) :
    X.delta E F = Y.delta E F ↔ ∀ x : V, X.starLaw (x := x) rfl = Y.starLaw (x := x) rfl :=
  (r.comparison E X Y F M N G finite).2

example (r : D.IsRegular l) (X Y : Process D)
    (M : X.Eigen (D.covariance l)) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
    (finite : ∀ k, X.IntrinsicFinite E r k)
    (star : X.delta E (E.frames l) = Y.delta E (E.frames l))
    (levels : ∀ k, X.difference E r Y (k+1) = X.difference E r Y k) :
    X.μ = Y.μ :=
  Paper.full_law_of_equalities D E r X Y M N G finite star levels

-- 4.1. Both the image and the rank are checked on the actual regions.
open Region in
example (r : D.IsRegular l) {k : ℕ} {S : Set V} (q : Process.AtRadius D E k S) :
    letI := (Paper.region_geometry E q).1.fintype
    LinearMap.range (covMat (D.covariance l) S).mulVecLin =
      LinearMap.ker (D.constraintMatrix S l).mulVecLin ∧
    (covMat (D.covariance l) S).rank = (D.boundaryVertices S).ncard :=
  Paper.lemma_4_1 E r q

-- 6.1. Finiteness is assumed only at the radius in the conclusion.
example (r : D.IsRegular l) (X Y : Process D) (N : Y.Eigen (D.covariance l))
    (G : Y.Gaussian) (M : X.SolutionL2 l) (k : ℕ) (f : X.IntrinsicFinite E r k) :
    X.difference E r Y k = -(X.levels Y E).value k :=
  X.intrinsic_cost_at E r Y N G M f

variable (u : ℝ → ∀ (Q : B.Parts) g, Q.Modes g)

-- 8.2. The selected index and window average have different failure events.
example (r : D.IsRegular l) (k : ℕ) (e : 0 < ε) :
    Tendsto (fun h => limsup (fun Q : B.Parts => (draws Q.color).mean
      (fun g => Q.sampledFailure D E g (u h Q g) l h k ε)) (large B)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => limsup (fun Q : B.Parts => (draws Q.color).prob
      (Q.farAverage D E l h ε)) (large B)) (𝓝[>] 0) (𝓝 0) :=
  EverySize.cor_window D E u l r k e

-- 8.3. Positive rank, a strict tail cutoff, and the order N, h, M.
example (M h : ℝ) (Q : B.Parts) :
    EverySize.rootTail D E u l M h Q = (draws Q.color).mean (fun g =>
      if q : 0 < Q.rankShare g (u h Q g) l h then
        weightedRootIntegral D E 0 (fun x => if M < |x| then x^2 else 0)
          (Q.averagedLaw D E g (u h Q g) l h q)
      else 0) := rfl

example (r : D.IsRegular l) (e : 0 < ε)
    (tail : Tendsto (fun M => limsup (fun h => limsup (EverySize.rootTail D E u l M h) (large B))
      (𝓝[>] (0:ℝ))) atTop (𝓝 0)) :
    Tendsto (fun h => limsup (fun Q : B.Parts =>
      (draws Q.color).mean (fun g => Q.selectionRisk D E g (u h Q g) l h ε) +
      (draws Q.color).prob (fun g => Q.mixtureFailure D E g (u h Q g) l h ε))
      (large B)) (𝓝[>] 0) (𝓝 0) :=
  EverySize.scale_one D E u l r tail e

-- A.1. Include the varying weighted trace in the continuity check.
example {Λ : Set ℝ} (r : ∀ t ∈ Λ, D.IsRegular t) (x y : V) :
    ContinuousOn (fun t => D.covariance t x y /
      (∑ i, B.w i * D.covariance t (D.root E i) (D.root E i))) Λ :=
  ratio_continuous D E Λ r x y

end GaussianWave.ReaderContracts

-- Display the two statements most useful for interpreting the hypotheses.
#check GaussianWave.theorem_1_9
#check GaussianWave.Paper.theorem_1_14
