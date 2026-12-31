import GaussianWave.WindowCovariance
import GaussianWave.ExceptionalEnergies

/-! Type means survive weak convergence even when second moments
drop. Test by all shifted truncated squares, type by type. -/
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

def NewVector (f : P.Site → ℝ) := ∀ i, (∑ v, f ⟨i,v⟩) = 0

theorem NewVector.amplify {P : B.Parts} {f : P.Site → ℝ} (h : P.NewVector f) :
    P.NewVector (P.amplify f) := by
  intro i
  simp only [Parts.amplify,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,h i,mul_zero]

theorem type_square_bound (g : Shuffle P.color) (f : P.Site → ℝ) (h : P.Normal f) (i : I) :
    P.testMean D E i g f (fun z => z none ^ 2) ≤ 1 / B.w i := by
  rw [le_div_iff₀ (B.positive i),mul_comm]
  have u (j : I) : 0 ≤ B.w j * P.testMean D E j g f (fun z => z none ^ 2) :=
    mul_nonneg (B.positive j).le (Law.mean_nonneg _ fun _ => sq_nonneg _)
  exact (Finset.single_le_sum (f := fun j => B.w j * P.testMean D E j g f
    (fun z => z none ^ 2)) (fun j _ => u j) (Finset.mem_univ i)).trans
      ((P.root_test D E g f (fun x => x^2)).le.trans h)

theorem shifted_square_bound (g : Shuffle P.color) (f : P.Site → ℝ) (h : P.Normal f)
    (a : P.NewVector f) (i : I) (c : ℝ) :
    P.testMean D E i g f (fun z => (z none + c)^2) ≤ 1 / B.w i + c^2 := by
  have u : P.testMean D E i g f (fun z => z none) = 0 := by
    rw [testMean,LawUniform_prod (P.root_pos i) (P.fresh_pos D E 1 i)]
    simp_rw [star_center]
    rw [Law.avg_const,Law.mean_uniform,a i,zero_div]
  have v := P.type_square_bound D E g f h i
  unfold testMean at u v ⊢
  let y := fun z => P.starImage D E i g f z none
  have w : (fun z => (y z + c)^2) =
      (fun z => y z^2) + (2*c) • y + fun _ => c^2 := by
    funext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change (Law.uniform _).mean (fun z => (y z + c)^2) ≤ _
  rw [w,map_add,map_add,map_smul,smul_eq_mul,Law.avg_const,show (Law.uniform
      (P.fresh_total D E 1 i)).mean y = 0 from u,mul_zero,add_zero]
  exact add_le_add_right v _

theorem centered_of_shift {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (m : MemLp f 2 μ) {C : ℝ}
    (p : ∀ c : ℝ, (∫ z, (f z + c)^2 ∂μ) ≤ C + c^2) :
    (∫ z, f z ∂μ) = 0 := by
  by_contra q
  let c := (C+1) / (∫ z, f z ∂μ)
  have f₁ := m.integrable (by norm_num)
  have u := p c
  simp_rw [show ∀ z, (f z+c)^2 = (f z)^2 + (2*c)*f z + c^2 from fun z => by ring] at u
  have j : Integrable (fun z => f z ^ 2 + 2 * c * f z) μ :=
    m.integrable_sq.add (f₁.const_mul _)
  rw [integral_add j (integrable_const _),
    integral_add m.integrable_sq (f₁.const_mul _),integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul,mul_assoc,
    show c * (∫ z, f z ∂μ) = C+1 from div_mul_cancel₀ _ q] at u
  have v := p 0
  simp only [add_zero,zero_pow (by decide : 2 ≠ 0)] at v
  linarith [integral_nonneg (μ := μ) (fun z => sq_nonneg (f z))]

theorem centered_limit {Z : ℕ → B.Parts} {g : ∀ n, Shuffle (Z n).color}
    {f : ∀ n, (Z n).Site → ℝ} {X : Process D}
    (t : Tendsto (fun n => (Z n).empirical D E (g n) (f n)) atTop (𝓝 (profile D E X)))
    (m : ∀ n, (Z n).Normal (f n)) (a : ∀ n, (Z n).NewVector (f n)) (x : V) :
    (∫ z, z x ∂X.μ) = 0 := by
  let i := D.ty x
  apply centered_of_shift (C := 1 / B.w i) ((square_limit D E t m).1 x)
  intro c
  have w (k : ℕ) : (∫ z, min ((z x+c)^2) (k:ℝ) ∂X.μ) ≤ 1 / B.w i + c^2 := by
    let r (z : Labels (B.deg i)) := min ((z none+c)^2) (k:ℝ)
    have u := star_limit D E i t r (by unfold r; fun_prop)
      (M := k) (fun z => ⟨by unfold r; positivity,min_le_right _ _⟩)
    rw [← X.same_star (x := x) rfl (D.root_type E i),Process.starLaw,
      integral_map (measurable_restrictLabels _).aemeasurable
        (Measurable.aestronglyMeasurable (by unfold r; fun_prop))] at u
    apply le_of_tendsto u
    filter_upwards with n
    exact (Law.mono _ (fun _ => min_le_left _ _)).trans
      ((Z n).shifted_square_bound D E (g n) (f n) (m n) (a n) i c)
  exact le_of_tendsto (truncate_limit (f := fun z : V → ℝ => z x + c)
    (by fun_prop) w).2 (.of_forall w)

end Types.Parts
end GaussianWave

end

/-! Persistent failures in the new space. A common compact set and a
common probability event are used for all vectors and all energies. -/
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

open Superposition

def AvoidsMean (Λ : Set ℝ) (B : Types I) :=
  ∀ l ∈ Λ, ¬ B.meanOperator.HasEigenvalue l

def newAlmost (Λ : Set ℝ) (u : ℝ) (g : Shuffle P.color) (z : ℝ × Profiles D E) :=
  ∃ f, P.Normal f ∧ P.meanError g f z.1 ≤ u ∧ z.2 = P.empirical D E g f ∧
    (P.NewVector f ∨ AvoidsMean Λ B)

def newFailure (Λ : Set ℝ) (A : ℝ → Profiles D E → Prop) (u : ℝ) (g : Shuffle P.color) :=
  ∃ z, P.newAlmost D E Λ u g z ∧ z.1 ∈ Λ ∧ ¬ A z.1 z.2

def allNew (Λ : Set ℝ) (A : ℝ → Profiles D E → Prop)
    (δ : ℝ) (g : Shuffle P.color) := ∀ l ∈ Λ, ∀ ψ : P.Site → ℝ,
      (P.NewVector ψ ∨ AvoidsMean Λ B) → length₂ ψ = 1 → length₂ (P.equationError g ψ l) ≤ δ →
      A l (P.empirical D E g (P.amplify ψ))

theorem identified_centered {X : Process D} {l : ℝ} (h : D.IsRegular l)
    (u : l ∉ E.exceptions) (a : X.FreshTypical E) (v : X.CenteredSolution l) :
    profile D E X = waveProfile D E l (Real.sqrt (X.rootSecond E)) := by
  let Y := (h.unique_wave E).exists.choose
  have f : Y.Gaussian ∧ Y.Eigen (D.covariance l) := (h.unique_wave E).exists.choose_spec
  have e := X.typical_scaled_outside Y E h f.2 f.1 a v u
  rw [waveProfile,dif_pos h]
  exact congrArg (profile D E) (Process.eq_of_law e)

namespace Model
variable (Z : ℕ → B.Parts) (U : Experiment Z) (T : Model Z U)
    (τ : ℕ → ℝ) {Λ : Set ℝ}

theorem center_new {l : ℝ} {X : Process D} (w : l ∈ Λ) (v : X.SolutionL2 l)
    (a : Persistent U (fun n => (Z n).newAlmost D E Λ (τ n)) (l,profile D E X)) :
    X.CenteredSolution l := by
  by_cases q : AvoidsMean Λ B
  · exact X.center_off_mean E v (q l w)
  obtain ⟨n,g,z,t,b⟩ := a.choose
  choose f m _ r e using b
  have h : Tendsto (fun j => (Z (n j)).empirical D E (g j) (f j)) atTop (𝓝 (profile D E X)) :=
    t.snd_nhds.congr' (.of_forall r)
  exact ⟨centered_limit D E h m (fun j => (e j).resolve_right q),v.square,v.equation⟩

include T in
theorem no_bad_new (rate : Tendsto τ atTop (𝓝 0)) (k : IsCompact Λ)
    (r : ∀ l ∈ Λ, D.IsRegular l) (o : ∀ l ∈ Λ, l ∉ E.exceptions)
    {A : ℝ → Profiles D E → Prop} (a : Accepts D E Λ A) :
    Tendsto (fun n => (U n).prob
      ((Z n).newFailure D E Λ A (τ n))) atTop (𝓝 0) := by
  obtain ⟨K,h,t,p⟩ := compact_profiles D E (realizes D E)
  let R (n : ℕ) (g : Shuffle (Z n).color) (z : ℝ × Profiles D E) :=
    (Z n).newAlmost D E Λ (τ n) g z ∧ z.1 ∈ Λ ∧ ¬ A z.1 z.2
  have w : ∀ z ∈ Λ ×ˢ K, ¬ Persistent U R z := by
    rintro ⟨l,L⟩ ⟨hl,hL⟩ b
    obtain ⟨X,rfl⟩ := p L hL
    have d : Persistent U (fun n => (Z n).newAlmost D E Λ (τ n)) (l,profile D E X) := by
      intro W hW y
      exact b W hW (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
        (fun _ => Law.prob_nonneg _ _) (fun _ => Law.prob_mono _ fun _ ⟨z,e,v⟩ => ⟨z,e,v.1⟩))
    have u : Persistent U (fun n => (Z n).almostMode D E (τ n)) (l,profile D E X) := by
      intro W hW y
      apply d W hW
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
        (fun _ => Law.prob_nonneg _ _) (fun _ => Law.prob_mono _ ?_)
      rintro _ ⟨z,e,f,c,j,i,_⟩
      exact ⟨z,e,f,c,j,i⟩
    obtain ⟨v,e,y⟩ := persistent_almost D E Z U τ rate u
    have m := identified_centered D E (r l hl) (o l hl) (model_fresh D E Z U T X y)
      (center_new D E Z U τ hl v d)
    have q := a l hl _ (show Real.sqrt (X.rootSecond E) ∈ Set.Icc (0:ℝ) 1 from
      ⟨Real.sqrt_nonneg _,by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt e⟩)
    rw [← m] at q
    obtain ⟨n,g,z,hz,_,f,bad⟩ := b.closure _ q
    exact bad (hz f)
  have y := compact_avoid (k.prod h) w
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
    (fun _ => Law.prob_nonneg _ _) (fun n => Law.prob_mono _ ?_)
  rintro g ⟨z,m,hz,q⟩
  have a' := m
  obtain ⟨f,e,_,j,_⟩ := a'
  exact ⟨z,⟨hz,j.symm ▸ t (Z n) g f e⟩,m,hz,q⟩

theorem new_success (Q : Law (Shuffle P.color)) (Λ : Set ℝ)
    (A : ℝ → Profiles D E → Prop) (δ : ℝ) :
    1 - Q.prob (P.newFailure D E Λ A (δ^2)) ≤
      Q.prob (P.allNew D E Λ A δ) := by
  let U := Q
  have r : U.prob (fun _ => True) = 1 := by simp [Law.prob,Law.avg_const]
  refine sub_le_iff_le_add.mpr ?_
  rw [← r]
  apply Law.prob_two
  intro g _
  refine or_iff_not_imp_left.mpr ?_
  unfold allNew
  push_neg
  rintro ⟨l,h,ψ,t,n,b,e⟩
  refine ⟨(l,P.empirical D E g (P.amplify ψ)),⟨P.amplify ψ,?_,?_,rfl,t.imp_left
    (fun v => v.amplify)⟩,h,e⟩
  · change P.squareMean (P.amplify ψ) ≤ 1
    rw [P.squareMean_amplify,← length_square,n,one_pow]
  · rw [P.amplified_residual]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) b _

end Model
end Types.Parts
end GaussianWave

end

/-! Theorem 1.9(i). The spectral condition for unrestricted vectors
is a separate disjunct in the same simultaneous event. -/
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

open Superposition
variable {Λ : Set ℝ} {ε p : ℝ}

namespace Ensemble
variable (F : Ensemble B)
theorem new_threshold {Λ : Set ℝ} (k : IsCompact Λ)
    (r : ∀ l ∈ Λ, D.IsRegular l) (o : ∀ l ∈ Λ, l ∉ E.exceptions) {A : ℝ → Profiles D E → Prop}
    (a : Accepts D E Λ A) {p : ℝ} (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, ∀ b : F.allowed Q, N₀ ≤ Q.N →
      1 - p ≤ (F.law Q b).prob (Q.allNew D E Λ A δ) := by
  by_contra! h
  choose Z b g bad using fun n => h n _ (Warming.pos n)
  obtain ⟨φ,m,t⟩ := strictMono_subseq_of_id_le (u := fun i => (Z i).N) g
  let L := fun n => F.law (Z (φ n)) (b (φ n))
  have T : Model (Z ∘ φ) L := F.model _ _ t
  have w := Model.no_bad_new D E (Z ∘ φ) L T (fun n => Warming.height (φ n) ^ 2)
    (by simpa using ((Warming.down.mono_right nhdsWithin_le_nhds).comp m.tendsto_atTop).pow 2) k r o a
  obtain ⟨n,y⟩ := (w.eventually (gt_mem_nhds pp)).exists
  exact (bad (φ n)).not_ge ((sub_le_sub_left (show (L n).prob _ < p from y).le 1).trans
    (Model.new_success D E (Z (φ n)) (L n) Λ A _))

theorem new_gaussian (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (o : ∀ l ∈ Λ, l ∉ E.exceptions) (j : ℕ) (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, ∀ y : F.allowed Q, N₀ ≤ Q.N →
      1 - p ≤ (F.law Q y).prob (Q.allNew D E Λ (GaussianAt D E j ε) δ) :=
  new_threshold D E F k r o
    (accept_Xi D E Λ (wave_continuous D E Λ r (D.covariance_continuous E Λ r)) j e) pp

end Ensemble

/-- The configuration law on the original finite probability space. -/
theorem theorem_1_9_i (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (o : ∀ l ∈ Λ, l ∉ E.exceptions) (j : ℕ) (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, N₀ ≤ Q.N →
      1 - p ≤ (draws Q.color).prob (fun g => ∀ l ∈ Λ, ∀ ψ : Q.Site → ℝ,
        ((∀ i, (∑ v, ψ ⟨i,v⟩) = 0) ∨ (∀ t ∈ Λ, ¬ B.meanOperator.HasEigenvalue t)) →
        length₂ ψ = 1 → length₂ (Q.matrix (Q.draw g) *ᵥ ψ - l • ψ) ≤ δ →
        Xi D E j l (Q.empirical D E g (Real.sqrt Q.N • ψ)) ≤ ε) := by
  obtain ⟨N,δ,d,w⟩ := Ensemble.new_gaussian D E (.configuration B) k r o j e pp
  exact ⟨N,δ,d,fun Q h => w Q trivial h⟩

def newEvent (Λ : Set ℝ) (j : ℕ) (ε δ : ℝ) : P.MatrixEvent :=
  fun M => ∀ l ∈ Λ, ∀ ψ : P.Site → ℝ,
    ((∀ i, (∑ v, ψ ⟨i,v⟩) = 0) ∨ (∀ t ∈ Λ, ¬ B.meanOperator.HasEigenvalue t)) →
    length₂ ψ = 1 → length₂ (M *ᵥ ψ - l • ψ) ≤ δ →
    Xi D E j l (P.empiricalMatrix D E M (Real.sqrt P.N • ψ)) ≤ ε

theorem newEvent_prob (Λ : Set ℝ) (j : ℕ) (ε δ : ℝ) (L : Law (Shuffle P.color)) :
    P.graphProb L (P.newEvent D E Λ j ε δ) =
      L.prob (P.allNew D E Λ (GaussianAt D E j ε) δ) := by
  unfold graphProb newEvent
  simp only [empiricalMatrix_eq]
  rfl

theorem theorem_1_9_i_simple (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (o : ∀ l ∈ Λ, l ∉ E.exceptions) (j : ℕ) (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, N₀ ≤ Q.N →
      1 - p ≤ Q.uniformSimple (Q.newEvent D E Λ j ε δ) := by
  obtain ⟨N,δ,d,w⟩ := Ensemble.new_gaussian D E (.simple B) k r o j e pp
  obtain ⟨c,h,N',b⟩ := simplicity B
  refine ⟨max N N',δ,d,fun Q u => ?_⟩
  rw [← Q.simple_matrix_prob _ (h.trans_le (b Q ((le_max_right _ _).trans u))),
    Q.newEvent_prob]
  exact w Q trivial ((le_max_left _ _).trans u)

/-- Independent uniform edge permutations on the specified paired base.
The proof also works for paired bases with multiple edges or loops. -/
theorem theorem_1_9_i_lift (R : B.Base) (k : IsCompact Λ)
    (r : ∀ l ∈ Λ, D.IsRegular l) (o : ∀ l ∈ Λ, l ∉ E.exceptions)
    (j : ℕ) (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, N₀ ≤ Q.N → ∀ i,
      1 - p ≤ Q.uniformLift R (R.fibers E Q) i (Q.newEvent D E Λ j ε δ) := by
  obtain ⟨N,δ,d,w⟩ := Ensemble.new_gaussian D E (.lift R) k r o j e pp
  refine ⟨N,δ,d,fun Q h i => ?_⟩
  rw [← Q.lift_matrix_prob R _ i, Q.newEvent_prob]
  exact w Q (R.fibers E Q) h

theorem nonbipartite_lift (R : B.Base) (d : ∀ i, 3 ≤ B.deg i) (n : B.Nonbipartite)
    (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l) (j : ℕ) (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, N₀ ≤ Q.N → ∀ i,
      1 - p ≤ Q.uniformLift R (R.fibers E Q) i (Q.newEvent D E Λ j ε δ) :=
  theorem_1_9_i_lift D E R k r (by simp [E.exceptions_empty d n]) j e pp

end Types.Parts
end GaussianWave

end

/-! Identify the exceptional spectrum for old vectors with the
spectrum of the actual integer degree matrix, cast to the reals. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace Types
def degreeMatrix (B : Types I) : Matrix I I ℝ := fun i j => B.degTo i j

theorem degree_operator (B : Types I) : B.meanOperator = B.degreeMatrix.toLin' := by
  apply LinearMap.ext
  intro f
  funext i
  change (∑ k, f (B.dst i k)) = ∑ j, (B.degTo i j:ℝ) * f j
  rw [← Finset.sum_fiberwise Finset.univ (B.dst i) (fun k => f (B.dst i k))]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ k ∈ B.slots i j, f (B.dst i k)) = _
  rw [Finset.sum_congr rfl (fun k (h : k ∈ B.slots i j) => congrArg f
    ((B.mem_slots i j k).mp h)),Finset.sum_const,nsmul_eq_mul]
  rfl

theorem degree_spectrum (B : Types I) (l : ℝ) :
    B.meanOperator.HasEigenvalue l ↔ l ∈ spectrum ℝ B.degreeMatrix := by
  rw [B.degree_operator,Module.End.hasEigenvalue_iff_mem_spectrum,Matrix.spectrum_toLin']

namespace Parts
variable (P : B.Parts)

theorem new_orthogonal (ψ : P.Site → ℝ) :
    P.NewVector ψ ↔ ∀ u : I → ℝ, (fun v : P.Site => u v.1) ⬝ᵥ ψ = 0 := by
  have s (u : I → ℝ) :
      (fun v : P.Site => u v.1) ⬝ᵥ ψ = ∑ i, u i * ∑ v, ψ ⟨i,v⟩ := by
    simp only [dotProduct,Fintype.sum_sigma,Finset.mul_sum]
  simp_rw [s]
  constructor
  · intro h u
    simp [show ∀ i, (∑ v, ψ ⟨i,v⟩) = 0 from h]
  intro h i
  simpa using h (fun j => if j = i then 1 else 0)

end Parts
end Types

namespace DegreeMatrix
open Types.Parts Superposition Config.Numbering
variable (M : DegreeMatrix I)

theorem real_degree : M.types.degreeMatrix = M.d.map (Nat.cast : ℕ → ℝ) := by
  ext i j
  change (M.types.degTo i j:ℝ) = M.d i j
  rw [M.count]

theorem old_spectrum (l : ℝ) :
    M.types.meanOperator.HasEigenvalue l ↔ l ∈ spectrum ℝ (M.d.map (Nat.cast : ℕ → ℝ)) := by
  rw [M.types.degree_spectrum,M.real_degree]

variable (D : TypedTree M.types V) {Λ : Set ℝ} {ε p : ℝ}

theorem all_vectors (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (o : Disjoint Λ M.expanding.exceptions) (w : Disjoint Λ (spectrum ℝ (M.d.map (Nat.cast : ℕ → ℝ))))
    (j : ℕ) (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : M.types.Parts, N₀ ≤ Q.N →
      1 - p ≤ (draws Q.color).prob (fun g => ∀ l ∈ Λ, ∀ ψ : Q.Site → ℝ,
        length₂ ψ = 1 → length₂ (Q.matrix (Q.draw g) *ᵥ ψ - l • ψ) ≤ δ →
        Xi D M.expanding j l (Q.empirical D M.expanding g (Real.sqrt Q.N • ψ)) ≤ ε) := by
  obtain ⟨N,δ,d,a⟩ := theorem_1_9_i D M.expanding k r
    (fun _ h => Set.disjoint_left.mp o h) j e pp
  refine ⟨N,δ,d,fun Q h => (a Q h).trans (Law.prob_mono _ ?_)⟩
  exact fun _ c l t ψ => c l t ψ (Or.inr fun x v u =>
    Set.disjoint_left.mp w v ((M.old_spectrum x).mp u))

theorem new_vectors (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (o : Disjoint Λ M.expanding.exceptions) (j : ℕ) (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : M.types.Parts, N₀ ≤ Q.N →
      1 - p ≤ (draws Q.color).prob (fun g => ∀ l ∈ Λ, ∀ ψ : Q.Site → ℝ,
        (∀ i, (∑ v, ψ ⟨i,v⟩) = 0) →
        length₂ ψ = 1 → length₂ (Q.matrix (Q.draw g) *ᵥ ψ - l • ψ) ≤ δ →
        Xi D M.expanding j l (Q.empirical D M.expanding g (Real.sqrt Q.N • ψ)) ≤ ε) := by
  obtain ⟨N,δ,d,a⟩ := theorem_1_9_i D M.expanding k r
    (fun _ h => Set.disjoint_left.mp o h) j e pp
  refine ⟨N,δ,d,fun Q h => (a Q h).trans (Law.prob_mono _ ?_)⟩
  exact fun _ c l t ψ y => c l t ψ (Or.inl y)

end DegreeMatrix
end GaussianWave

end

/-! Reading a bounded test at a single specified type separates an
old signal from every centered Gaussian scale, including zero. -/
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

open Clique Superposition
namespace Old

def probe (i : I) : RootTest I where
  read j x := if j = i then cut x else 0
  range j x := by
    split
    · exact Clique.balance.range () x
    · exact ⟨le_rfl,zero_le_one⟩
  diff j x y := by
    by_cases h : j = i
    · simp only [if_pos h]
      exact Clique.balance.diff () x y
    simp [h]

def EvenAt (X : Process D) (x : V) :=
  (X.μ.map (fun z => z x)).map (fun u => -u) = X.μ.map (fun z => z x)

include E in
theorem even_base {l : ℝ} (r : D.IsRegular l) (X : Process D)
    (u : X.Gaussian) (v : X.Eigen (D.covariance l)) (x : V) : EvenAt D X x := by
  let f : Fin 1 → V := fun _ => x
  haveI := u f
  have h := (X.finite_cov E (r.star_kernel E) v f).gaussian_projection (fun _ => 1)
  rw [Measure.map_map (continuous_label _).measurable (measurable_restrictLabels _)] at h
  have a : label (fun _ : Fin 1 => 1) ∘ restrictLabels f = fun z => z x := by
    ext z
    simp [label,dotProduct,restrictLabels,f]
  rw [a] at h
  unfold EvenAt
  rw [h,gaussianReal_map_neg,neg_zero]

theorem even_scale (X : Process D) (x : V) (e : EvenAt D X x) (t : ℝ) :
    EvenAt D (X.dilate t) x := by
  let μ := X.μ.map (fun z => z x)
  have u : Measurable (fun z : ℝ => t*z) := by fun_prop
  have n : Measurable (fun z : ℝ => -z) := by fun_prop
  have a : (X.dilate t).μ.map (fun z => z x) = μ.map (fun z => t*z) := by
    change (X.μ.map (fun z => t • z)).map _ =
      (X.μ.map (fun z => z x)).map (fun z => t*z)
    rw [Measure.map_map (measurable_pi_apply _) (measurable_const_smul _),
      Measure.map_map u (measurable_pi_apply _)]
    rfl
  unfold EvenAt
  rw [a,Measure.map_map n u]
  have b : μ.map (fun z => -z) = μ := e
  have s := congrArg (Measure.map (fun z => t*z)) b
  rw [Measure.map_map u n] at s
  simpa [Function.comp_def] using s

theorem half (X : Process D) (x : V) (e : EvenAt D X x) :
    (∫ z, cut (z x) ∂X.μ) = 1/2 := by
  let μ := X.μ.map (fun z => z x)
  have m : Continuous cut := by unfold cut; fun_prop
  have b : μ.map (fun z => -z) = μ := e
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (measurable_pi_apply x).aemeasurable
  have i : Integrable cut μ :=
    .of_bound m.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cut z from (Clique.balance.range () z).1)]
      exact (Clique.balance.range () z).2))
  have y := congrArg (fun ν => ∫ z, cut z ∂ν) b
  dsimp only at y
  rw [integral_map (by fun_prop) m.aestronglyMeasurable] at y
  simp_rw [reflect] at y
  rw [integral_sub (integrable_const _) i,integral_const] at y
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at y
  rw [← integral_map (measurable_pi_apply x).aemeasurable m.aestronglyMeasurable]
  change (∫ z, cut z ∂μ) = _
  linarith

theorem probe_wave {l : ℝ} (r : D.IsRegular l) (s : ℝ) (k : ℕ) (i : I) :
    rootValue D E k (probe i) (waveProfile D E l s) = B.w i * (1/2) := by
  rw [waveProfile,dif_pos r,root_profile,Finset.sum_eq_single i]
  · let Y := (r.unique_wave E).exists.choose
    have g : Y.Gaussian ∧ Y.Eigen (D.covariance l) := (r.unique_wave E).exists.choose_spec
    simp only [probe,if_true]
    exact congrArg (B.w i * ·) (half D _ _ (even_scale D _ _ (even_scale D _ _
      (even_base D E r Y g.1 g.2 _) _) _))
  · intro j _ n
    simp [probe,n]
  · simp

theorem type_average (u : I → ℝ) :
    P.roots.mean (fun v => u v.1) = ∑ i, B.w i * u i := by
  rw [roots,Law.mean_uniform,P.sites,Fintype.sum_sigma,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have p : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  change (∑ _ : Fin (P.n i), u i) / (P.N:ℝ) = _
  rw [Finset.sum_const,Finset.card_univ,card_fin,nsmul_eq_mul,P.ratio]
  field_simp

theorem probe_signal (g : Shuffle P.color) (u : I → ℝ) (k : ℕ) (i : I) :
    rootValue D E k (probe i) (P.empirical D E g (fun v => u v.1)) =
      B.w i * cut (u i) := by
  rw [root_empirical,type_average P (fun j => (probe i).read j (u j))]
  simp [probe]

theorem probe_gap {l : ℝ} (r : D.IsRegular l) (g : Shuffle P.color) (u : I → ℝ)
    (k : ℕ) (i : I) :
    |B.w i * (cut (u i) - 1/2)| / 3 ≤
      Xi D E k l (P.empirical D E g (fun v => u v.1)) := by
  apply le_ciInf
  intro s
  have t := root_control D E k (probe i) (P.empirical D E g (fun v => u v.1))
    (waveProfile D E l s)
  rw [probe_wave D E r,probe_signal] at t
  rw [mul_sub,div_le_iff₀ (by norm_num : (0:ℝ)<3),mul_comm _ (3:ℝ)]
  exact t

theorem positive_probe {x : ℝ} (p : x ≠ 0) : cut x - 1/2 ≠ 0 := by
  unfold cut
  simp only [min_def,max_def]
  split_ifs <;> intro h <;> apply p <;> linarith

end Old
end Types.Parts
end GaussianWave

end

/-! Necessity of the extra spectral condition, in the typed metric.
A single type-constant witness works on every graph at each size. -/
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

open Superposition
namespace Old

def mass (B : Types I) (v : I → ℝ) := ∑ i, B.w i * (v i)^2

theorem mass_pos {v : I → ℝ} {i : I} (h : v i ≠ 0) : 0 < mass B v := by
  exact (mul_pos (B.positive i) (sq_pos_of_ne_zero h)).trans_le
    (Finset.single_le_sum (f := fun j => B.w j * v j ^ 2)
      (fun j _ => mul_nonneg (B.positive j).le (sq_nonneg _)) (Finset.mem_univ i))

theorem old_energy (v : I → ℝ) :
    Superposition.energy (fun x : P.Site => v x.1) = (P.N:ℝ) * mass B v := by
  rw [Superposition.energy,Fintype.sum_sigma,mass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ _ : Fin (P.n i), v i ^ 2) = _
  rw [Finset.sum_const,Finset.card_univ,card_fin,nsmul_eq_mul,P.ratio,mul_assoc]

theorem action_old (g : Shuffle P.color) (v : I → ℝ) :
    P.matrix (P.draw g) *ᵥ (fun x : P.Site => v x.1) =
      fun x => B.meanOperator v x.1 := by
  funext x
  rw [P.action,B.degree_operator,Matrix.toLin'_apply]
  have t (j : P.Out x) : (P.peer (P.draw g) x j).1 = j.1 :=
    congrArg Prod.fst (P.typed g (P.send x j))
  simp only [t]
  change (∑ j : (Σ i, Fin (B.degTo x.1 i)), v j.1) = ∑ i, (B.degTo x.1 i:ℝ) * v i
  simp [Fintype.sum_sigma]

theorem amplified_old (v : I → ℝ) (h : 0 < mass B v) :
    P.amplify (unitDir (fun x : P.Site => v x.1)) =
    fun x => v x.1 / Real.sqrt (mass B v) := by
  have t : 0 < (P.N:ℝ) := Nat.cast_pos.mpr P.size
  funext x
  rw [amplify,unitDir,length₂,old_energy,Real.sqrt_mul t.le]
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp

theorem not_new {v : I → ℝ} {i : I} (h : v i ≠ 0) :
    ¬ P.NewVector (unitDir (fun x : P.Site => v x.1)) := by
  intro q
  have t := q.amplify i
  rw [amplified_old P v (mass_pos h)] at t
  have u : 0 < P.n i := by simpa using P.root_pos i
  have p : 0 < mass B v := mass_pos h
  simp only [Finset.sum_const,Finset.card_univ,card_fin,nsmul_eq_mul] at t
  exact (mul_ne_zero (Nat.cast_pos.mpr u).ne' (div_ne_zero h (Real.sqrt_pos.mpr p).ne')) t

theorem obstruction {l : ℝ} (r : D.IsRegular l) (m : l ∈ spectrum ℝ B.degreeMatrix) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Q : B.Parts, ∃ ψ : Q.Site → ℝ, length₂ ψ = 1 ∧ ¬ Q.NewVector ψ ∧
      ∀ g : Shuffle Q.color, Q.matrix (Q.draw g) *ᵥ ψ = l • ψ ∧
        ∀ k, ε ≤ Xi D E k l (Q.empirical D E g (Real.sqrt Q.N • ψ)) := by
  obtain ⟨v,w,t⟩ := ((B.degree_spectrum l).mpr m).exists_hasEigenvector
  have z := Module.End.mem_eigenspace_iff.mp w
  obtain ⟨i,h⟩ : ∃ i, v i ≠ 0 := by
    by_contra! b
    exact t (funext b)
  have p : 0 < mass B v := mass_pos h
  let u := fun j => v j / Real.sqrt (mass B v)
  have n : u i ≠ 0 := div_ne_zero h (Real.sqrt_pos.mpr p).ne'
  refine ⟨|B.w i * (Clique.cut (u i) - 1/2)|/3,
    div_pos (abs_pos.mpr (mul_ne_zero (B.positive i).ne' (positive_probe n))) (by norm_num),?_⟩
  intro Q
  refine ⟨unitDir (fun x : Q.Site => v x.1),unit_length ?_,not_new Q h,fun g => ⟨?_,?_⟩⟩
  · rw [old_energy]
    exact mul_pos (Nat.cast_pos.mpr Q.size) p
  · rw [unitDir,mulVec_smul,action_old,z,smul_comm]
    rfl
  intro k
  change _ ≤ Xi D E k l (Q.empirical D E g (Q.amplify _))
  rw [amplified_old Q v p]
  exact probe_gap D E Q r g u k i

end Old
end Types.Parts
end GaussianWave

end

/-! A cubic cover has the same adjacency operator and resolvent
entries after forgetting the vertex types. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

namespace TypedTree
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (d : ∀ i, B.deg i = 3)

def asCubic : TypedTree Cubic.B V where
  graph := D.graph
  tree := D.tree
  ty _ := ()
  slots {x _} _ := (finCongr (d (D.ty x)).symm).trans (D.slots (x := x) rfl)
  slot_type := by intros; rfl

theorem cubic_op (S : Set V) : (D.asCubic d).adjacency S = D.adjacency S := by
  have t : (D.asCubic d).op 0 = D.op 0 := by
    funext u x
    rw [op,op,← D.sum_neighbors,← (D.asCubic d).sum_neighbors]
    rfl
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  change S.indicator ((D.asCubic d).op 0 (S.indicator u)) =
    S.indicator (D.op 0 (S.indicator u))
  rw [t]

theorem cubic_column (S : Set V) : (D.asCubic d).column S = D.column S := by
  unfold column
  rw [D.cubic_op d]

include d in
theorem cubic_regular {l : ℝ} : D.IsRegular l ↔ l^2 < 8 := by
  have v : (D.asCubic d).IsRegular l ↔ l^2 < 8 := by
    rw [Band.regular_band Cubic.expanding]
    norm_num [Band.forward,Cubic.B]
  rw [← v, IsRegular,IsRegular,D.cubic_op d]
  refine and_congr_right fun _ => ⟨fun h => ⟨?_,?_⟩,fun h => ⟨?_,?_⟩⟩
  · simp only [D.cubic_column d]
    exact h.diagonal
  · simp only [D.cubic_column d]
    exact h.cavity
  · have j := h.diagonal
    simp only [D.cubic_column d] at j
    exact j
  · have j := h.cavity
    simp only [D.cubic_column d] at j
    exact j

end TypedTree
end GaussianWave

end

/-! The four-type K₄ example at −1 after Corollary 1.10. The one-type projection
and the full radial kernel after forgetting colors are treated in
CliqueConstruction. The type-sensitive witness here works pointwise
on the original degree-matrix model. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

namespace FourTypes
open Types.Parts Types.Parts.Old Clique Superposition Counting Config Config.Numbering
attribute [local instance 2000] Types.Parts.shFinite

def M : DegreeMatrix (Fin 4) where
  d i j := if i = j then 0 else 1
  q _ := 1/4
  positive _ := by norm_num
  normalized := by norm_num
  balance i j := by simp [eq_comm]
  connected i j := by
    by_cases h : i = j
    · subst j
      exact .refl
    exact .single (by simp [h])
  minimum i := by fin_cases i <;> decide
  branch := ⟨0,by decide⟩

theorem cubic (i : Fin 4) : M.types.deg i = 3 := by
  change (∑ j, if i = j then 0 else 1) = 3
  fin_cases i <;> decide

theorem triangle : M.types.OddCircuit := by
  have h (i j : Fin 4) (e : i ≠ j) : M.types.adj i j :=
    (M.positive_iff i j).mp (by simp [M,e])
  exact ⟨0,3,((Types.TypeWalk.nil.snoc (h 0 1 (by decide))).snoc (h 1 2 (by decide))).snoc
    (h 2 0 (by decide)),⟨1,rfl⟩⟩

theorem no_exceptions : M.expanding.exceptions = ∅ :=
  M.expanding.exceptions_empty (fun i => (cubic i).ge)
    ((Types.odd_iff M.expanding).mp triangle)

theorem old_mode : M.types.meanOperator oldValue = (-1:ℝ) • oldValue := by
  rw [M.types.degree_operator,M.real_degree,Matrix.toLin'_apply]
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,oldValue,M] <;>
    simp +decide <;> norm_num

theorem old_spectrum : (-1:ℝ) ∈ spectrum ℝ (M.d.map (Nat.cast : ℕ → ℝ)) := by
  apply (M.old_spectrum _).mp
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := oldValue)
    ⟨Module.End.mem_eigenspace_iff.mpr old_mode,
      fun e => by have := congrFun e 0; norm_num [oldValue] at this⟩

theorem mass_eq : mass M.types oldValue = 3 := by
  norm_num [mass,Fin.sum_univ_succ,oldValue,DegreeMatrix.types,M]

variable {V : Type} (D : TypedTree M.types V)
theorem regular : D.IsRegular (-1) := (D.cubic_regular cubic).mpr (by norm_num)

theorem obstruction (P : M.types.Parts) :
    ∃ ψ : P.Site → ℝ, length₂ ψ = 1 ∧ ¬ P.NewVector ψ ∧
      (∀ x, (P.amplify ψ x)^2 = if x.1 = 0 then 3 else 1/3) ∧
      ∀ g : Shuffle P.color, P.matrix (P.draw g) *ᵥ ψ = (-1:ℝ) • ψ ∧
        ∀ k, 1/24 ≤ Xi D M.expanding k (-1) (P.empirical D M.expanding g (P.amplify ψ)) := by
  have p : 0 < mass M.types oldValue := by rw [mass_eq]; norm_num
  let f := fun x : P.Site => oldValue x.1
  refine ⟨unitDir f,unit_length ?_,not_new P (i := 0) (v := oldValue) (by norm_num [oldValue]),
    ?_,fun g => ⟨?_,?_⟩⟩
  · unfold f
    rw [old_energy]
    exact mul_pos (Nat.cast_pos.mpr P.size) p
  · intro x
    unfold f
    rw [amplified_old P oldValue p,mass_eq,div_pow,Real.sq_sqrt (by norm_num)]
    unfold oldValue
    split <;> norm_num
  · unfold f
    rw [unitDir,mulVec_smul,action_old,old_mode,smul_comm]
    rfl
  intro k
  unfold f
  rw [amplified_old P oldValue p,mass_eq]
  refine le_trans ?_ (probe_gap D M.expanding P (regular D) g
    (fun i => oldValue i / Real.sqrt 3) k 0)
  change 1/24 ≤ |(1/4:ℝ) * (cut (3 / Real.sqrt 3) - 1/2)| / 3
  rw [probes.1]
  norm_num

end FourTypes
end GaussianWave

end
