import GaussianWave.ExceptionalEnergies
import Mathlib.Probability.Independence.Conditional

/-! Connecting the nonnegative test criterion with the kernel
factorization in mathlib's conditional independence API. -/
noncomputable section
namespace GaussianWave.Split
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical MeasureTheory.Measure
variable {Ω α β ι : Type} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → α} {B : Ω → β} {W : Ω → ι}

theorem map_read_iff (a : Measurable A) (b : Measurable B)
    (κ : Kernel α β) [IsMarkovKernel κ] :
    μ.map (fun x => (A x,B x)) = μ.map A ⊗ₘ κ ↔
      ∀ f : β → ℝ≥0∞, Measurable f →
        Read μ A A (f ∘ B) (fun z => ∫⁻ y, f y ∂κ z) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) a.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (a.prodMk b).aemeasurable
  have t (f : β → ℝ≥0∞) (n : Measurable f) (g : α → ℝ≥0∞) (p : Measurable g) :
      (∫⁻ z, g z.1 * f z.2 ∂μ.map (fun x => (A x,B x))) =
        ∫⁻ x, g (A x) * f (B x) ∂μ :=
    lintegral_map (f := fun z => g z.1 * f z.2)
      ((p.comp measurable_fst).mul (n.comp measurable_snd)) (a.prodMk b)
  have d (f : β → ℝ≥0∞) (n : Measurable f) (g : α → ℝ≥0∞) (p : Measurable g) :
      (∫⁻ z, g z.1 * f z.2 ∂(μ.map A ⊗ₘ κ)) =
        ∫⁻ x, g (A x) * (∫⁻ y, f y ∂κ (A x)) ∂μ := by
    rw [Measure.lintegral_compProd (f := fun z : α × β => g z.1 * f z.2)
      ((p.comp measurable_fst).mul (n.comp measurable_snd))]
    simp_rw [fun x => lintegral_const_mul (μ := κ x) (g x) n]
    exact lintegral_map (f := fun x => g x * ∫⁻ y, f y ∂κ x) (p.mul n.lintegral_kernel) a
  constructor
  · intro h f n g p
    exact (t f n g p).symm.trans ((congrArg
      (fun ρ : Measure (α × β) => ∫⁻ z, g z.1 * f z.2 ∂ρ) h).trans (d f n g p))
  intro h
  have r := tests_ext (μ := μ.map (fun x => (A x,B x))) (ν := μ.map A ⊗ₘ κ)
    measurable_fst measurable_snd fun f n g p => (t f n g p).trans ((h f n g p).trans (d f n g p).symm)
  exact Measure.map_id.symm.trans (r.trans Measure.map_id)

variable [StandardBorelSpace Ω] [StandardBorelSpace α] [Nonempty α]
  [StandardBorelSpace β] [Nonempty β]

theorem separate_iff_condIndepFun (a : Measurable A) (b : Measurable B) (w : Measurable W)
    {u : α → ι} (m : Measurable u) (e : u ∘ A = W) :
    Separate μ A B W ↔ CondIndepFun _ w.comap_le A B μ := by
  rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkLeft b a w,
    condDistrib_ae_eq_iff_measure_eq_compProd _ b.aemeasurable,
    map_read_iff (w.prodMk a) b]
  constructor
  · intro h f n
    have v := (map_read_iff (μ := μ) w b (condDistrib B W μ)).mp
      (compProd_map_condDistrib b.aemeasurable).symm f n
    have q := h.test w m e n n.lintegral_kernel v
    intro g p
    have t := q (fun x => g (u x,x)) (p.comp (m.prodMk measurable_id))
    have r (x) : u (A x) = W x := congrFun e x
    simp only [r] at t
    exact t
  intro h f n
  refine ⟨fun z => ∫⁻ y, f y ∂condDistrib B W μ z,n.lintegral_kernel,?_⟩
  intro g p
  exact h f n (fun x => g x.2) (p.comp measurable_snd)

end GaussianWave.Split

end

/-! The conditioning variable is the ordered pair of the endpoint
labels. The two observations are the entire infinite sides. -/
noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Region Set Split
open scoped Classical ENNReal

theorem Split.Separate.factor {Ω α β ι κ : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace ι] [MeasurableSpace κ]
    {μ : Measure Ω} {A : Ω → α} {B : Ω → β} {W : Ω → ι} {Z : Ω → κ}
    (h : Separate μ A B W) {v : κ → ι} (d : Measurable v) (e : v ∘ Z = W) :
    Separate μ A B Z := by
  subst W
  intro f m
  obtain ⟨p,r,t⟩ := h f m
  exact ⟨p ∘ v,r.comp d,t⟩

namespace TypedTree
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y : V} {μ : Measure (V → ℝ)}

theorem pair_measurable (x y : V) : Measurable (fun z : V → ℝ => (z x,z y)) :=
  (measurable_pi_apply x).prodMk (measurable_pi_apply y)

theorem pair_separation (x y : V) {A T : Set V} :
    Separated μ A T (D.lens x y 0) ↔
      Separate μ (takeOn A) (takeOn T) (fun z => (z x,z y)) := by
  constructor
  · intro h
    let v (z : ℝ × ℝ) (i : D.lens x y 0) := if i.val = x then z.1 else z.2
    apply Split.Separate.factor h (v := v)
    · apply measurable_pi_lambda
      intro i
      unfold v
      split
      · exact measurable_fst
      exact measurable_snd
    funext f i
    change (if i.val = x then f x else f y) = f i.val
    have t := i.property
    simp only [lens,ball_zero,mem_union,mem_singleton_iff] at t
    rcases t with e | e
    · simp [e]
    · simp [e,eq_comm]
      exact congrArg f
  intro h
  let a : D.lens x y 0 := ⟨x,by simp [lens]⟩
  let b : D.lens x y 0 := ⟨y,by simp [lens]⟩
  exact h.factor (pair_measurable a b) rfl

theorem edge_conditional_iff [Countable V] [IsProbabilityMeasure μ] (a : D.graph.Adj x y) :
    Separated μ (D.flank x y) (D.flank y x) (D.lens x y 0) ↔
      CondIndepFun _ (pair_measurable x y).comap_le (takeOn (D.flank x y))
        (takeOn (D.flank y x)) μ := by
  let i : D.flank x y := ⟨x,Or.inr (by rw [D.depth_self,D.depth_adj a.symm]; decide)⟩
  let j : D.flank x y := ⟨y,Or.inl rfl⟩
  rw [D.pair_separation]
  exact separate_iff_condIndepFun (take_meas _) (take_meas _) (pair_measurable x y)
    (pair_measurable i j) rfl

theorem twoMarkov_iff [Countable V] [IsProbabilityMeasure μ] :
    D.TwoMarkov μ ↔ ∀ x y, D.graph.Adj x y →
      CondIndepFun _ (pair_measurable x y).comap_le (takeOn (D.flank x y))
        (takeOn (D.flank y x)) μ :=
  ⟨fun h _ _ a => (D.edge_conditional_iff a).mp (h a),
    fun h _ _ a => (D.edge_conditional_iff a).mpr (h _ _ a)⟩

end TypedTree
end GaussianWave

end

/-! Comparison at every radius and full-tree conditional independence
in mathlib terminology. Countability follows from the tree hypotheses. -/
noncomputable section
namespace GaussianWave.Process
open Matrix MeasureTheory ProbabilityTheory Region Filter Topology TypedTree
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ}
variable (X : Process D) (E : Expanding B) (h : D.IsRegular l)
  (Y : Process D) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)

include N G in
theorem equality_iff_conditional (M : X.SolutionL2 l)
    (f : ∀ k, X.IntrinsicFinite E h k) :
    letI : Countable V := D.countable
    (∀ k, X.difference E h Y (k+1) = X.difference E h Y k) ↔
    ∀ x y, D.graph.Adj x y →
      CondIndepFun _ (pair_measurable x y).comap_le
        (takeOn (D.flank x y)) (takeOn (D.flank y x)) X.μ := by
  letI := D.countable
  exact (X.level_comparison E h Y N G M f).2.1.trans D.twoMarkov_iff

include N G in
theorem conditional_at_every_time (p : X.IndependentTypical E) (M : X.SolutionL2 l)
    {t : ℝ} (a : 0 < t) :
    letI : Countable V := D.countable
    (X.warm Y t).IndependentTypical E ∧
    (∀ k, (X.warm Y t).difference E h Y k = 0) ∧
    ∀ x y, D.graph.Adj x y →
      CondIndepFun _ (pair_measurable x y).comap_le
        (takeOn (D.flank x y)) (takeOn (D.flank y x)) (X.warm Y t).μ := by
  letI := D.countable
  obtain ⟨v,z,m,_⟩ := X.typical_markov E h Y N G M ((X.independent_iff_fresh E).mp p) a
  exact ⟨((X.warm Y t).independent_iff_fresh E).mpr v,z,D.twoMarkov_iff.mp m⟩

theorem conditional_unique (Z : Process D)
    (p : letI : Countable V := D.countable
         ∀ x y, D.graph.Adj x y →
           CondIndepFun _ (pair_measurable x y).comap_le
             (takeOn (D.flank x y)) (takeOn (D.flank y x)) X.μ)
    (q : letI : Countable V := D.countable
         ∀ x y, D.graph.Adj x y →
           CondIndepFun _ (pair_measurable x y).comap_le
             (takeOn (D.flank x y)) (takeOn (D.flank y x)) Z.μ)
    (s : X.SameStars Z) : X.μ = Z.μ := by
  letI := D.countable
  exact X.markov_unique Z (D.twoMarkov_iff.mpr p) (D.twoMarkov_iff.mpr q) s

end GaussianWave.Process

end

/-! The covariance theorem, and independent smoothing on the original
increasing sizes with the canonical product law of graph draws. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

open Config.Numbering Sampling Types.Parts
variable (D : TypedTree B V) (E : Expanding B) {l : ℝ}

theorem theorem_1_15 (h : D.IsRegular l) :
    ∃! Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧
      ∀ X : Process D, X.IndependentTypical E →
        (∀ x, (∫ z, z x ∂X.μ) = 0) →
        (∀ x y, (∫ z, z x * z y ∂X.μ) = D.covariance l x y) →
        X.μ = Y.μ := by
  obtain ⟨Y,⟨g,m⟩,u⟩ := h.unique_wave E
  exact ⟨Y,⟨g,m,fun X p a b =>
    X.typical_wave E h Y m g ((X.independent_iff_fresh E).mp p) ⟨a,b⟩⟩,
    fun Z t => u Z ⟨t.1,t.2.1⟩⟩

namespace Types.Parts
attribute [local instance] Process.discrete Process.discrete_single
variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [Nonempty Y]
  (X : Marginals D E Y) (Z : ℕ → B.Parts)

def AlongIndependent :=
  ∀ᵐ ω ∂productLaw (fun n => draws (Z n).color), ∃ f : ∀ n, (Z n).Site → Y,
    Tendsto (fun n => (Z n).readAll D E (ω n) (f n)) atTop (𝓝 X)

theorem ordinary_iff_independent (g : StrictMono fun n => (Z n).N) :
    Ordinary D E X Z ↔ AlongIndependent D E X Z :=
  independent_typical D E X Z g (unconditioned Z)

theorem independent_smoothing (g : StrictMono fun n => (Z n).N) (p : AlongIndependent D E X Z) :
    (∀ l η : ℝ, 0 < η → ∀ W : Process D, W.Gaussian → W.Eigen (D.imEntry l η) →
       AlongIndependent D E (appendLaw D E X (profile D E W)) Z) ∧
    (∀ l : ℝ, D.IsRegular l → ∀ W : Process D, W.Gaussian → W.Eigen (D.covariance l) →
       AlongIndependent D E (appendLaw D E X (profile D E W)) Z) := by
  have v := (ordinary_iff_independent D E X Z g).mpr p
  exact ⟨fun _ _ h W w m => (ordinary_iff_independent D E _ Z g).mp
      (smoothing_fixed D E X Z g h W w m v),
    fun _ r W w m => (ordinary_iff_independent D E _ Z g).mp
      (smoothing_wave D E r X Z g W w m v)⟩

end Types.Parts
end GaussianWave

end
