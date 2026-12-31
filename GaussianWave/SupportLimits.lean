import GaussianWave.NewEigenvectors
import Mathlib.Probability.ConditionalProbability

/-! Conditioning on the full experiment, including auxiliary randomness.
The finite graph marginal is dominated by its original law divided by
the event probability. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Quant

attribute [local instance 2500] profileSpace
attribute [local instance] profileBorel

section
variable {Ω F : Type} [MeasurableSpace Ω] [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F] (μ : Measure Ω)
  [IsProbabilityMeasure μ] {G : Ω → F}

theorem finite_marginal (m : Measurable G) (A : F → Prop) :
    μ.real {ω | A (G ω)} = (distribution μ m).prob A := by
  have a : MeasurableSet {ω | A (G ω)} := m (show MeasurableSet {i | A i} from
    (Set.toFinite _).measurableSet)
  rw [← integral_indicator_one a]
  exact (by_cells m (fun i => if A i then 1 else 0)).2

theorem condition_domination {S : Set Ω} (m : MeasurableSet S)
    {c : ℝ} (h : 0 < c) (u : c ≤ μ.real S) (W : Set Ω) :
    (cond μ S).real W ≤ c⁻¹ * μ.real W := by
  rw [Measure.real,cond_apply m,ENNReal.toReal_mul,ENNReal.toReal_inv]
  exact mul_le_mul (inv_anti₀ h u) (measureReal_mono inter_subset_right)
    measureReal_nonneg (by positivity)
end

theorem bounded_change_allowed (Z : ℕ → B.Parts) (g : StrictMono fun n => (Z n).N)
    {T U : Experiment Z} (t : Subexponential Z T) (C : ℝ)
    (d : ∀ᶠ n in atTop, ∀ A, (U n).prob A ≤ C * (T n).prob A) :
    Subexponential Z U := by
  intro r p
  have v := half_pos p
  have w := Real.tendsto_exp_atTop.comp ((growing Z g).const_mul_atTop v)
  filter_upwards [d,t _ v,w.eventually (eventually_ge_atTop (C^2))] with n a y j A
  apply (pow_le_pow_left₀ ((U n).prob_nonneg _) (a A) 2).trans
  rw [mul_pow]
  refine (mul_le_mul j (y A) (sq_nonneg _) (Real.exp_pos _).le).trans ?_
  change Real.exp (r/2 * (Z n).N) * (_ * _) ≤ _
  rw [← mul_assoc,← Real.exp_add,← add_mul,add_halves]

end Types.Parts
end GaussianWave

end

/-! The selection event may depend on the graph, the labeling and other
random variables on the joint probability space. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Quant
attribute [local instance 2500] profileSpace
attribute [local instance] profileBorel
local instance discrete (P : B.Parts) : MeasurableSpace (Shuffle P.color) := ⊤
local instance discrete_single (P : B.Parts) : MeasurableSingletonClass (Shuffle P.color) :=
  ⟨fun _ => trivial⟩

variable (Z : ℕ → B.Parts) (T : Experiment Z)

def JointCondition (c : ℝ) (ν : ℕ → LawOfLaws D E) : Prop :=
  ∀ n, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (G : Ω → Shuffle (Z n).color) (L : Ω → Profiles D E) (S : Set Ω),
    Measurable G ∧ (∀ A : Shuffle (Z n).color → Prop, μ.real {ω | A (G ω)} = (T n).prob A) ∧
    AEMeasurable L μ ∧ (∀ᵐ ω ∂μ, (Z n).labels D E (G ω) (L ω)) ∧
    MeasurableSet S ∧ c ≤ μ.real S ∧ (cond μ S).map L = (ν n : Measure _)

variable {c : ℝ} {ν : ℕ → LawOfLaws D E} (h : 0 < c) (m : JointCondition D E Z T c ν)
include h m

theorem conditional_marginals :
    ∃ U : Experiment Z, Recorded D E Z U ν ∧
      ∀ n A, (U n).prob A ≤ c⁻¹ * (T n).prob A := by
  have v (n : ℕ) : ∃ U : Law (Shuffle (Z n).color),
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (G : Ω → Shuffle (Z n).color) (L : Ω → Profiles D E),
        (∀ A : Shuffle (Z n).color → Prop, μ.real {ω | A (G ω)} = U.prob A) ∧
        AEMeasurable L μ ∧ μ.map L = (ν n : Measure _) ∧
        ∀ᵐ ω ∂μ, (Z n).labels D E (G ω) (L ω)) ∧
      ∀ A, U.prob A ≤ c⁻¹ * (T n).prob A := by
    obtain ⟨Ω,σ,μ,p,G,L,S,d,r,a,b,o,l,t⟩ := m n
    have ne : μ S ≠ 0 := fun e => (h.trans_le l).ne' (by simp [Measure.real,e])
    haveI := cond_isProbabilityMeasure ne
    refine ⟨distribution (cond μ S) d,⟨Ω,σ,cond μ S,inferInstance,G,L,
      finite_marginal _ d,a.mono_ac cond_absolutelyContinuous,t,
      cond_absolutelyContinuous.ae_le b⟩,?_⟩
    intro A
    rw [← finite_marginal,← r]
    exact condition_domination μ o h l _
  choose U a b using v
  exact ⟨U,a,b⟩

theorem conditional_record (g : StrictMono fun n => (Z n).N) (u : Subexponential Z T) :
    ∃ U : Experiment Z, Recorded D E Z U ν ∧ Subexponential Z U := by
  obtain ⟨U,a,b⟩ := conditional_marginals D E Z T h m
  exact ⟨U,a,bounded_change_allowed Z g u c⁻¹ (Eventually.of_forall b)⟩

theorem conditional_tight :
    IsTightMeasureSet (Set.range (fun n => (ν n : Measure (Profiles D E)))) := by
  obtain ⟨U,a,_⟩ := conditional_marginals D E Z T h m
  exact recorded_tight D E Z U a

theorem joint_single_typical (g : StrictMono fun n => (Z n).N) (u : Subexponential Z T)
    {π : LawOfLaws D E} (w : Tendsto ν atTop (𝓝 π)) :
    IsTightMeasureSet (Set.range (fun n => (ν n : Measure (Profiles D E)))) ∧
    ∀ X, Supported D E π X →
      (∀ᵐ ω ∂productLaw (fun n => draws (Z n).color), ∃ f : ∀ n, (Z n).Site → ℝ,
        Tendsto (fun n => (Z n).readAll D E (ω n) (f n)) atTop (𝓝 X)) ∧
      ∃ W : Process D, profile D E W = X ∧ W.FreshTypical E ∧
        (∀ x, MemLp (fun z => z x) 2 W.μ) ∧ W.rootSecond E ≤ 1 := by
  obtain ⟨U,a,b⟩ := conditional_record D E Z T h m g u
  refine ⟨recorded_tight D E Z U a,?_⟩
  intro X s
  obtain ⟨e,r⟩ := support_typical D E Z U a w s g b
  exact ⟨(independent_typical D E X Z g (unconditioned Z)).mp e,r⟩

end Types.Parts
end GaussianWave

end

/-! Lower bound for the bounded-Lipschitz distance by the square
of the Lévy–Prokhorov distance. -/
noncomputable section
namespace GaussianWave.BoundedTests
open MeasureTheory Filter Topology Set Metric
open scoped BoundedContinuousFunction Classical
variable {X : Type} [MetricSpace X]

section
variable {t : ℝ} (p : 0 < t) (u : t ≤ 1) (S : Set X)

def ramp (t : ℝ) (S : Set X) (x : X) := max (t - infDist x S) 0

theorem ramp_lipschitz (t : ℝ) (S : Set X) : LipschitzWith 1 (ramp t S) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (lipschitz_infDist_pt S).dist_le_mul x y
  simp only [Real.dist_eq,abs_le,NNReal.coe_one,one_mul,ramp] at h ⊢
  have e := dist_nonneg (x := x) (y := y)
  grind

include p in
theorem ramp_bounds (x : X) : 0 ≤ ramp t S x ∧ ramp t S x ≤ t :=
  ⟨le_max_right _ _,max_le (sub_le_self _ infDist_nonneg) p.le⟩

include p u in
def rampTest : Test X := by
  have b (x : X) : |ramp t S x| ≤ 1 :=
    (abs_of_nonneg (ramp_bounds p S x).1).trans_le ((ramp_bounds p S x).2.trans u)
  exact ⟨BoundedContinuousFunction.mkOfBound ⟨_,(ramp_lipschitz t S).continuous⟩ 2
    (fun x y => by rw [Real.dist_eq]; change |ramp t S x - ramp t S y| ≤ 2; linarith [abs_sub (ramp t S x) (ramp t S y),b x,b y]),
    b,ramp_lipschitz t S⟩

variable [MeasurableSpace X] [BorelSpace X] (μ : LP X)
include p u in
theorem ramp_sandwich (m : MeasurableSet S) (n : S.Nonempty) :
    (LevyProkhorov.equiv _ μ).toMeasure.real S * t ≤ value μ (rampTest p u S) ∧
    value μ (rampTest p u S) ≤
      (LevyProkhorov.equiv _ μ).toMeasure.real (thickening t S) * t := by
  let P := (LevyProkhorov.equiv _ μ).toMeasure
  have b : Integrable (ramp t S) P := (rampTest p u S).val.integrable _
  change P.real S * t ≤ (∫ x, ramp t S x ∂P) ∧ _ ≤ P.real (thickening t S) * t
  have a := isOpen_thickening (E := S) (δ := t) |>.measurableSet
  rw [← smul_eq_mul,← smul_eq_mul,← integral_indicator_const t m,← integral_indicator_const t a]
  constructor
  · refine integral_mono ((integrable_const _).indicator m) b ?_
    intro x
    by_cases h : x ∈ S
    · rw [indicator_of_mem h,ramp,infDist_zero_of_mem h,sub_zero]
      exact le_max_left _ _
    rw [indicator_of_notMem h]
    exact (ramp_bounds p S x).1
  refine integral_mono b ((integrable_const _).indicator a) ?_
  intro x
  by_cases h : x ∈ thickening t S
  · rw [indicator_of_mem h]
    exact (ramp_bounds p S x).2
  rw [indicator_of_notMem h]
  exact max_le (sub_nonpos.mpr (not_lt.mp (mt (mem_thickening_iff_infDist_lt n).mpr h))) le_rfl
end

variable [MeasurableSpace X] [BorelSpace X] (μ ν : LP X)

theorem dist_le_sqrt_bl : dist μ ν ≤ Real.sqrt (bl μ ν) := by
  let P := (LevyProkhorov.equiv _ μ).toMeasure
  let Q := (LevyProkhorov.equiv _ ν).toMeasure
  change levyProkhorovDist P Q ≤ _
  apply levyProkhorovDist_le_of_forall_le _ _ (Real.sqrt_nonneg _)
  intro t S j m
  have p := (Real.sqrt_nonneg _).trans_lt j
  rcases S.eq_empty_or_nonempty with h|n
  · simp [h]
  by_cases u : t ≤ 1
  · have d := (le_abs_self _).trans (test_le μ ν (rampTest p u S))
    have a := (ramp_sandwich p u S μ m n).1
    have b := (ramp_sandwich p u S ν m n).2
    have e : bl μ ν < t ^ 2 := (Real.sqrt_lt (nonneg μ ν) p.le).mp j
    have f : P.real S ≤ Q.real (thickening t S) + t := by
      apply le_of_mul_le_mul_right _ p
      unfold P Q
      linarith
    have q := ENNReal.ofReal_le_ofReal f
    rw [ENNReal.ofReal_add measureReal_nonneg p.le,Measure.real,Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at q
    exact q
  apply prob_le_one.trans
  exact le_add_left ((ENNReal.ofReal_one).symm.trans_le (ENNReal.ofReal_le_ofReal (le_of_not_ge u)))

theorem dist_square_le : (dist μ ν)^2 ≤ bl μ ν :=
  (pow_le_pow_left₀ dist_nonneg (dist_le_sqrt_bl μ ν) 2).trans_eq (Real.sq_sqrt (nonneg μ ν))

end GaussianWave.BoundedTests

end

/-! Recovering every conditional type law from the mixture on a marked ball. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open BoundedTests
open scoped BoundedContinuousFunction
attribute [local instance] markedMetric markedBorel
attribute [local instance 2000] markedSpace

variable (k : ℕ) (i : I)

theorem extend_test (f : Vec (card (region D E k i)) →ᵇ ℝ) :
    ∃ F : MarkedBall D E k →ᵇ ℝ, ∀ L : Obs D E k,
      (∫ z, F z ∂(mixTypes D E k L : Measure _)) =
      B.w i * (∫ z, f z ∂(L i : Measure _)) := by
  let G (z : MarkedBall D E k) :=
    if h : z.1 = i then f (h ▸ z.2.ofLp) else 0
  have c : Continuous G := by
    apply continuous_sigma_iff.mpr
    intro j
    by_cases h : j = i
    · subst j
      simpa [G] using f.continuous.comp (PiLp.continuous_ofLp 2
        (fun _ : Fin (card (region D E k i)) => ℝ))
    simp [G,h,continuous_const]
  have b (z : MarkedBall D E k) : ‖G z‖ ≤ ‖f‖ := by
    unfold G
    split
    · exact f.norm_coe_le_norm _
    simp
  let F := BoundedContinuousFunction.mkOfBound ⟨G,c⟩ (‖f‖+‖f‖) (fun x y => by
    change dist (G x) (G y) ≤ _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (b x) (b y)))
  refine ⟨F,fun L => ?_⟩
  rw [mixed_integral,Finset.sum_eq_single i]
  · change B.w i * (∫ z, G (tag D E k i z) ∂(L i : Measure _)) = _
    simp [G,tag]
  · intro j _ h
    change B.w j * (∫ z, G (tag D E k j z) ∂(L j : Measure _)) = _
    simp [G,tag,h]
  simp

theorem conditional_tendsto {α : Type*} {l : Filter α} {L : α → Obs D E k} {M : Obs D E k}
    (h : Tendsto (fun n => mixTypes D E k (L n)) l (𝓝 (mixTypes D E k M))) :
    Tendsto (fun n => L n i) l (𝓝 (M i)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  obtain ⟨F,v⟩ := extend_test D E k i f
  have t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h F
  simp_rw [v] at t
  simpa only [mul_div_cancel_left₀ _ (B.positive i).ne'] using t.div_const (B.w i)

end Types.Parts
end GaussianWave

end

/-! The manuscript's bounded-Lipschitz series induces the product
of the individual weak topologies on every radius and every type. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open BoundedTests
open scoped BoundedContinuousFunction
attribute [local instance] markedMetric markedBorel
attribute [local instance 2000] markedSpace

variable (L M : Profiles D E)

theorem local_symmetric : localDistance D E L M = localDistance D E M L := by
  apply tsum_congr
  intro j
  rw [testTerm,testTerm,BoundedTests.reverse]

theorem ball_square_bound (j : ℕ) :
    (1/2:ℝ)^(j+1) * ballDist D E j L M ^ 2 ≤ localDistance D E L M := by
  refine le_trans (b := testTerm D E L M j) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (dist_square_le _ _) (by positivity)
  exact (test_summable D E L M).le_tsum _ fun _ _ =>
    mul_nonneg (by positivity) (BoundedTests.nonneg _ _)

theorem ball_bound (j : ℕ) :
    ballDist D E j L M ≤ Real.sqrt ((2:ℝ)^(j+1) * localDistance D E L M) := by
  apply Real.le_sqrt_of_sq_le
  have h := ball_square_bound D E L M j
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at h
  exact h

theorem tendsto_local_iff {α : Type*} {l : Filter α} {U : α → Profiles D E} :
    Tendsto (fun n => localDistance D E (U n) L) l (𝓝 0) ↔ Tendsto U l (𝓝 L) := by
  constructor
  · intro t
    apply tendsto_pi_nhds.mpr
    intro k
    have a : Tendsto (fun n => ballLP D E k (U n)) l (𝓝 (ballLP D E k L)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have b := (t.const_mul ((2:ℝ)^(k+1))).sqrt
      rw [mul_zero,Real.sqrt_zero] at b
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
        (fun _ => dist_nonneg) fun _ => ball_bound D E _ _ k
    have q : Tendsto (fun n => mixTypes D E k (U n k)) l (𝓝 (mixTypes D E k (L k))) :=
      homeomorph_probabilityMeasure_levyProkhorov.isInducing.tendsto_nhds_iff.mpr a
    exact tendsto_pi_nhds.mpr fun i => conditional_tendsto D E k i q
  intro t
  have h := ((test_continuous D E).tendsto _).comp (t.prodMk_nhds (tendsto_const_nhds (x := L)))
  change Tendsto _ _ (𝓝 (localDistance D E L L)) at h
  rw [show localDistance D E L L = 0 from (allBalls D E).self L] at h
  exact h

theorem local_zero_iff : localDistance D E L M = 0 ↔ L = M := by
  constructor
  · intro h
    have t := (tendsto_local_iff D E M (l := atTop) (U := fun _ : ℕ => L)).mp
      (by simp only [h]; exact tendsto_const_nhds)
    exact tendsto_nhds_unique tendsto_const_nhds t
  rintro rfl
  exact (allBalls D E).self _

def localMetric : MetricSpace (Profiles D E) := by
  refine MetricSpace.ofDistTopology (localDistance D E)
    ((allBalls D E).self) (local_symmetric D E) ((allBalls D E).triangle) ?_
    (fun x y => (local_zero_iff D E x y).mp)
  intro S
  constructor
  · intro h x u
    by_contra! e
    choose f a b using fun n => e ((1/2:ℝ)^n) (by positivity)
    have t : Tendsto f atTop (𝓝 x) := by
      apply (tendsto_local_iff D E x).mp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
        (fun _ => local_nonneg _ _ _ _) (fun n => by rw [local_symmetric]; exact (a n).le)
    obtain ⟨n,d⟩ := (t.eventually (h.mem_nhds u)).exists
    exact b n d
  intro h
  apply isOpen_iff_mem_nhds.mpr
  intro x u
  obtain ⟨ε,p,a⟩ := h x u
  have t := (tendsto_local_iff D E x (U := id)).mpr tendsto_id
  filter_upwards [t.eventually (gt_mem_nhds p)] with y b
  exact a y (by rw [local_symmetric]; exact b)

end Types.Parts
end GaussianWave

end

/-! The full local distance, its attained infimum, and the exceptional
count with an arbitrary real orthonormal eigenbasis on each graph. -/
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
variable {Λ : Set ℝ} {ε δ p l : ℝ}

def closest (l : ℝ) (L : Profiles D E) :=
  ⨅ s : Set.Icc (0:ℝ) 1, localDistance D E L (waveProfile D E l s)

theorem closest_eq (l : ℝ) (L : Profiles D E) :
    closest D E l L = localDistance D E L (waveProfile D E l (optimalScale D E l L)) := by
  haveI : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩⟩
  apply le_antisymm
  · exact ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩; exact local_nonneg _ _ _ _⟩
      (⟨_,optimal_range D E l L⟩ : Set.Icc (0:ℝ) 1)
  exact le_ciInf (fun i => (best_scale D E l L).choose_spec.2 i.1 i.2)

theorem exception_count (Z : ℕ → B.Parts) (U : Experiment Z) (T : Model Z U)
    (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l) (a : 0 < ε) (p : 0 < δ) :
    Tendsto (fun n => (U n).prob (fun g => ∃ b : (Z n).Modes g,
      δ < ((Finset.univ.filter (fun i => b.energy i ∈ Λ ∧
        ε < closest D E (b.energy i) ((Z n).modeLaw D E g b i))).card : ℝ) / (Z n).N))
      atTop (𝓝 0) := by
  simp_rw [closest_eq]
  exact Model.density_one D E Z U T Λ k r a p

def WholeComparison (ε l : ℝ) (L : Profiles D E) : Prop :=
    ∃ s ∈ Set.Icc (0:ℝ) 1,
      closest D E l L = localDistance D E L (waveProfile D E l s) ∧
      localDistance D E L (waveProfile D E l s) ≤ ε ∧
      ∀ j, ballDist D E j L (waveProfile D E l s) ≤ Real.sqrt (2^(j+1) * ε)

theorem whole_iff (l : ℝ) (L : Profiles D E) :
    WholeComparison D E ε l L ↔ closest D E l L ≤ ε := by
  constructor
  · rintro ⟨s,_,e,h,_⟩
    exact e.trans_le h
  rw [closest_eq]
  intro h
  refine ⟨_,optimal_range D E l L,closest_eq D E l L,h,fun j => ?_⟩
  exact (ball_bound D E _ _ j).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by positivity)))

theorem accepts_whole (r : ∀ l ∈ Λ, D.IsRegular l) (a : 0 < ε) :
    Accepts D E Λ (WholeComparison D E ε) := by
  have v := accepts_cost D E (allBalls D E) Λ r a
  rw [compared] at v
  intro x hx s hs
  filter_upwards [v x hx s hs] with z b u
  rw [whole_iff,closest_eq]
  exact b u

theorem full_process (F : Ensemble B) (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (o : ∀ l ∈ Λ, l ∉ E.exceptions) (a : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, ∀ y : F.allowed Q, N₀ ≤ Q.N →
      1 - p ≤ (F.law Q y).prob (fun g => ∀ l ∈ Λ, ∀ ψ : Q.Site → ℝ,
        ((∀ i, (∑ v, ψ ⟨i,v⟩) = 0) ∨ (∀ t ∈ Λ, ¬ B.meanOperator.HasEigenvalue t)) →
        length₂ ψ = 1 → length₂ (Q.matrix (Q.draw g) *ᵥ ψ - l • ψ) ≤ δ →
        WholeComparison D E ε l (Q.empirical D E g (Real.sqrt Q.N • ψ))) :=
  Ensemble.new_threshold D E F k r o (accepts_whole D E r a) pp

end Types.Parts
end GaussianWave

end

/-! Nonzero regular energies in the two-type setting, including
the two internal path resonances for the (d,2) tree. -/
noncomputable section
namespace GaussianWave.Biregular.Data
open TypedTree MeasureTheory Polynomial Types.Parts
open Counting Config Config.Numbering Superposition Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
variable {V : Type} {B : Types Bool} {D : TypedTree B V} (b : Data B) {l : ℝ}
include b

theorem surviving_regular (E : Expanding B) {Z : Process D} (m : Z.SolutionL2 l)
    (h : D.IsRegular l) (n : l ≠ 0) :
    Z.CenteredSolution l ∧ ∀ r x,
      Z.secondKernel r x = Z.rootSecond E * D.covariance l r x / normalizer D E l :=
  b.surviving_bulk E m (((b.alternating D).regular_iff n).mp h)

theorem full_almost (D : TypedTree B V) (F : Ensemble B) {Λ : Set ℝ} (k : IsCompact Λ)
    (r : ∀ l ∈ Λ, D.IsRegular l) (n : ∀ l ∈ Λ, l ≠ 0)
    {ε p : ℝ} (a : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, ∀ y : F.allowed Q, N₀ ≤ Q.N →
      1 - p ≤ (F.law Q y).prob (fun g => ∀ l ∈ Λ, ∀ ψ : Q.Site → ℝ,
        length₂ ψ = 1 → length₂ (Q.matrix (Q.draw g) *ᵥ ψ - l • ψ) ≤ δ →
        WholeComparison D b.expanding ε l (Q.empirical D b.expanding g (Real.sqrt Q.N • ψ))) :=
  Ensemble.approximate_threshold D b.expanding F k (fun l h =>
    identified_branch D b.expanding (r l h) b.branches (n l h)
      (b.no_mean (((b.alternating D).regular_iff (n l h)).mp (r l h))))
    (accepts_whole D b.expanding r a) pp

end GaussianWave.Biregular.Data

end
