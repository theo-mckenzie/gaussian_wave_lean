import GaussianWave.UniformApproximation

/-!
# The bounded-Lipschitz test error is at most three times Lévy–Prokhorov
-/

noncomputable section
namespace GaussianWave.BoundedTests
open MeasureTheory Filter Topology Set Metric
open scoped BoundedContinuousFunction Classical
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

abbrev Test (X : Type) [MetricSpace X] :=
  {f : X →ᵇ ℝ // (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f}

variable (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : Test X)

theorem shifted {δ : ℝ} (p : 0 < δ) (u : levyProkhorovEDist μ ν < ENNReal.ofReal δ) :
    (∫ x, f.val x ∂μ) ≤ (∫ x, f.val x ∂ν) + 3 * δ := by
  let g := f.val + BoundedContinuousFunction.const X 1
  have b (x : X) : 0 ≤ g x ∧ g x ≤ 2 := by
    change 0 ≤ f.val x + 1 ∧ f.val x + 1 ≤ 2
    constructor <;> linarith [abs_le.mp (f.property.1 x)]
  have n : ‖g‖ ≤ 2 := (BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ) ≤ 2)).mpr
    fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (b x).1]; exact (b x).2
  let k := fun x => g x + δ
  let R := fun t => ν.real {x | t ≤ k x}
  have j : IntegrableOn R (Ioc 0 (2+δ)) := by
    apply Measure.integrableOn_of_bounded (M := ν.real univ) measure_Ioc_lt_top.ne
    · apply (Measurable.ennreal_toReal (Antitone.measurable ?_)).aestronglyMeasurable
      exact fun _ _ h => measure_mono (fun _ r => h.trans r)
    · apply Eventually.of_forall
      intro t
      simp only [R,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
  have t := MeasureTheory.BoundedContinuousFunction.integral_le_of_levyProkhorovEDist_lt μ ν p u g
    (.of_forall fun x => (b x).1)
  have a : (∫ x, g x ∂μ) ≤ (∫ x, k x ∂ν) + δ*2 := by
    apply t.trans
    apply add_le_add _ (mul_le_mul_of_nonneg_left n p.le)
    rw [Integrable.integral_eq_integral_Ioc_meas_le (f := k) (M := 2+δ)
      ((g.integrable ν).add (integrable_const δ))
      (.of_forall fun x => add_nonneg (b x).1 p.le)
      (.of_forall fun x => add_le_add (b x).2 le_rfl)]
    have i : Ioc 0 ‖g‖ ⊆ Ioc 0 (2+δ) := Ioc_subset_Ioc_right (by linarith)
    apply le_trans _ (setIntegral_mono_set j (.of_forall fun _ => measureReal_nonneg)
      (.of_forall fun _ h => i h))
    apply integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg) (j.mono_set i)
    apply Eventually.of_forall
    intro s
    refine measureReal_mono ?_
    intro x hx
    obtain ⟨y,h,r⟩ := mem_thickening_iff.mp hx
    have d := f.property.2.dist_le_mul y x
    rw [Real.dist_eq,dist_comm y x] at d
    change s ≤ f.val y + 1 at h
    change s ≤ f.val x + 1 + δ
    norm_num at d
    linarith [le_abs_self (f.val y - f.val x)]
  change (∫ x, f.val x + 1 ∂μ) ≤ (∫ x, (f.val x + 1) + δ ∂ν) + δ * 2 at a
  rw [integral_add (f.val.integrable _) (integrable_const _),
    integral_add (f := fun x => f.val x + 1) ((f.val.integrable _).add (integrable_const _)) (integrable_const _),
    integral_add (f.val.integrable _) (integrable_const _)] at a
  simp [integral_const,measureReal_def] at a
  linarith

end GaussianWave.BoundedTests

end

/-!
# Bounded-Lipschitz distance on a single ball
-/

noncomputable section
namespace GaussianWave.BoundedTests
open MeasureTheory Filter Topology Set Metric
open scoped BoundedContinuousFunction Classical
variable {X : Type} [MetricSpace X] [MeasurableSpace X]

abbrev LP (X : Type) [MeasurableSpace X] := LevyProkhorov (ProbabilityMeasure X)

variable (μ ν ρ : LP X)

def value (f : Test X) := ∫ x, f.val x ∂((LevyProkhorov.equiv _ μ).toMeasure)

theorem value_le (f : Test X) : |value μ f| ≤ 1 := by
  have t := norm_integral_le_of_norm_le_const (μ := (LevyProkhorov.equiv _ μ).toMeasure)
    (f := f.val) (C := 1) (.of_forall fun x => by rw [Real.norm_eq_abs]; exact f.property.1 x)
  simpa [value,measureReal_def] using t

theorem value_diff [BorelSpace X] (f : Test X) : value μ f - value ν f ≤ 3 * dist μ ν := by
  apply le_of_forall_pos_le_add
  intro ε e
  let δ := dist μ ν + ε/3
  have h : dist μ ν < δ := lt_add_of_pos_right _ (by positivity)
  have b : 0 < δ := dist_nonneg.trans_lt h
  rw [LevyProkhorov.dist_def] at h
  have t : value μ f ≤ value ν f + 3*δ :=
    shifted _ _ f b ((ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)).mpr h)
  unfold δ at t
  linarith

instance : Nonempty (Test X) :=
  ⟨⟨0,by simp,by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_nonneg]⟩⟩

def bl := ⨆ f : Test X, |value μ f - value ν f|

theorem test_le (f : Test X) : |value μ f - value ν f| ≤ bl μ ν := by
  apply le_ciSup _ f
  refine ⟨2,?_⟩
  rintro _ ⟨g,rfl⟩
  change |value μ g - value ν g| ≤ 2
  linarith [abs_sub (value μ g) (value ν g),value_le μ g,value_le ν g]

theorem bounded : bl μ ν ≤ 2 := by
  apply ciSup_le
  intro f
  linarith [abs_sub (value μ f) (value ν f),value_le μ f,value_le ν f]

theorem nonneg : 0 ≤ bl μ ν := (abs_nonneg _).trans (test_le μ ν (Classical.arbitrary _))

theorem diagonal : bl μ μ = 0 := by simp [bl]

theorem reverse : bl μ ν = bl ν μ := by
  apply iSup_congr
  intro f
  exact abs_sub_comm _ _

theorem triangle : bl μ ρ ≤ bl μ ν + bl ν ρ := by
  apply ciSup_le
  intro f
  exact (abs_sub_le _ (value ν f) _).trans (add_le_add (test_le _ _ f) (test_le _ _ f))

theorem controlled [BorelSpace X] : bl μ ν ≤ 3 * dist μ ν := by
  apply ciSup_le
  intro f
  rw [abs_le]
  have t := value_diff ν μ f
  rw [dist_comm] at t
  exact ⟨by linarith,value_diff μ ν f⟩

theorem joint [BorelSpace X] : Continuous (fun p : LP X × LP X => bl p.1 p.2) := by
  apply LipschitzWith.continuous (K := 6)
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x,y⟩ ⟨z,w⟩
  simp only [Prod.dist_eq,Real.dist_eq,abs_le]
  norm_num
  have a := triangle x z y
  have b := triangle z w y
  have c := triangle z x w
  have d := triangle x y w
  rw [reverse w y] at b
  rw [reverse z x] at c
  constructor <;> linarith [controlled x z,controlled y w,
    le_max_left (dist x z) (dist y w),le_max_right (dist x z) (dist y w)]

end GaussianWave.BoundedTests

end

/-!
# The local weak comparison from the paper

Each summand takes the supremum of the absolute difference of integrals
over all 1-Lipschitz tests bounded by 1 on the typed ball. Distinct
root types have distance 1. Radii start at zero.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

open Config.Numbering
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

attribute [local instance] markedMetric markedBorel
attribute [local instance 2000] markedSpace
open BoundedTests

def testTerm (L M : Profiles D E) (n : ℕ) :=
  (1/2:ℝ)^(n+1) * bl (ballLP D E n L) (ballLP D E n M)

def localDistance (L M : Profiles D E) := ∑' n, testTerm D E L M n

theorem test_bound (L M : Profiles D E) (n : ℕ) : ‖testTerm D E L M n‖ ≤ (1/2:ℝ)^n := by
  rw [testTerm,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (nonneg _ _))]
  apply (mul_le_mul_of_nonneg_left (bounded _ _) (by positivity)).trans
  rw [pow_succ]
  linarith

theorem test_summable (L M : Profiles D E) : Summable (testTerm D E L M) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (test_bound D E L M)

theorem test_continuous : Continuous (fun p : Profiles D E × Profiles D E =>
    localDistance D E p.1 p.2) := by
  refine continuous_tsum (u := fun n => (1/2:ℝ)^n) (f := fun n (p : Profiles D E × Profiles D E) => testTerm D E p.1 p.2 n) ?_
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun n p => test_bound D E p.1 p.2 n)
  intro n
  exact continuous_const.mul ((joint (X := MarkedBall D E n)).comp (((ballLP_continuous D E n).comp continuous_fst).prodMk
    ((ballLP_continuous D E n).comp continuous_snd)))

def allBalls : Comparison D E where
  cost := localDistance D E
  continuous := test_continuous D E
  self := by intro L; simp [localDistance,testTerm,BoundedTests.diagonal]
  triangle := by
    intro L M N
    unfold localDistance
    rw [← (test_summable D E L M).tsum_add (test_summable D E M N)]
    apply (test_summable D E L N).tsum_le_tsum _ ((test_summable D E L M).add
      (test_summable D E M N))
    intro n
    change testTerm D E L N n ≤ testTerm D E L M n + testTerm D E M N n
    unfold testTerm
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (BoundedTests.triangle _ _ _) (by positivity)

end Types.Parts
end GaussianWave

end

/-!
# Density one with a single scale for the full local distance
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

open Config.Numbering
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

theorem best_scale (l : ℝ) (L : Profiles D E) :
    ∃ b ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ Set.Icc (0:ℝ) 1,
      localDistance D E L (waveProfile D E l b) ≤ localDistance D E L (waveProfile D E l s) := by
  have v : Continuous (fun s => waveProfile D E l s) := by
    by_cases h : D.IsRegular l
    · exact (joint_wave D E {l} (by simpa using h)).comp_continuous
        (continuous_const.prodMk continuous_id) (fun _ => Set.mem_singleton _)
    simp only [waveProfile,dif_neg h]
    exact continuous_const
  exact isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    ((test_continuous D E).comp (continuous_const.prodMk v)).continuousOn

def optimalScale (l : ℝ) (L : Profiles D E) := (best_scale D E l L).choose

theorem optimal_range (l : ℝ) (L : Profiles D E) :
    optimalScale D E l L ∈ Set.Icc (0:ℝ) 1 := (best_scale D E l L).choose_spec.1

def chosen (ε l : ℝ) (L : Profiles D E) :=
  localDistance D E L (waveProfile D E l (optimalScale D E l L)) ≤ ε

theorem compared (ε : ℝ) : compares D E (allBalls D E) ε = chosen D E ε := by
  funext l L
  apply propext
  constructor
  · rintro ⟨s,p,t⟩
    exact ((best_scale D E l L).choose_spec.2 s p).trans t
  exact fun h => ⟨_,optimal_range D E l L,h⟩

variable (Λ : Set ℝ) (Z : ℕ → B.Parts)
    (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)

include grow k r in
theorem density_one {ε δ : ℝ} (a : 0 < ε) (p : 0 < δ) :
    Tendsto (fun n => (lawOfGraphs Z n).prob (fun g => ∃ b : (Z n).Modes g,
      δ < ((Finset.univ.filter (fun i => b.energy i ∈ Λ ∧
        ε < localDistance D E ((Z n).modeLaw D E g b i)
          (waveProfile D E (b.energy i) (optimalScale D E (b.energy i)
            ((Z n).modeLaw D E g b i))))).card : ℝ) / (Z n).N))
      atTop (𝓝 0) := by
  have t := simultaneous_density D E Λ _ Z grow (compact_profiles D E (realizes D E))
    (support_upgrade D E Z grow) k r (accepts_cost D E (allBalls D E) Λ r a) p
  simp_rw [defect_count,compared,chosen,not_le] at t
  exact t

include grow k r in
theorem uniform_window {ε : ℝ} (a : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∃ c : ℝ, 0 < c ∧
      ∀ β : ℝ, 0 < β → Tendsto (fun n => (lawOfGraphs Z n).prob
        ((Z n).windowFailure D E (allBalls D E) Λ h ε β c)) atTop (𝓝 0) :=
  uniform_windows D E (allBalls D E) Λ Z grow k r a

end Types.Parts
end GaussianWave

end

/-!
# Selecting window radii and error tolerances simultaneously
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

open Config.Numbering
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Warming

theorem select_late (A : ℕ → ℕ → Prop) (h : ∀ j, ∀ᶠ n in atTop, A j n) :
    ∃ m : ℕ → ℕ, Monotone m ∧ Tendsto m atTop atTop ∧ ∀ᶠ n in atTop, A (m n) n := by
  choose N q using fun j => eventually_atTop.1 (h j)
  let m n := Nat.findGreatest (fun j => N j ≤ n) n
  refine ⟨m,fun _ _ a => Nat.findGreatest_mono (fun _ b => le_trans b a) a,?_,?_⟩
  · apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop j,eventually_ge_atTop (N j)] with n e t
    exact Nat.le_findGreatest e t
  filter_upwards [eventually_ge_atTop (N 0)] with n e
  exact q _ _ (Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) e)

theorem width_selection (d : ℕ → ℝ) (q : ∀ j, 0 < d j) :
    ∃ h : ℕ → ℝ, Antitone h ∧ Tendsto h atTop (𝓝 0) ∧ ∀ j, 0 < h j ∧ h j ≤ d j := by
  let h : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (min (height 0) (d 0))
    (fun j u => min u (min (height (j+1)) (d (j+1))))
  have e (j : ℕ) : 0 < h j ∧ h j ≤ height j ∧ h j ≤ d j := by
    induction j with
    | zero => exact ⟨lt_min (pos _) (q _),min_le_left _ _,min_le_right _ _⟩
    | succ j ih =>
      exact ⟨lt_min ih.1 (lt_min (pos _) (q _)),(min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
  exact ⟨h,antitone_nat_of_succ_le (fun _ => min_le_left _ _),
    squeeze_zero (fun j => (e j).1.le) (fun j => (e j).2.1) Quant.fine,
    fun j => ⟨(e j).1,(e j).2.2⟩⟩

variable (Λ : Set ℝ) (Z : ℕ → B.Parts)
    (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)

def lowOrBad (h τ : ℝ) (g : Shuffle P.color) :=
  ∃ (b : P.Modes g) (l : ℝ), l ∈ Λ ∧
    (((Finset.univ.filter (P.inWindow g b l h)).card : ℝ) < 1/τ ∨
      τ < P.badFraction D E (allBalls D E) g b l h τ)

include grow k r in
theorem shrinking_windows :
    ∃ h τ : ℕ → ℝ, Antitone h ∧ Antitone τ ∧ Tendsto h atTop (𝓝 0) ∧
      Tendsto τ atTop (𝓝 0) ∧ (∀ n, 0 < h n ∧ 0 < τ n) ∧
      Tendsto (fun n => (lawOfGraphs Z n).prob
        ((Z n).lowOrBad D E Λ (h n) (τ n))) atTop (𝓝 0) := by
  choose d p u using fun j => uniform_window D E Λ Z grow k r (pos j)
  obtain ⟨w,b,t,z⟩ := width_selection d p
  choose c a e using fun j => u j (w j) (z j).1 (z j).2
  let A := fun j n => (lawOfGraphs Z n).prob ((Z n).lowOrBad D E Λ (w j) (height j)) ≤ height j
  have y (j) : ∀ᶠ n in atTop, A j n := by
    filter_upwards [(e j _ (pos j)).eventually (gt_mem_nhds (pos j)),
      grow.eventually (eventually_ge_atTop (1 / height j / c j))] with n l s
    refine le_trans (Law.prob_mono _ ?_) l.le
    rintro g ⟨B,x,hx,f⟩
    refine ⟨B,x,hx,f.imp_left ?_⟩
    intro v
    rw [rank_count,div_lt_iff₀ (Nat.cast_pos.mpr (Z n).size)]
    exact v.trans_le ((div_le_iff₀ (a j)).mp s |>.trans_eq (mul_comm _ _))
  obtain ⟨m,g,f,h⟩ := select_late A y
  have z' : Antitone height := by
    intro i j e
    exact inv_anti₀ (Quant.step_pos _) (by unfold Quant.step; gcongr)
  have v : Tendsto (height ∘ m) atTop (𝓝 0) := Quant.fine.comp f
  exact ⟨w ∘ m,height ∘ m,b.comp_monotone g,z'.comp_monotone g,t.comp f,v,
    fun n => ⟨(z _).1,pos _⟩,squeeze_zero' (.of_forall fun _ => Law.prob_nonneg _ _) h v⟩

end Types.Parts
end GaussianWave

end
