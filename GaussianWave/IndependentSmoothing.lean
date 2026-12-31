import GaussianWave.GaussianWindows
import GaussianWave.SimpleModel
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Uniformity over all bounded tests follows from the event bound
via layer cake. The test may depend on a label or graph draw. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace BoundedContinuousFunction
open Sampling Superposition
namespace Independent

theorem bounded_test {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ C : ℝ} (p : 0 ≤ C)
    (e : ∀ A : Set X, MeasurableSet A → |ν.real A - μ.real A| ≤ δ)
    (f : X →ᵇ ℝ) (b : ∀ x, |f x| ≤ C) :
    |(∫ x, f x ∂ν) - ∫ x, f x ∂μ| ≤ 2*C*δ := by
  let S (t : ℝ) := {x : X | t ≤ f x + C}
  have h (ρ : Measure X) [IsProbabilityMeasure ρ] :
      (∫ x, f x ∂ρ) + C = ∫ t in Ioc 0 (2*C), ρ.real (S t) := by
    have a := ((f.integrable ρ).add (integrable_const C)).integral_eq_integral_Ioc_meas_le
      (M := 2*C) (.of_forall fun x => by dsimp; linarith [(abs_le.mp (b x)).1])
      (.of_forall fun x => by dsimp; linarith [(abs_le.mp (b x)).2])
    simp only [Pi.add_apply] at a
    rw [integral_add (f.integrable ρ) (integrable_const C)] at a
    simpa [S] using a
  have u (ρ : Measure X) [IsProbabilityMeasure ρ] :
      IntegrableOn (fun t => ρ.real (S t)) (Ioc 0 (2*C)) := by
    apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    · apply (Measurable.ennreal_toReal (Antitone.measurable ?_)).aestronglyMeasurable
      exact fun _ _ hst => measure_mono (fun _ h => hst.trans h)
    exact .of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  rw [← add_sub_add_right_eq_sub _ _ C,h,h,← integral_sub (u ν) (u μ),← Real.norm_eq_abs]
  have w := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc 0 (2*C)))
    (f := fun t => ν.real (S t) - μ.real (S t)) (C := δ)
    (.of_forall fun t => by
      rw [Real.norm_eq_abs]
      exact e _ (measurableSet_le measurable_const (f.continuous.measurable.add_const _)))
  have a : (volume.restrict (Ioc 0 (2*C))).real univ = 2*C := by
    rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter,Real.volume_real_Ioc,
      sub_zero,max_eq_left (by positivity)]
  simpa only [a,mul_comm δ] using w

end Independent
end GaussianWave

end

/-! Uniform integration for graph-dependent tests of a Gaussian pair. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace BoundedContinuousFunction
open Sampling Superposition
namespace Independent

variable {J : Type} [Fintype J] {K : Matrix J J ℝ}
    {μ : Measure (J → ℝ)} [IsGaussian μ]
    {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {P : ∀ n, Law (Ω n)}
    {M : ∀ n, Ω n → Matrix J J ℝ} {ν : ∀ n, Ω n → Measure (J → ℝ)}

theorem variable_tests (u : CenteredCov μ K) (p : K.PosDef)
    (g : ∀ n i, IsGaussian (ν n i)) (v : ∀ n i, CenteredCov (ν n i) (M n i))
    (t : InProb P M K) (f : ∀ n, Ω n → ((J → ℝ) →ᵇ ℝ))
    {C : ℝ} (b : 0 ≤ C) (w : ∀ n i x, |f n i x| ≤ C)
    (m : ∀ n i, (∫ x, f n i x ∂μ) = 0) :
    Tendsto (fun n => (P n).mean (fun i => ∫ x, f n i x ∂ν n i)) atTop (𝓝 0) := by
  have a : InProb P (fun n i => ∫ x, f n i x ∂ν n i) 0 := by
    apply t.pull
    intro S h
    obtain ⟨ε,e,s⟩ := Metric.mem_nhds_iff.mp h
    let δ := ε/(2*C+1)
    have d : 0 < δ := by unfold δ; positivity
    refine ⟨_,u.events_any p d,?_⟩
    intro n i j
    haveI := g n i
    apply s
    have k := bounded_test b (j _ (g n i) (v n i)) (f n i) (w n i)
    rw [m] at k
    rw [Metric.mem_ball,Real.dist_eq]
    apply k.trans_lt
    rw [show 2*C*δ = ε - δ by unfold δ; field_simp; ring]
    exact sub_lt_self _ d
  apply a.average id continuousAt_id (isCompact_Icc (a := -C) (b := C)) continuousOn_id
  intro n i
  haveI := g n i
  have y := norm_integral_le_of_norm_le_const (μ := ν n i)
    (f := f n i) (C := C) (.of_forall fun x => by rw [Real.norm_eq_abs]; exact w n i x)
  apply abs_le.mp
  simpa [Real.norm_eq_abs] using y

variable {R H : Type} [Fintype R] [Fintype H]
    (ρ : Measure (J → ℝ)) [IsProbabilityMeasure ρ]
    (f : R → ((J → ℝ) →ᵇ ℝ)) (U : Law R) (s : R → J → H)

def product (t : R × R) : ((J ⊕ J) → ℝ) →ᵇ ℝ :=
  (centered ρ (f t.1)).compContinuous ⟨restrictLabels Sum.inl,(takeCoords Sum.inl).continuous⟩ *
  (centered ρ (f t.2)).compContinuous ⟨restrictLabels Sum.inr,(takeCoords Sum.inr).continuous⟩

omit [Fintype R] in
theorem product_zero (t : R × R) : (∫ x, product ρ f t x ∂double ρ) = 0 := by
  have a : (∫ x, centered ρ (f t.1) x ∂ρ) = 0 := by
    simp only [centered,BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.const_apply]
    rw [integral_sub ((f _).integrable ρ) (integrable_const _)]
    simp
  rw [double,integral_map (paste J).continuous.measurable.aemeasurable
    (product ρ f t).continuous.aestronglyMeasurable]
  change (∫ x, centered ρ (f t.1) x.1 * centered ρ (f t.2) x.2 ∂ρ.prod ρ) = 0
  rw [integral_prod_mul,a,zero_mul]

omit [Fintype R] [Fintype J] in
theorem product_bound {C : ℝ} (e : ∀ i x, |f i x| ≤ C) (t : R × R) (x) :
    |product ρ f t x| ≤ (2*C)^2 := by
  have a (i) (y) : |centered ρ (f i) y| ≤ 2*C := by
    have q := norm_integral_le_of_norm_le_const (μ := ρ) (f := f i) (C := C)
      (.of_forall fun y => by rw [Real.norm_eq_abs]; exact e i y)
    have z : |∫ x, f i x ∂ρ| ≤ C := by simpa [Real.norm_eq_abs] using q
    change |f i y - ∫ x, f i x ∂ρ| ≤ _
    linarith [abs_sub (f i y) (∫ x, f i x ∂ρ),e i y]
  change |centered ρ (f t.1) _ * centered ρ (f t.2) _| ≤ _
  rw [abs_mul,sq]
  exact mul_le_mul (a _ _) (a _ _) (abs_nonneg _) ((abs_nonneg _).trans (a t.1 0))

def diff (y : H → ℝ) :=
  U.mean (fun i => f i (restrictLabels (s i) y)) - U.mean (fun i => ∫ x, f i x ∂ρ)

omit [Fintype H] [Fintype J] [IsProbabilityMeasure ρ] in
theorem diff_square (y : H → ℝ) :
    diff ρ f U s y ^ 2 =
      U.two.mean (fun t => product ρ f t (restrictLabels (pick2 s t) y)) := by
  rw [diff,sq,← U.mean_sub,U.mean_product]
  rfl

variable (V : Measure (H → ℝ)) [IsProbabilityMeasure V]

omit [Fintype H] [IsProbabilityMeasure ρ] in
theorem diff_integrable : Integrable (fun y => diff ρ f U s y ^ 2) V := by
  simp_rw [diff_square]
  simp only [Law.mean,LinearMap.coe_mk,AddHom.coe_mk]
  exact integrable_finset_sum _ (fun t _ =>
    (composed_integrable (product ρ f t) (measurable_restrictLabels (pick2 s t))).const_mul _)

omit [Fintype H] [IsProbabilityMeasure ρ] in
theorem diff_formula :
    (∫ y, diff ρ f U s y ^ 2 ∂V) =
      U.two.mean (fun t => ∫ x, product ρ f t x ∂V.map (restrictLabels (pick2 s t))) := by
  simp_rw [diff_square]
  rw [interchange V U.two (fun t y => product ρ f t (restrictLabels (pick2 s t) y))
    (fun _ => composed_integrable _ (measurable_restrictLabels _))]
  exact congrArg U.two.mean (funext fun _ => (integral_map
    (measurable_restrictLabels _).aemeasurable (product ρ f _).continuous.aestronglyMeasurable).symm)

end Independent
end GaussianWave

end

/-! One finite Gaussian field supplies independent marks asymptotically.
The test at a row can depend on the entire graph and on the row. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical BoundedContinuousFunction InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant

open Superposition Independent

variable (g : Shuffle P.color) (l η s : ℝ)

def noiseInput (ξ : P.Site → ℝ) :=
  (Real.sqrt s • Ambient.raw (P.noiseMatrix l η g)) *ᵥ
    restrictLabels (equivFin P.Site).symm ξ

theorem input_measurable : Measurable (P.noiseInput g l η s) :=
  (continuous_applyMatrix _).measurable.comp (measurable_restrictLabels _)

theorem input_law (h : 0 < s) :
    (iid P.Site).map (P.noiseInput g l η s) = Ambient.gaussianLaw (P.noiseMatrix l η g) s := by
  rw [iid_reindex,Ambient.rescale _ h,Measure.map_map (P.input_measurable g l η s)
    (measurable_restrictLabels _)]
  congr 1
  funext x
  simp only [Function.comp_apply,noiseInput]
  congr 1
  ext i
  simp [restrictLabels]

def noiseLabels (ξ : P.Site → ℝ) := restrictLabels (equivFin P.Site) (P.noiseInput g l η s ξ)

namespace Rows
variable {D} {x : V} {C : ℝ} {d : ℕ}
    (Z : ℕ → B.Parts) (T : ∀ n, Rows (Z n) D x C)
    (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (h : 0 ≤ C) (e : Fin d → V)

include grow h in
theorem marked_tests {μ : Measure (Vec d)} [IsGaussian μ]
    (a : 0 < η) (b : 0 < s)
    (u : CenteredCov μ (s • Matrix.of fun i j => D.noiseK l η (e i) (e j)))
    (p : (s • Matrix.of fun i j => D.noiseK l η (e i) (e j)).PosDef)
    (f : ∀ n, Shuffle (Z n).color → (T n).R → (Vec d →ᵇ ℝ))
    {K : ℝ} (k : ∀ n g r y, |f n g r y| ≤ K) :
    Tendsto (fun z : Trial Z => Independent.diff μ (f z.n z.graph) (T z.n).law
      ((T z.n).indices e z.graph) ((Z z.n).noiseInput z.graph l η s z.coeff))
      (high Z) (𝓝 0) := by
  let ν (n : ℕ) (g : Shuffle (Z n).color) :=
    (iid (Z n).Site).map ((Z n).noiseInput g l η s)
  haveI (n : ℕ) (g : Shuffle (Z n).color) : IsGaussian (ν n g) := by
    rw [show ν n g = _ from (Z n).input_law g l η s b]
    exact Ambient.raw_gaussian _ b
  have c (n : ℕ) (g : Shuffle (Z n).color) :
      CenteredCov (ν n g) (orderedK ((Z n).noiseMatrix l η g) s) := by
    rw [show ν n g = _ from (Z n).input_law g l η s b]
    exact Ambient.raw_centered (finiteNoise_positive ((Z n).hermitian ((Z n).draw g)) l a) b
  let v n g := (T n).indices e g
  have w := variable_tests (double_cov u) (double_pos u p)
    (ν := fun n t => (ν n t.1).map (restrictLabels (pick2 (v n t.1) t.2)))
    (fun n t => gaussian_coords _) (fun n t =>
      (c n t.1).coords (pick2 (v n t.1) t.2))
    (pair_limit Z T grow h l a s e) (fun n t => Independent.product μ (f n t.1) t.2)
    (sq_nonneg (2*K)) (fun n t => product_bound μ _ (k n t.1) t.2)
    (fun n t => product_zero μ _ t.2)
  apply high_second
  · intro n g
    simp only [sub_zero]
    exact (diff_integrable μ (f n g) (T n).law (v n g) (ν n g)).comp_measurable
      ((Z n).input_measurable g l η s)
  apply w.congr
  intro n
  dsimp only [pairDraw]
  rw [Law.joint_mean]
  refine congrArg (lawOfGraphs Z n).mean (funext fun g => ?_)
  simp only [sub_zero]
  refine (diff_formula μ (f n g) (T n).law (v n g) (ν n g)).symm.trans ?_
  exact integral_map ((Z n).input_measurable g l η s).aemeasurable
    (diff_integrable μ (f n g) (T n).law (v n g) (ν n g)).aestronglyMeasurable

end Rows

end Types.Parts
end GaussianWave

end

/-! Attaining a profile in joint probability suffices for almost-sure
typicality on the same sizes. The set of such profiles is closed. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical BoundedContinuousFunction InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant

open Superposition Independent
variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

variable (X : Marginals D E Y)
theorem gap_iff {A : Type} {L : Filter A} {U : A → Marginals D E Y} :
    Tendsto U L (𝓝 X) ↔ Tendsto (fun n => fullGap D E (U n) X) L (𝓝 0) := by
  constructor
  · intro h
    have t := (full_continuous D E X).continuousAt.tendsto.comp h
    rw [full_zero] at t
    exact t
  intro h
  apply tendsto_pi_nhds.mpr
  intro k
  let H := readLP (Y := Y) D E k
  have t := h.div_const (radiusFactor D E k)
  rw [zero_div] at t
  have d : Tendsto (fun n => H (U n k)) L (𝓝 (H (X k))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => dist_nonneg)
    exact fun n => (le_div_iff₀' (radius_pos D E k)).mpr
      ((gap_sum D E (U n) X).le_tsum k (fun j _ => gap_nn _ _ _ _ j))
  simpa using (H.symm.continuous.tendsto _).comp d

theorem full_le (L : Marginals D E Y) : fullGap D E L X ≤ 2 := by
  have t := summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  refine ((gap_sum D E L X).tsum_le_tsum (fun k =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using gap_bound D E L X k)) t).trans ?_
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

variable [Nonempty Y] (Z : ℕ → B.Parts) (g : StrictMono fun n => (Z n).N)

def Ordinary := TypicalSizes D E X Z (fun n => draws (Z n).color)

include g

theorem attained (h : Ordinary D E X Z) :
    Tendsto (fun z : Trial Z => (Z z.n).readAll D E z.graph
      ((Z z.n).realizeAll D E X z.graph)) (high Z) (𝓝 X) := by
  have t := (typical_sizes_iff D E X Z g (unconditioned Z)).mp h
  have a : InProb (lawOfGraphs Z) (fun n i => (Z n).attainable D E X i) 0 :=
    inProb_of_mean_zero (fun n i => (Z n).attain_nn D E X i) t
  apply (gap_iff D E X).mpr
  exact high_graph Z (F := fun n i => (Z n).attainable D E X i) a

theorem ordinary_from_samples (f : ∀ z : Trial Z, (Z z.n).Site → Y)
    (t : Tendsto (fun z => (Z z.n).readAll D E z.graph (f z)) (high Z) (𝓝 X)) :
    Ordinary D E X Z := by
  have h := ((gap_iff D E X).mp t).add
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop ((growing Z g).comp (high_index Z)))
  rw [zero_add] at h
  have s : Tendsto (fun z : Trial Z => (Z z.n).attainable D E X z.graph) (high Z) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => attain_nn _ _ _ _ _) (fun z => attain_bound _ _ _ _ _ (f z))
  have a : InProb (lawOfGraphs Z) (fun n i => (Z n).attainable D E X i) 0 := by
    intro S e
    have b := (high_iff Z _).mp (s.eventually e)
    simp only [chance_graph] at b
    exact b
  apply (typical_sizes_iff D E X Z g (unconditioned Z)).mpr
  exact a.average id continuousAt_id (isCompact_Icc (a := (0:ℝ)) (b := 2)) continuousOn_id
    (fun n i => ⟨attain_nn _ _ _ _ _,full_le D E X _⟩)

theorem ordinary_closed {A : Type} {L : Filter A} [L.NeBot]
    (X' : A → Marginals D E Y) (t : Tendsto X' L (𝓝 X)) (w : ∀ᶠ a in L, Ordinary D E (X' a) Z) :
    Ordinary D E X Z := by
  apply (typical_sizes_iff D E X Z g (unconditioned Z)).mpr
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨a,h,b⟩ := (w.and (((gap_iff D E X).mp t).eventually
    (gt_mem_nhds (by positivity : 0 < ε/3)))).exists
  have v := (typical_sizes_iff D E (X' a) Z g (unconditioned Z)).mp h
  have u := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (growing Z g)
  filter_upwards [v.eventually (gt_mem_nhds (by positivity : 0 < ε/3)),
    u.eventually (gt_mem_nhds (by positivity : 0 < ε/3))] with n p q
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (show 0 ≤ meanTarget D E X Z n from Law.mean_nonneg _ (fun _ => attain_nn _ _ _ _ _))]
  have y : meanTarget D E X Z n ≤ meanTarget D E (X' a) Z n + fullGap D E (X' a) X +
      1/(Z n).N := by
    let U := draws (Z n).color
    unfold meanTarget
    rw [← U.avg_const (1/(Z n).N),← U.avg_const (fullGap D E (X' a) X),
      ← Law.mean_add,← Law.mean_add]
    apply Law.mono
    intro i
    exact ((Z n).attain_bound D E X i ((Z n).realizeAll D E (X' a) i)).trans
      (add_le_add_right ((full_add D E X _ (X' a)).trans_eq (add_comm _ _)) _)
  exact y.trans_lt (by linarith)

end Types.Parts
end GaussianWave

end

/-! Independent product ball laws under a common reading of both labels.
Only separate continuity is needed. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace BoundedContinuousFunction
open Sampling Superposition
namespace Independent
variable {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

variable {A : Type} [TopologicalSpace A] [FirstCountableTopology A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (f : A × Y →ᵇ ℝ) (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure Y)

def integrateRight : A →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
  (fun x => ∫ y, f (x,y) ∂(ν : Measure Y))
  (continuous_of_dominated
    (fun x => (f.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => .of_forall fun y => f.norm_coe_le_norm (x,y))
    (integrable_const ‖f‖)
    (.of_forall fun y => f.continuous.comp (continuous_id.prodMk continuous_const)))
  ‖f‖ (fun x => by
    have w := norm_integral_le_of_norm_le_const (μ := (ν : Measure Y))
      (f := fun y => f (x,y)) (C := ‖f‖) (.of_forall fun y => f.norm_coe_le_norm _)
    simpa using w)

def joint : ProbabilityMeasure (A × Y) :=
  ⟨(μ : Measure A).prod (ν : Measure Y),inferInstance⟩

omit [FirstCountableTopology Y] in
theorem joint_integral : (∫ z, f z ∂(joint μ ν : Measure _)) =
    ∫ x, integrateRight f ν x ∂(μ : Measure _) :=
  integral_prod _ (f.integrable _)

omit [FirstCountableTopology A] in
theorem joint_right (μ : ProbabilityMeasure A) : Continuous (joint (Y := Y) μ) := by
  apply continuous_iff_continuousAt.mpr
  intro ρ
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro b
  let c : Y × A →ᵇ ℝ := b.compContinuous ⟨Prod.swap,continuous_swap⟩
  have t (σ : ProbabilityMeasure Y) :
      (∫ z, b z ∂(joint μ σ : Measure _)) = ∫ y, integrateRight c μ y ∂(σ : Measure _) :=
    integral_prod_symm _ (b.integrable _)
  simp_rw [t]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_id (x := 𝓝 ρ)) (integrateRight c μ)

variable {J : Type} [Fintype J]
def zip : (J → Y) × (J → ℝ) → (J → Y × ℝ) := fun z i => (z.1 i,z.2 i)

omit [FirstCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [Fintype J] in
theorem zip_cont : Continuous (zip (J := J) (Y := Y)) := by unfold zip; fun_prop

def paired (X : ProbabilityMeasure (J → Y)) (N : ProbabilityMeasure (J → ℝ)) :=
  (joint X N).map zip_cont.measurable.aemeasurable

omit [FirstCountableTopology Y] in
theorem paired_cont (X : ProbabilityMeasure (J → Y)) : Continuous (paired X) :=
  (ProbabilityMeasure.continuous_map zip_cont).comp (joint_right X)

def testPair (t : (J → Y × ℝ) →ᵇ ℝ) := t.compContinuous ⟨zip,zip_cont⟩

def testAt (t : (J → Y × ℝ) →ᵇ ℝ) (x : J → Y) : (J → ℝ) →ᵇ ℝ :=
  (testPair t).compContinuous ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

theorem paired_integral (X : ProbabilityMeasure (J → Y)) (N : ProbabilityMeasure (J → ℝ))
    (t : (J → Y × ℝ) →ᵇ ℝ) :
    (∫ z, t z ∂(paired X N : Measure _)) =
    ∫ z, integrateRight (testPair t) N z ∂(X : Measure _) := by
  refine Eq.trans ?_ (joint_integral (testPair t) X N)
  exact integral_map (μ := (joint X N : Measure _)) (f := t)
    (zip_cont (Y := Y) (J := J)).measurable.aemeasurable t.continuous.aestronglyMeasurable

end Independent
end GaussianWave

end

/-! Typicality of independent pairs at each positive resolvent height.
The two coordinates are sampled with a single root and a single set of orders. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical BoundedContinuousFunction InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant

open Superposition Independent
variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

open Region
variable (X : Marginals D E Y) (Z : ℕ → B.Parts) (g : StrictMono fun n => (Z n).N)
    (l : ℝ) {η : ℝ} (a : 0 < η)

def appendLaw (N : Marginals D E ℝ) : Marginals D E (Y × ℝ) :=
  fun k i => paired (X k i) (N k i)

def noiseBall (η : ℝ) (a : 0 < η) : Marginals D E ℝ :=
  fun k i => ⟨Ambient.gaussianLaw (covMat (D.noiseK l η) (region D E k i)) η⁻¹,
    by haveI := Ambient.raw_gaussian (covMat (D.noiseK l η) (region D E k i)) (inv_pos.mpr a)
       infer_instance⟩

variable [Nonempty Y]

def independentMarks (η : ℝ) (z : Trial Z) (v : (Z z.n).Site) :=
  ((Z z.n).realizeAll D E X z.graph v,
    (Z z.n).noiseLabels z.graph l η η⁻¹ z.coeff v)

include g a in
theorem joint_readings (h : Ordinary D E X Z) :
    Tendsto (fun z : Trial Z =>
      (Z z.n).readAll D E z.graph (independentMarks D E X Z l η z))
      (high Z) (𝓝 (appendLaw D E X (noiseBall D E l η a))) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro i
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro t
  let M := covMat (D.noiseK l η) (region D E k i)
  let N := noiseBall D E l η a k i
  have p : M.PosDef := D.noise_strict l a _
  have b := inv_pos.mpr a
  let T n := (Z n).freshRows D E k i
  let f (n : ℕ) (j : Shuffle (Z n).color) (r : (T n).R) :=
    testAt t (readBall j D E k i ((Z n).realizeAll D E X j) r)
  haveI := Ambient.raw_gaussian M b
  have v := Rows.marked_tests l η η⁻¹ Z T (growing Z g) (inv_pos.mpr (B.positive i)).le
    (orderOfSet (region D E k i)) a b (Ambient.raw_centered p b) (Ambient.ordered_pos p b)
    f (K := ‖t‖) (fun n j r y => by
      rw [← Real.norm_eq_abs]
      exact t.norm_coe_le_norm _)
  have w := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (attained D E X Z g h) k) i)
    (integrateRight (testPair t) N)
  have e := v.add w
  rw [zero_add] at e
  simp only [appendLaw,paired_integral]
  refine e.congr fun z => ?_
  simp only [readAll,readings,uniform_integral,Independent.diff]
  exact sub_add_cancel _ _

include g a in
theorem smoothing_resolvent (h : Ordinary D E X Z) :
    Ordinary D E (appendLaw D E X (noiseBall D E l η a)) Z :=
  ordinary_from_samples D E _ Z g (independentMarks D E X Z l η)
    (joint_readings D E X Z g l a h)

end Types.Parts
end GaussianWave

end

/-! A Gaussian resolvent process on the full typed tree and all its
ordered ball laws, with the factor η removed from the covariance. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical BoundedContinuousFunction InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

open Region
namespace TypedTree
variable (D : TypedTree B V) (l : ℝ) {η : ℝ} (a : 0 < η)

def imKernel (a : 0 < η) : PositiveKernel V where
  val := D.imEntry l η
  symm := D.im_symm l a
  positive {J} _ v c := by
    let S := Set.range v
    letI := (Set.finite_range v).fintype
    let w (j : J) : S := ⟨v j,j,rfl⟩
    have e := ((D.im_strict l a S).posSemidef.submatrix w).2 c
    simp only [dotProduct,star_trivial,mulVec,submatrix_apply,covMat,of_apply,Pi.star_apply] at e
    exact e

def imFactor (a : 0 < η) : (D.imKernel l a).Factor := by
  haveI := D.countable
  haveI := D.tree.isConnected.nonempty
  exact (D.imKernel l a).factor

def resolventField (a : 0 < η) : Process D where
  μ := (D.imFactor l a).law
  prob := inferInstance
  invariant e _ := (D.imFactor l a).invariant e fun x y =>
    mul_left_cancel₀ a.ne' (D.noise_map l a e x y)

theorem resolvent_gaussian : (D.resolventField l a).Gaussian :=
  fun {_} _ v => (D.imFactor l a).finite_gaussian v

theorem resolvent_kernel : (D.resolventField l a).Eigen (D.imEntry l η) :=
  ⟨(D.imFactor l a).mean,(D.imFactor l a).pair⟩

end TypedTree

namespace Process
variable {D : TypedTree B V} (W : Process D) {K : V → V → ℝ}

theorem gaussian_covariance (g : W.Gaussian) (e : W.Eigen K) {J : Type} [Fintype J]
    (v : J → V) : CenteredCov (W.μ.map (restrictLabels v))
      (Matrix.of fun i j => K (v i) (v j)) := by
  haveI := g v
  have h := (measurable_restrictLabels v).aemeasurable (μ := W.μ)
  refine ⟨fun i => ?_,fun i => ?_,fun i j => ?_⟩
  · exact IsGaussian.memLp_dual (W.μ.map (restrictLabels v))
      (ContinuousLinearMap.proj i : (J → ℝ) →L[ℝ] ℝ) 2 (by simp)
  · rw [integral_map h (measurable_pi_apply i).aestronglyMeasurable]
    exact e.centered _
  rw [integral_map h ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
  exact e.kernel _ _

end Process

namespace Types.Parts
variable (D : TypedTree B V) (E : Expanding B) (l : ℝ) {η : ℝ} (a : 0 < η)

theorem noise_profile (W : Process D) (g : W.Gaussian) (e : W.Eigen (D.imEntry l η)) :
    noiseBall D E l η a = profile D E W := by
  funext k i
  let v := orderOfSet (region D E k i)
  let M := covMat (D.noiseK l η) (region D E k i)
  have p : M.PosDef := D.noise_strict l a _
  have b := inv_pos.mpr a
  haveI := Ambient.raw_gaussian M b
  haveI := g v
  apply Subtype.ext
  change Ambient.gaussianLaw M η⁻¹ = regionLaw W _
  rw [reg_eq]
  have m : orderedK M η⁻¹ = Matrix.of fun x y => D.imEntry l η (v x) (v y) := by
    ext x y
    change η⁻¹ * (η * _) = _
    rw [inv_mul_cancel_left₀ a.ne']
    rfl
  have c := Ambient.raw_centered p b
  rw [m] at c
  exact Superposition.gaussian_unique c (W.gaussian_covariance g e v)

end Types.Parts
end GaussianWave

end

/-! From fixed resolvent height to an independent Gaussian wave. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical BoundedContinuousFunction InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant

open Superposition Independent

open Region

theorem profile_gaussian (W : Process D) {K : V → V → ℝ}
    (g : W.Gaussian) (e : W.Eigen K) (k : ℕ) (i : I) :
    CenteredCov (profile D E W k i : Measure (Vec (card (region D E k i))))
      (Matrix.of fun x y =>
        K (orderOfSet (region D E k i) x) (orderOfSet (region D E k i) y)) ∧
    IsGaussian (profile D E W k i : Measure (Vec (card (region D E k i)))) := by
  change CenteredCov (regionLaw W _) _ ∧ IsGaussian (regionLaw W _)
  rw [reg_eq]
  exact ⟨W.gaussian_covariance g e _,g _⟩

variable {l : ℝ} (r : D.IsRegular l)

include r in
theorem resolvent_limit (W : Process D) (w : W.Gaussian) (m : W.Eigen (D.covariance l)) :
    Tendsto (fun n => profile D E (D.resolventField l (pos n)))
      atTop (𝓝 (profile D E W)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro i
  have f n := profile_gaussian D E _ (D.resolvent_gaussian l (pos n))
    (D.resolvent_kernel l (pos n)) k i
  have j := profile_gaussian D E W w m k i
  refine CompactLaw.gaussian_limit (fun n => (f n).1) j.1 (fun n => (f n).2) j.2 ?_
  intro x y
  let v := orderOfSet (region D E k i)
  have h := Complex.continuous_im.continuousAt.tendsto.comp
    ((D.joint_green E r (v x) (v y)).comp (CavitySystem.vertical_upper l))
  have e : D.covariance l (v x) (v y) = _ := h.limUnder_eq
  simp only [of_apply]
  rw [e]
  exact h.comp down

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

variable [Nonempty Y] (X : Marginals D E Y) (Z : ℕ → B.Parts)
    (g : StrictMono fun n => (Z n).N)

include g in
theorem smoothing_fixed {η : ℝ} (a : 0 < η) (W : Process D)
    (w : W.Gaussian) (m : W.Eigen (D.imEntry l η)) (h : Ordinary D E X Z) :
    Ordinary D E (appendLaw D E X (profile D E W)) Z := by
  rw [← noise_profile D E l a W w m]
  exact smoothing_resolvent D E X Z g l a h

include g r in
theorem smoothing_wave (W : Process D) (w : W.Gaussian)
    (m : W.Eigen (D.covariance l)) (h : Ordinary D E X Z) :
    Ordinary D E (appendLaw D E X (profile D E W)) Z := by
  apply ordinary_closed (L := (atTop : Filter ℕ)) D E _ Z g
    (fun n => appendLaw D E X (profile D E (D.resolventField l (pos n))))
  · apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_pi_nhds.mpr
    intro i
    exact (paired_cont (X k i)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (resolvent_limit D E r W w m) k) i)
  exact .of_forall fun n => smoothing_fixed D E X Z g (pos n) _
    (D.resolvent_gaussian l _) (D.resolvent_kernel l _) h

end Types.Parts
end GaussianWave

end

/-! Continuous maps of all labels on the same sampled graph. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical BoundedContinuousFunction InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant

open Superposition Independent

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

variable {Y' : Type} [MetricSpace Y'] [MeasurableSpace Y'] [BorelSpace Y']
    [SecondCountableTopology Y']
    {A J : Type} [Fintype A] [Fintype J]

def coordinates (p : Y → Y') (v : J → Y) := p ∘ v

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y'] [BorelSpace Y'] [SecondCountableTopology Y'] [Fintype J] in
theorem cont_coordinates {p : Y → Y'} (c : Continuous p) :
    Continuous (coordinates (J := J) p) :=
  continuous_pi fun _ => c.comp (continuous_apply _)

omit [SecondCountableTopology Y] [SecondCountableTopology Y'] in
theorem map_uniform (b : 0 < card A) (u : A → Y) {p : Y → Y'} (c : Continuous p) :
    (uniformImage b u).map c.measurable.aemeasurable = uniformImage b (p ∘ u) := by
  apply Subtype.ext
  change Measure.map p ((card A : ENNReal)⁻¹ • ∑ i, Measure.dirac (u i)) = _
  ext s hs
  rw [Measure.map_apply c.measurable hs,Measure.smul_apply,Measure.finset_sum_apply]
  change _ = ((card A : ENNReal)⁻¹ • ∑ i, Measure.dirac ((p ∘ u) i)) s
  rw [Measure.smul_apply,Measure.finset_sum_apply]
  simp [Measure.dirac_apply',hs,c.measurable hs,Set.indicator]

variable (X : Marginals D E Y) (Z : ℕ → B.Parts)
    (p : Y → Y') (c : Continuous p)

def transform (c : Continuous p) : Marginals D E Y' :=
  fun k i => (X k i).map (cont_coordinates c).measurable.aemeasurable

theorem ordinary_map (h : Ordinary D E X Z) : Ordinary D E (transform D E X p c) Z := by
  obtain ⟨Ω,m,ν,q,H,a,b⟩ := h
  refine ⟨Ω,m,ν,q,H,a,?_⟩
  filter_upwards [b] with ω t
  obtain ⟨f,u⟩ := t
  refine ⟨fun n => p ∘ f n,tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun i => ?_⟩
  have v := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp u k) i
  refine ((ProbabilityMeasure.continuous_map
    (cont_coordinates (J := Fin (card (region D E k i))) c)).continuousAt.tendsto.comp v).congr ?_
  intro n
  exact map_uniform ((Z n).fresh_total D E k i) (readBall (H n ω) D E k i (f n)) (cont_coordinates c)

end Types.Parts
end GaussianWave

end

/-! Independent Gaussian smoothing and the normalized sum at all positive times. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical BoundedContinuousFunction InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant

open Superposition Independent

def combineMarks (t : ℝ) (u : ℝ × ℝ) :=
  (Real.sqrt (1+t))⁻¹ * (u.1 + Real.sqrt t * u.2)

theorem combine_cont (t : ℝ) : Continuous (combineMarks t) := by
  unfold combineMarks
  fun_prop

variable (X W : Process D) {l : ℝ} (r : D.IsRegular l)
    (w : W.Gaussian) (m : W.Eigen (D.covariance l))

theorem warm_profile (t : ℝ) : profile D E (X.warm W t) =
    transform D E (appendLaw D E (profile D E X) (profile D E W))
      (combineMarks t) (combine_cont t) := by
  funext k i
  apply Subtype.ext
  let S := region D E k i
  change regionLaw (X.warm W t) S =
    (((regionLaw X S).prod (regionLaw W S)).map Independent.zip).map
      (coordinates (combineMarks t))
  rw [reg_eq,reg_eq,reg_eq,Measure.map_map
    (cont_coordinates (combine_cont t)).measurable zip_cont.measurable]
  change ((X.μ.prod W.μ).map (mixFields t)).map _ = _
  rw [X.restrict_mix W]
  rfl

theorem fresh_iff : X.FreshTypical E ↔
    ∃ Z : ℕ → B.Parts, StrictMono (fun n => (Z n).N) ∧ Ordinary D E (profile D E X) Z := by
  constructor
  · rintro ⟨Z,Ω,b,ν,q,H,t,a,f⟩
    obtain ⟨φ,h,j⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_natCast_atTop_iff.mp t)
    refine ⟨Z ∘ φ,j,Ω,b,ν,q,fun n => H (φ n),a.along φ,?_⟩
    filter_upwards [f] with ω e
    obtain ⟨u,p⟩ := e
    exact ⟨fun n => u (φ n),tendsto_pi_nhds.mpr fun k => (p k).comp h.tendsto_atTop⟩
  rintro ⟨Z,g,Ω,b,ν,q,H,a,f⟩
  refine ⟨Z,Ω,b,ν,q,H,growing Z g,a,?_⟩
  filter_upwards [f] with ω e
  obtain ⟨u,p⟩ := e
  exact ⟨u,tendsto_pi_nhds.mp p⟩

include r w m in
theorem smoothing (h : X.FreshTypical E) {t : ℝ} (a : 0 < t) :
    (X.warm W t).FreshTypical E ∧
      (X.Eigen (D.covariance l) → (X.warm W t).Eigen (D.covariance l)) := by
  obtain ⟨Z,g,v⟩ := (fresh_iff D E X).mp h
  refine ⟨(fresh_iff D E _).mpr ⟨Z,g,?_⟩,fun j => Process.warm_eigen E r j m a.le⟩
  rw [warm_profile]
  exact ordinary_map D E _ Z _ _ (smoothing_wave D E r (profile D E X) Z g W w m v)

end Types.Parts
end GaussianWave

end
