import GaussianWave.SupportUpgrade
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Sequences

/-!
# Weak compactness of probability measures on a compact space

A bounded family of integrals admits ultrafilter limits. Their positive
linear functional is represented by a probability measure by Riesz–Markov.
-/

noncomputable section
namespace GaussianWave.CompactLaw
open Filter Topology MeasureTheory TopologicalSpace Set
open scoped Classical CompactlySupported

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [MeasurableSpace T] [BorelSpace T]

def eval (f : C_c(T,ℝ)) (P : ProbabilityMeasure T) := ∫ x, f x ∂(P : Measure T)

omit [T2Space T] in
theorem eval_limit (U : Ultrafilter (ProbabilityMeasure T)) (f : C_c(T,ℝ)) :
    ∃ r, Tendsto (eval f) U (𝓝 r) := by
  obtain ⟨M,h⟩ := isCompact_univ.bddAbove_image f.continuous.norm.continuousOn
  have t : ∀ P : ProbabilityMeasure T, eval f P ∈ Set.Icc (-M) M := by
    intro P
    rw [Set.mem_Icc,← abs_le,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have u : Integrable f (P : Measure T) :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    exact (integral_mono u.norm (integrable_const M)
      (fun x => h ⟨x,Set.mem_univ x,rfl⟩)).trans (by simp)
  obtain ⟨r,_,a⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (eval f))
    (le_principal_iff.mpr (show ∀ᶠ P in (U : Filter (ProbabilityMeasure T)),
      eval f P ∈ Set.Icc (-M) M from .of_forall t))
  exact ⟨r,a⟩

def limitFunctional (U : Ultrafilter (ProbabilityMeasure T)) : C_c(T,ℝ) →ₚ[ℝ] ℝ where
  toFun f := (eval_limit U f).choose
  map_add' f g := by
    apply tendsto_nhds_unique (eval_limit U (f+g)).choose_spec
    apply ((eval_limit U f).choose_spec.add (eval_limit U g).choose_spec).congr'
    filter_upwards with P
    exact (integral_add (μ := (P : Measure T))
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)).symm
  map_smul' a f := by
    apply tendsto_nhds_unique (eval_limit U (a • f)).choose_spec
    apply ((eval_limit U f).choose_spec.const_smul a).congr'
    filter_upwards with P
    exact (integral_smul (μ := (P : Measure T)) a f).symm
  monotone' := by
    intro f g h
    apply le_of_tendsto_of_tendsto (eval_limit U f).choose_spec (eval_limit U g).choose_spec
    filter_upwards with P
    exact integral_mono (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport) h

theorem compact_prob : IsCompact (Set.univ : Set (ProbabilityMeasure T)) := by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro U _
  let μ := RealRMK.rieszMeasure (limitFunctional U)
  have v (f : C_c(T,ℝ)) : Tendsto (eval f) U (𝓝 (∫ z, f z ∂μ)) := by
    rw [show (∫ z, f z ∂μ) = _ from RealRMK.integral_rieszMeasure (limitFunctional U) f]
    exact (eval_limit U f).choose_spec
  have p : IsProbabilityMeasure μ := by
    let f : C_c(T,ℝ) := ⟨⟨fun _ => 1,continuous_const⟩,HasCompactSupport.of_compactSpace _⟩
    have t : Tendsto (eval f) U (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards with P
      change (1:ℝ) = ∫ _ : T, (1:ℝ) ∂(P : Measure T)
      simp
    have e : (∫ _ : T, (1:ℝ) ∂μ) = 1 := tendsto_nhds_unique (v f) t
    rw [integral_const,smul_eq_mul,mul_one,Measure.real] at e
    have q : μ univ ≠ ⊤ := by intro w; simp [w] at e
    exact ⟨by rw [← ENNReal.ofReal_toReal q,e,ENNReal.ofReal_one]⟩
  refine ⟨⟨μ,p⟩,Set.mem_univ _,?_⟩
  rw [← tendsto_id']
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  exact v ⟨F.toContinuousMap,HasCompactSupport.of_compactSpace _⟩

end GaussianWave.CompactLaw

end

/-!
# Returning from a compactification to the original measurable space
-/

noncomputable section
namespace GaussianWave.CompactLaw
open Filter Topology MeasureTheory TopologicalSpace Set
open scoped Classical CompactlySupported

theorem by_open {T : Type} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    {μ : ProbabilityMeasure T} {ν : ℕ → ProbabilityMeasure T}
    (p : ∀ G, IsOpen G → (μ : Measure T) G ≤ liminf (fun n => (ν n : Measure T) G) atTop) :
    Tendsto ν atTop (𝓝 μ) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat
  intro G o
  have q : ENNReal.ofNNReal (liminf (fun n => ν n G) atTop) =
      liminf (ENNReal.ofNNReal ∘ fun n => ν n G) atTop :=
    Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono (ν · G)
      ENNReal.continuous_coe.continuousAt
      (IsBoundedUnder.isCoboundedUnder_ge ⟨1,by simp⟩) ⟨0,by simp⟩
  apply ENNReal.coe_le_coe.mp
  rw [q]
  simpa only [Function.comp_def,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
    (show (μ : Measure T) G ≤ liminf (fun n => (ν n : Measure T) G) atTop from p G o)

variable {T S : Type} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [PseudoMetrizableSpace S]

theorem return_law {j : T → S} (e : IsEmbedding j) {r : S → T} (m : Measurable r)
    {μ : ProbabilityMeasure S} {ν : ℕ → ProbabilityMeasure T}
    (t : Tendsto (fun n => (ν n).map (f := j) e.continuous.measurable.aemeasurable) atTop (𝓝 μ))
    (p : ∀ᵐ x ∂(μ : Measure S), j (r x) = x) :
    Tendsto ν atTop (𝓝 (μ.map m.aemeasurable)) := by
  apply by_open
  intro G o
  obtain ⟨H,u,rfl⟩ := e.isInducing.isOpen_iff.mp o
  have w := ProbabilityMeasure.le_liminf_measure_open_of_tendsto t u
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_apply e.continuous.measurable
    u.measurableSet] at w
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply m o.measurableSet]
  apply le_trans _ w
  apply measure_mono_ae
  filter_upwards [p] with x h
  change j (r x) ∈ H → x ∈ H
  rw [h]
  exact id

variable {V : Type}
def embed (x : V → ℝ) : V → EReal := fun i => x i
def project (x : V → EReal) : V → ℝ := fun i => (x i).toReal

theorem embed_ok : IsEmbedding (embed (V := V)) :=
  IsEmbedding.piMap (f := fun _ => Real.toEReal) fun _ => EReal.isEmbedding_coe

theorem project_meas : Measurable (project (V := V)) :=
  measurable_pi_lambda _ fun _ => measurable_ereal_toReal.comp (measurable_pi_apply _)

end GaussianWave.CompactLaw

end

/-!
# Sequential compactness under separate coordinate second moment bounds
-/

noncomputable section
namespace GaussianWave.CompactLaw
open Filter Topology MeasureTheory TopologicalSpace Set
open scoped Classical CompactlySupported

variable {V : Type} [Countable V]

def away (i : V) (M : ℝ) : Set (V → EReal) :=
  {z | z i < ((-M:ℝ) : EReal) ∨ (M : EReal) < z i}

omit [Countable V] in
theorem away_open (i : V) (M : ℝ) : IsOpen (away i M) :=
  (isOpen_lt (continuous_apply i) continuous_const).union
    (isOpen_lt continuous_const (continuous_apply i))

def push (μ : ProbabilityMeasure (V → ℝ)) :=
  μ.map (f := embed) embed_ok.continuous.measurable.aemeasurable

theorem tail (μ : ProbabilityMeasure (V → ℝ)) (i : V) {C M : ℝ} (a : 0 < M)
    (p : MemLp (fun z => z i) 2 (μ : Measure (V → ℝ)))
    (b : (∫ z, z i^2 ∂(μ : Measure (V → ℝ))) ≤ C) :
    (push μ : Measure (V → EReal)) (away i M) ≤ ENNReal.ofReal (C / M^2) := by
  have t := (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ => sq_nonneg _) p.integrable_sq (M^2)).trans b
  rw [push,ProbabilityMeasure.toMeasure_map,Measure.map_apply
    embed_ok.continuous.measurable (away_open i M).measurableSet]
  refine le_trans (measure_mono (t := {z : V → ℝ | M^2 ≤ z i^2}) ?_) ?_
  · intro z h
    change ((z i : ℝ) : EReal) < ((-M:ℝ) : EReal) ∨ (M : EReal) < ((z i : ℝ) : EReal) at h
    simp only [EReal.coe_lt_coe_iff] at h
    change M^2 ≤ z i ^ 2
    rcases h with h|h <;> nlinarith
  · have u := (le_div_iff₀ (sq_pos_of_pos a)).mpr ((mul_comm _ _).le.trans t)
    have q := ENNReal.ofReal_le_ofReal u
    rwa [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at q

theorem finite_coordinate {μ : ProbabilityMeasure (V → EReal)}
    {ν : ℕ → ProbabilityMeasure (V → ℝ)}
    (t : Tendsto (fun n => push (ν n)) atTop (𝓝 μ))
    (i : V) {C : ℝ} (p : ∀ n, MemLp (fun z => z i) 2 (ν n : Measure (V → ℝ)))
    (b : ∀ n, (∫ z, z i^2 ∂(ν n : Measure (V → ℝ))) ≤ C) :
    ∀ᵐ z ∂(μ : Measure (V → EReal)), (embed (project z)) i = z i := by
  let F := {z : V → EReal | z i = ⊤ ∨ z i = ⊥}
  have q (M : ℝ) (a : 0 < M) :
      (μ : Measure (V → EReal)) F ≤ ENNReal.ofReal (C/M^2) := by
    have e : F ⊆ away i M := by
      intro z h
      rcases h with u|u
      · exact Or.inr (by rw [u]; exact EReal.coe_lt_top _)
      exact Or.inl (by rw [u]; exact EReal.bot_lt_coe _)
    refine (measure_mono e).trans
      ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto t (away_open i M)).trans ?_)
    exact liminf_le_of_frequently_le (Eventually.of_forall fun n => tail _ i a (p n) (b n)).frequently
  have r : Tendsto (fun m : ℕ => ENNReal.ofReal (C / (Quant.step m)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,ENNReal.ofReal_zero]
      using (ENNReal.continuous_ofReal.tendsto _).comp ((Quant.fine.pow 2).const_mul C)
  have z := le_of_tendsto_of_tendsto tendsto_const_nhds r (.of_forall fun m => q _ (Quant.step_pos m))
  have v : ∀ᵐ y ∂(μ : Measure (V → EReal)), y ∉ F :=
    ae_iff.mpr (by simpa only [not_not] using le_bot_iff.mp z)
  filter_upwards [v] with y u
  exact EReal.coe_toReal (fun e => u (.inl e)) (fun e => u (.inr e))

theorem extract (ν : ℕ → ProbabilityMeasure (V → ℝ)) (C : V → ℝ)
    (p : ∀ n i, MemLp (fun z => z i) 2 (ν n : Measure (V → ℝ)))
    (b : ∀ n i, (∫ z, z i^2 ∂(ν n : Measure (V → ℝ))) ≤ C i) :
    ∃ (μ : ProbabilityMeasure (V → ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (ν ∘ φ) atTop (𝓝 μ) := by
  obtain ⟨μ,_,φ,h,t⟩ := compact_prob.tendsto_subseq
    (x := fun n => push (ν n)) (fun _ => Set.mem_univ _)
  have v (i) := finite_coordinate (ν := ν ∘ φ) t i (fun n => p (φ n) i) (fun n => b (φ n) i)
  exact ⟨μ.map project_meas.aemeasurable,φ,h,return_law embed_ok project_meas t
    ((ae_all_iff.mpr v).mono fun _ w => funext w)⟩

end GaussianWave.CompactLaw

end

/-!
# Compactness and invariance of bounded families of laws
-/

noncomputable section
namespace GaussianWave.CompactLaw
open Filter Topology MeasureTheory TopologicalSpace Set
open scoped Classical CompactlySupported

variable {V : Type} [Countable V] {C : V → ℝ}

def Family (C : V → ℝ) : Set (ProbabilityMeasure (V → ℝ)) :=
  {μ | ∀ i, MemLp (fun z => z i) 2 (μ : Measure (V → ℝ)) ∧
    (∫ z, z i ^ 2 ∂(μ : Measure (V → ℝ))) ≤ C i}

theorem family_limit {ν : ℕ → ProbabilityMeasure (V → ℝ)} {μ : ProbabilityMeasure (V → ℝ)}
    (h : ∀ n, ν n ∈ Family C) (t : Tendsto ν atTop (𝓝 μ)) : μ ∈ Family C := by
  intro i
  have b (k : ℕ) : (∫ z, min (z i ^ 2) (k:ℝ) ∂(μ : Measure (V → ℝ))) ≤ C i := by
    let g (z : V → ℝ) := min (z i ^ 2) (k:ℝ)
    have a (z) : 0 ≤ g z := by unfold g; positivity
    have d (z) : g z ≤ (k:ℝ) := min_le_right _ _
    let F := BoundedContinuousFunction.mkOfBound
      (⟨g,by unfold g; fun_prop⟩ : C(V → ℝ,ℝ)) k (by
        intro x y
        change dist (g x) (g y) ≤ k
        rw [Real.dist_eq,abs_le]
        constructor <;> linarith [d x,d y,a x,a y])
    refine le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp t F) ?_
    filter_upwards with n
    refine le_trans ?_ (h n i).2
    exact integral_mono_of_nonneg (.of_forall a) (h n i).1.integrable_sq
      (.of_forall fun _ => min_le_left _ _)
  obtain ⟨p,v⟩ := truncate_limit (measurable_pi_apply _) b
  exact ⟨p,le_of_tendsto v (.of_forall b)⟩

theorem compact_family (C : V → ℝ) : IsCompact (Family C) := by
  letI := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (V → ℝ))
  apply IsSeqCompact.isCompact
  intro ν h
  obtain ⟨μ,φ,p,t⟩ := extract ν C (fun n i => (h n i).1) (fun n i => (h n i).2)
  exact ⟨μ,family_limit (ν := ν ∘ φ) (fun n => h (φ n)) t,φ,p,t⟩

def fix (u : V → V) : Set (ProbabilityMeasure (V → ℝ)) :=
  {μ | (μ : Measure _).map (restrictLabels u) = (μ : Measure _)}

theorem fixed_closed (u : V → V) : IsClosed (fix u) := by
  have v : Continuous (restrictLabels u) := continuous_pi fun _ => continuous_apply _
  have e : fix u = {μ : ProbabilityMeasure (V → ℝ) |
      μ.map v.measurable.aemeasurable = μ} := by
    ext μ
    exact ⟨fun q => Subtype.ext q,fun q => congrArg Subtype.val q⟩
  rw [e]
  exact isClosed_eq (ProbabilityMeasure.continuous_map v) continuous_id

end GaussianWave.CompactLaw

end

/-!
# Compactness of the empirical profiles from invariant realizations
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

open MeasureTheory CompactLaw Set

def Realizes : Prop :=
  ∀ (P : B.Parts) (g : Shuffle P.color) (f : P.Site → ℝ), P.Normal f →
    ∃ X : Process D, P.empirical D E g f = profile D E X

def momentCap (x : V) := 1 / B.w (D.ty x)

theorem cap_of_empirical {g : Shuffle P.color} {f : P.Site → ℝ} (m : P.Normal f)
    {X : Process D} (h : P.empirical D E g f = profile D E X) :
    (⟨X.μ,X.prob⟩ : ProbabilityMeasure (V → ℝ)) ∈ Family (momentCap D) := by
  have t : Tendsto (fun _ : ℕ => P.empirical D E g f) atTop (𝓝 (profile D E X)) :=
    h ▸ tendsto_const_nhds
  have q := square_limit D E (Z := fun _ => P) (g := fun _ => g) (f := fun _ => f)
    t (fun _ => m)
  intro x
  refine ⟨q.1 x,?_⟩
  change (∫ z, z x ^ 2 ∂X.μ) ≤ 1 / B.w (D.ty x)
  have e : (∫ z, z x ^ 2 ∂X.μ) = ∫ z, z (D.root E (D.ty x)) ^ 2 ∂X.μ := by
    have v := congrArg (fun μ : Measure (Labels (B.deg (D.ty x))) =>
      ∫ z, z none ^ 2 ∂μ) (X.same_star (x := x) rfl (D.root_type E (D.ty x)))
    dsimp only [Process.starLaw] at v
    rw [integral_map (measurable_restrictLabels _).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_map (measurable_restrictLabels _).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))] at v
    exact v
  rw [e,le_div_iff₀ (B.positive _),mul_comm]
  exact le_trans (Finset.single_le_sum (f := fun i => B.w i *
    (∫ z, z (D.root E i)^2 ∂X.μ)) (fun i _ => mul_nonneg (B.positive i).le
      (integral_nonneg fun _ => sq_nonneg _)) (Finset.mem_univ (D.ty x))) q.2

def compactSet := Family (momentCap D) ∩
  (⋂ e : D.graph ≃g D.graph, ⋂ _ : D.Preserves e, CompactLaw.fix e)

theorem compact_set [Countable V] : IsCompact (compactSet D) := by
  exact (compact_family _).inter_right
    (isClosed_iInter fun e => isClosed_iInter fun _ => fixed_closed _)

def projectBalls (μ : ProbabilityMeasure (V → ℝ)) : Profiles D E :=
  fun k i => μ.map (measurable_restrictLabels (orderOfSet (region D E k i))).aemeasurable

theorem project_continuous [Countable V] : Continuous (projectBalls D E) := by
  exact continuous_pi fun k => continuous_pi fun i => ProbabilityMeasure.continuous_map
    (show Continuous (restrictLabels (orderOfSet (region D E k i))) from
      continuous_pi fun _ => continuous_apply _)

theorem project_profile (X : Process D) :
    projectBalls D E ⟨X.μ,X.prob⟩ = profile D E X := by
  funext k i
  exact Subtype.ext (reg_eq X (region D E k i)).symm

theorem compact_profiles (r : Realizes D E) : ProfilesCompact D E := by
  haveI := D.countable
  refine ⟨_,(compact_set D).image (project_continuous D E),?_,?_⟩
  · intro P g f m
    obtain ⟨X,h⟩ := r P g f m
    exact ⟨⟨X.μ,X.prob⟩,⟨cap_of_empirical D E P m h,
      mem_iInter₂.mpr fun e p => X.invariant e p⟩,(project_profile D E X).trans h.symm⟩
  rintro _ ⟨μ,h,rfl⟩
  let X : Process D := ⟨μ.val,μ.property,fun e p => mem_iInter₂.mp h.2 e p⟩
  exact ⟨X,(project_profile D E X).symm⟩

end Types.Parts
end GaussianWave

end

/-!
# Density under the realization and boundary continuity inputs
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

variable (Λ : Set ℝ) (Z : ℕ → B.Parts)
    (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (c : Realizes D E)
    (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (w : WaveContinuity D E Λ)

include grow c k r w in
theorem almost_all_of_realizes (j : ℕ) {ε δ : ℝ} (a : 0 < ε) (p : 0 < δ) :
    Tendsto (fun n => (lawOfGraphs Z n).prob (fun g => ∃ b : (Z n).Modes g,
      δ < ((Finset.univ.filter (fun i => b.energy i ∈ Λ ∧
        ε < Xi D E j (b.energy i) ((Z n).modeLaw D E g b i))).card : ℝ) / (Z n).N))
      atTop (𝓝 0) :=
  almost_all_conditional D E Λ Z grow (compact_profiles D E c) (support_upgrade D E Z grow)
    k r w j a p

include grow c k r w in
theorem one_scale_of_realizes (i : ℕ) {ε δ : ℝ} (a : 0 < ε) (p : 0 < δ) :
    Tendsto (fun n => (lawOfGraphs Z n).prob (fun g => ∃ b : (Z n).Modes g,
      δ < (Z n).defect D E Λ (scaledAt D E (Z n).N i ε) g b)) atTop (𝓝 0) :=
  one_scale_conditional D E Λ Z grow (compact_profiles D E c) (support_upgrade D E Z grow)
    k r w i a p

end Types.Parts
end GaussianWave

end
