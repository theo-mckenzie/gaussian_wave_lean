import GaussianWave.BranchRegressions
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Actual Gaussian heating, compatibility and cancellation

Coordinates are standardized once, so the heat is ordinary convolution.
We use the unrescaled star at time t with covariance (1+t)I.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

variable {d : ℕ} {μ ν γ : Measure (Vec d)}

def hotLaw {E : Type*} [MeasurableSpace E] [AddMonoid E] [SMul ℝ E]
    (μ γ : Measure E) (t : ℝ) : Measure E :=
  μ ∗ γ.map (fun x => Real.sqrt t • x)

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [MeasurableAdd₂ F] {ρ η : Measure E}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]

instance hotLaw_prob (t : ℝ) : IsProbabilityMeasure (hotLaw ρ η t) := by
  haveI : IsProbabilityMeasure (η.map (fun x => Real.sqrt t • x)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  unfold hotLaw
  infer_instance

theorem hotLaw_map (L : E →L[ℝ] F) (t : ℝ) :
    (hotLaw ρ η t).map L = hotLaw (ρ.map L) (η.map L) t := by
  unfold hotLaw
  rw [Measure.map_conv_continuousLinearMap,
    Measure.map_map L.measurable (by fun_prop), Measure.map_map (by fun_prop) L.measurable]
  simp only [Function.comp_def, map_smul]

end

def labelL (v : Vec d) : Vec d →L[ℝ] ℝ where
  toFun := label v
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _
  cont := continuous_label v

def pairL (a b : Vec d) : Vec d →L[ℝ] ℝ × ℝ := (labelL a).prod (labelL b)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]

theorem hotLaw_label (hγ : Spherical γ 1) (t : ℝ) (v : Vec d) :
    (hotLaw μ γ t).map (label v) =
      μ.map (label v) ∗ gaussianReal 0 (scaledVar (Real.sqrt t) (spread 1 v)) := by
  have h := hotLaw_map (ρ := μ) (η := γ) (labelL v) t
  change _ = hotLaw (μ.map (label v)) (γ.map (label v)) t at h
  refine h.trans ?_
  rw [hγ v, hotLaw]
  simp only [smul_eq_mul, gaussianReal_map_const_mul, mul_zero]
  rfl

def hotScale (t : ℝ) := 1 + scaledVar (Real.sqrt t) 1

theorem hotScale_val {t : ℝ} (ht : 0 ≤ t) : (hotScale t : ℝ) = 1+t := by
  simp [hotScale, Real.sq_sqrt ht]

theorem hot_wave (hγ : Spherical γ 1) (t : ℝ) : Spherical (hotLaw γ γ t) (hotScale t) := by
  intro v
  rw [hotLaw_label hγ, hγ v, gaussianReal_conv_gaussianReal, zero_add]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_add, spread_val, scaledVar_val, hotScale, NNReal.coe_one]
  ring

theorem hot_cancel (hγ : Spherical γ 1) {t : ℝ} (h : hotLaw μ γ t = hotLaw ν γ t) :
    μ = ν := by
  apply ext_labels
  intro v
  have he := congrArg (fun P : Measure (Vec d) => P.map (label v)) h
  dsimp only at he
  rw [hotLaw_label hγ, hotLaw_label hγ] at he
  apply Measure.ext_of_charFun
  funext s
  have e := congrArg (fun P : Measure ℝ => charFun P s) he
  dsimp only at e
  rw [charFun_conv, charFun_conv] at e
  exact mul_right_cancel₀ (char_gaussian_ne _ _) e

theorem hot_of_spherical (hγ : Spherical γ 1) {t : ℝ}
    (h : Spherical (hotLaw μ γ t) (hotScale t)) : μ = γ :=
  hot_cancel hγ (ext_labels fun v => (h v).trans (hot_wave hγ t v).symm)

namespace StarLaws
variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}

def heat (P W : StarLaws G) (t : ℝ) : StarLaws G where
  μ a := hotLaw (P.μ a) (W.μ a) t
  prob _ := inferInstance
  agree a i b j hi hj := by
    let L := pairL (G.star a).a ((G.star a).b i)
    let M := pairL ((G.star b).b j) (G.star b).a
    refine ⟨L.measurable.aemeasurable, M.measurable.aemeasurable, ?_⟩
    change (hotLaw _ _ _).map L = (hotLaw _ _ _).map M
    rw [hotLaw_map, hotLaw_map]
    exact congrArg₂ (fun ρ η => hotLaw ρ η t) (P.agree a i b j hi hj).map_eq
      (W.agree a i b j hi hj).map_eq

end StarLaws
end GaussianWave

end

/-!
# Mean and second moments along Gaussian heat
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

theorem conv_moments {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (b : ℝ≥0)
    (h : MemLp id 2 ρ) (h₀ : ∫ x : ℝ, x ∂ρ = 0) :
    MemLp id 2 (ρ ∗ gaussianReal 0 b) ∧ (∫ x : ℝ, x ∂ρ ∗ gaussianReal 0 b) = 0 ∧
    Var[id; ρ ∗ gaussianReal 0 b] = Var[id; ρ] + (b : ℝ) := by
  let ν := gaussianReal 0 b
  have L : IdentDistrib Prod.fst id (ρ.prod ν) ρ :=
    ⟨measurable_fst.aemeasurable, measurable_id.aemeasurable,
      by rw [Measure.map_id, measurePreserving_fst.map_eq]⟩
  have R : IdentDistrib Prod.snd id (ρ.prod ν) ν :=
    ⟨measurable_snd.aemeasurable, measurable_id.aemeasurable,
      by rw [Measure.map_id, measurePreserving_snd.map_eq]⟩
  have hL := L.symm.memLp_snd h
  have hR := R.symm.memLp_snd (memLp_id_gaussianReal' _ (by norm_num) : MemLp id 2 ν)
  have ind : IndepFun Prod.fst Prod.snd (ρ.prod ν) := indepFun_prod measurable_id measurable_id
  have S : IdentDistrib (Prod.fst + Prod.snd : ℝ × ℝ → ℝ) id (ρ.prod ν) (ρ ∗ ν) :=
    ⟨(measurable_fst.add measurable_snd).aemeasurable, measurable_id.aemeasurable,
      by rw [Measure.map_id]; rfl⟩
  refine ⟨S.memLp_snd (hL.add hR), ?_, ?_⟩
  · calc
      _ = _ := S.integral_eq.symm
      _ = 0 := by
        simp only [Pi.add_apply]
        rw [integral_add (hL.integrable (by norm_num)) (hR.integrable (by norm_num)),
          L.integral_eq, R.integral_eq]
        simpa [ν, integral_id_gaussianReal] using h₀
  · rw [S.variance_eq.symm, ind.variance_add hL hR, L.variance_eq, R.variance_eq,
      variance_id_gaussianReal]

variable {d : ℕ} {μ γ : Measure (Vec d)} {r : ℝ≥0}

/-- Moment matching in standardized coordinates. -/
structure Matched (μ : Measure (Vec d)) (r : ℝ≥0) : Prop where
  centered : Centered μ
  square : ∀ v, MemLp (label v) 2 μ
  var : ∀ v, Var[label v; μ] = (r : ℝ) * (v ⬝ᵥ v)

theorem matched_of_maps [IsFiniteMeasure μ]
    (h : ∀ v, MemLp id 2 (μ.map (label v)) ∧
      (∫ x : ℝ, x ∂μ.map (label v)) = 0 ∧
      Var[id; μ.map (label v)] = (r : ℝ) * (v ⬝ᵥ v)) :
    Matched μ r := by
  have h₂ (v) : MemLp (label v) 2 μ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      (continuous_label v).measurable.aemeasurable).mp (h v).1
  refine ⟨⟨fun v => (h₂ v).integrable (by norm_num), ?_⟩, h₂, ?_⟩
  · intro v
    have m := (h v).2.1
    rw [integral_map (f := fun x : ℝ => x) (continuous_label v).measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))] at m
    exact m
  · intro v
    rw [← variance_id_map (continuous_label v).measurable.aemeasurable]
    exact (h v).2.2

theorem Spherical.matched [IsFiniteMeasure μ] (H : Spherical μ r) : Matched μ r := by
  apply matched_of_maps
  intro v
  rw [H v, integral_id_gaussianReal, variance_id_gaussianReal, spread_val]
  exact ⟨memLp_id_gaussianReal' _ (by norm_num), rfl, rfl⟩

theorem Matched.identity (H : Matched μ 1) : IdentityCov μ := by
  intro v
  rw [H.var v, NNReal.coe_one, one_mul]

theorem Matched.hot [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (H : Matched μ 1) (W : Spherical γ 1) (t : ℝ) :
    Matched (hotLaw μ γ t) (hotScale t) := by
  apply matched_of_maps
  intro v
  have hm := (continuous_label v).measurable.aemeasurable (μ := μ)
  haveI := Measure.isProbabilityMeasure_map hm
  rw [hotLaw_label W]
  have h := conv_moments (ρ := μ.map (label v)) (scaledVar (Real.sqrt t) (spread 1 v))
    ((memLp_map_measure_iff continuous_id.aestronglyMeasurable hm).mpr (H.square v))
    (by rw [integral_map (f := fun x : ℝ => x) hm (Continuous.aestronglyMeasurable (by fun_prop))]; exact H.centered.mean v)
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2, variance_id_map hm, H.var, hotScale, NNReal.coe_add, scaledVar_val, spread_val,
    scaledVar_val, NNReal.coe_one]
  ring

end GaussianWave

end

/-!
# The star comparison in wave-standardized coordinates

The entropy functions below are functions of measures, including actual
edge projections. The same coordinate changes are used for both processes.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

variable {d m : ℕ} {μ γ : Measure (Vec d)}

def logDensity (μ : Measure (Vec d)) (x : Vec d) :=
  Real.log (μ.rnDeriv volume x).toReal

def FiniteEntropy (μ : Measure (Vec d)) :=
  μ ≪ volume ∧ Integrable (logDensity μ) μ

def entropy (μ : Measure (Vec d)) := -(∫ x, logDensity μ x ∂μ)

def hotEntropy (μ γ : Measure (Vec d)) (t : ℝ) := entropy (hotLaw μ γ t)

def information (μ : Measure (Vec d)) (s : Vec d → Vec d) := ∫ x, s x ⬝ᵥ s x ∂μ

def applyL (J : Matrix (Fin m) (Fin d) ℝ) : Vec d →L[ℝ] Vec m where
  toFun := J.mulVec
  map_add' _ _ := mulVec_add _ _ _
  map_smul' _ _ := mulVec_smul _ _ _
  cont := continuous_applyMatrix _

theorem hot_map_matrix [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (J : Matrix (Fin m) (Fin d) ℝ) (t : ℝ) :
    (hotLaw μ γ t).map J.mulVec = hotLaw (μ.map J.mulVec) (γ.map J.mulVec) t :=
  hotLaw_map (applyL J) t

theorem label_applyL (J : Matrix (Fin m) (Fin d) ℝ) (v : Vec m) :
    label v ∘ J.mulVec = label (Jᵀ *ᵥ v) := by
  funext x
  rw [Function.comp_apply, label, label, dotProduct_mulVec, ← mulVec_transpose]

theorem coisometry_sq {J : Matrix (Fin m) (Fin d) ℝ} (hJ : J * Jᵀ = 1) (v : Vec m) :
    (Jᵀ *ᵥ v) ⬝ᵥ (Jᵀ *ᵥ v) = v ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hJ, one_mulVec]

theorem Spherical.project {r : ℝ≥0} (H : Spherical γ r) {J : Matrix (Fin m) (Fin d) ℝ}
    (hJ : J * Jᵀ = 1) : Spherical (γ.map J.mulVec) r := by
  intro v
  rw [Measure.map_map (continuous_label v).measurable (continuous_applyMatrix _).measurable,
    label_applyL, H]
  congr 1
  exact NNReal.eq (by rw [spread_val, spread_val, coisometry_sq hJ])

theorem Matched.project {r : ℝ≥0} [IsProbabilityMeasure μ] (H : Matched μ r)
    {J : Matrix (Fin m) (Fin d) ℝ} (hJ : J * Jᵀ = 1) : Matched (μ.map J.mulVec) r := by
  apply matched_of_maps
  intro v
  rw [Measure.map_map (continuous_label v).measurable (continuous_applyMatrix _).measurable,
    label_applyL]
  have hm := (continuous_label (Jᵀ *ᵥ v)).measurable.aemeasurable (μ := μ)
  refine ⟨(memLp_map_measure_iff continuous_id.aestronglyMeasurable hm).mpr (H.square _), ?_, ?_⟩
  · rw [integral_map (f := fun x : ℝ => x) hm (Continuous.aestronglyMeasurable (by fun_prop))]
    exact H.centered.mean _
  · rw [variance_id_map hm, H.var, coisometry_sq hJ]

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}

theorem contrast_sub (s s' : T → ℝ) (e e' : (a : T) → Fin (B.deg a) → ℝ) :
    contrast B (fun a => s a - s' a) (fun a i => e a i - e' a i) =
    contrast B s e - contrast B s' e' := by
  unfold contrast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_sub_distrib]
  ring

namespace StarLaws

variable (P W : StarLaws G)

def edgeLaw (a : T) (i : Fin (B.deg a)) := (P.μ a).map ((G.star a).J i).mulVec

instance edgeLaw_prob (a : T) (i : Fin (B.deg a)) : IsProbabilityMeasure (P.edgeLaw a i) :=
  Measure.isProbabilityMeasure_map (continuous_applyMatrix _).measurable.aemeasurable

theorem heat_edge (a : T) (i : Fin (B.deg a)) (t : ℝ) :
    (P.heat W t).edgeLaw a i = hotLaw (P.edgeLaw a i) (W.edgeLaw a i) t :=
  hot_map_matrix _ _

def delta := contrast B (fun a => entropy (P.μ a)) (fun a i => entropy (P.edgeLaw a i))

theorem delta_eq (h : ∀ a, P.μ a = W.μ a) : P.delta = W.delta := by
  unfold delta edgeLaw
  simp_rw [h]

/-- Arbitrary fixed Jacobian corrections cancel in the difference. -/
def corrected (s : T → ℝ) (e : (a : T) → Fin (B.deg a) → ℝ) :=
  contrast B (fun a => entropy (P.μ a) + s a) (fun a i => entropy (P.edgeLaw a i) + e a i)

theorem corrected_diff (s : T → ℝ) (e : (a : T) → Fin (B.deg a) → ℝ) :
    P.corrected s e - W.corrected s e = P.delta - W.delta := by
  unfold corrected delta
  rw [← contrast_sub, ← contrast_sub]
  simp only [add_sub_add_right_eq_sub]

end StarLaws
end GaussianWave

end

/-!
# Conditional form of the star entropy theorem

This module identifies precisely where the regional analytic inputs enter.
No equality characterization, global comparison or limit of the averaged
contrast is part of these inputs.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

variable {d : ℕ}

theorem DeBruijn.congr_pos {H I I' : ℝ → ℝ} (h : DeBruijn H I)
    (e : ∀ t, 0 < t → I t = I' t) : DeBruijn H I' := by
  intro a b ha hab
  obtain ⟨hi, he⟩ := h a b ha hab
  have c : I =ᵐ[volume.restrict (Ioc a b)] I' :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => e t (ha.trans ht.1)
  exact ⟨hi.integrable.congr c, he.trans (integral_congr_ae c)⟩

/-- The regional (not averaged) endpoint inequalities and entropy identity.
The covariance at time zero in these coordinates is the identity. -/
structure Regional (μ γ : Measure (Vec d)) (s : ℝ → Vec d → Vec d) : Prop where
  density : ∀ t, 0 < t → ∃ f, PositiveDensity (hotLaw μ γ t) f (s t) ∧ SmoothLog f
  db : DeBruijn (hotEntropy μ γ) (fun t => information (hotLaw μ γ t) (s t))
  hot : HotBounds d (hotEntropy μ γ) 1
  cold : ColdBounds d (hotEntropy μ γ) (entropy γ - entropy μ)

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}
    {P W : StarLaws G} {l : ℝ}

/-- A family of conditional scores for the actual heat. Only positive
times are used. The regional laws here are determined by P and W. -/
structure HeatRun (P W : StarLaws G) where
  F : ℝ → Snapshot G
  law : ∀ t, 0 < t → ∀ a, ((F t).f a).μ = (P.heat W t).μ a
  star : ∀ a, Regional (P.μ a) (W.μ a) (fun t => ((F t).f a).score)
  edge : ∀ a i, Regional (P.edgeLaw a i) (W.edgeLaw a i) (fun t => ((F t).f a).edge i)

namespace HeatRun
variable (A : HeatRun P W)

theorem edge_law {t : ℝ} (ht : 0 < t) (a : T) (i : Fin (B.deg a)) :
    (((A.F t).f a).μ.map ((G.star a).J i).mulVec) =
      hotLaw (P.edgeLaw a i) (W.edgeLaw a i) t := by
  rw [A.law t ht]
  exact P.heat_edge W _ _ _

def densities (t : ℝ) (ht : 0 < t) : Densities (A.F t) where
  star a := ((A.star a).density t ht).choose
  edge a i := ((A.edge a i).density t ht).choose
  star_spec a := by
    rw [A.law t ht]
    exact ((A.star a).density t ht).choose_spec.1
  edge_spec a i := by
    rw [A.edge_law ht]
    exact ((A.edge a i).density t ht).choose_spec.1

theorem edge_info {t : ℝ} (ht : 0 < t) (a : T) (i : Fin (B.deg a)) :
    information (hotLaw (P.edgeLaw a i) (W.edgeLaw a i) t) (((A.F t).f a).edge i) =
      ((A.F t).f a).edgeInfo i := by
  have hc := ((A.densities t ht).edge_spec a i).continuous_score
  rw [← A.edge_law ht, information, integral_map
    (continuous_applyMatrix _).measurable.aemeasurable]
  · rfl
  · apply Continuous.aestronglyMeasurable
    unfold dotProduct
    fun_prop

def heat : Heat G where
  atTime := A.F
  starH a := hotEntropy (P.μ a) (W.μ a)
  edgeH a i := hotEntropy (P.edgeLaw a i) (W.edgeLaw a i)
  star_db a := (A.star a).db.congr_pos (fun t ht => by
    rw [Scores.starInfo, A.law t ht]; rfl)
  edge_db a i := (A.edge a i).db.congr_pos (fun _ ht => A.edge_info ht a i)

theorem gap_eq (t : ℝ) : A.heat.gap t = (P.heat W t).delta := by
  unfold Heat.gap StarLaws.delta
  simp_rw [StarLaws.heat_edge]
  rfl

theorem high : Tendsto A.heat.gap atTop (𝓝 0) :=
  A.heat.at_infinity (fun a => ⟨1, (A.star a).hot⟩) (fun a i => ⟨1, (A.edge a i).hot⟩)

theorem low : Tendsto A.heat.gap (𝓝[>] 0) (𝓝 (P.delta - W.delta)) := by
  have h := A.heat.at_zero (s := fun a => entropy (W.μ a) - entropy (P.μ a))
    (e := fun a i => entropy (W.edgeLaw a i) - entropy (P.edgeLaw a i))
    (fun a => (A.star a).cold) (fun a i => (A.edge a i).cold)
  simp only [neg_sub, contrast_sub] at h
  exact h

include A in
theorem upper : P.delta ≤ W.delta := sub_nonpos.mp (A.heat.upper_bound A.high A.low)

theorem smooth_at {t : ℝ} (ht : 0 < t) (hz : (A.F t).fisher = 0)
    (M : ∀ a, Matched (P.μ a) 1) (N : ∀ a, Spherical (W.μ a) 1) :
    (P.heat W t).Smooth := by
  have K (a) : Matched ((P.heat W t).μ a) (hotScale t) := (M a).hot (N a) t
  refine ⟨fun a => (K a).centered, fun a => (K a).square, ?_⟩
  intro a _
  let D := A.densities t ht
  refine ⟨D.star a, ((A.F t).f a).score, ?_, ((A.star a).density t ht).choose_spec.2,
    fun i => ⟨_, D.planes_of_zero hz a i⟩⟩
  rw [← A.law t ht]
  exact D.star_spec a

include A in
theorem equality (E : Expanding B) (R : G.Regular l)
    (M : ∀ a, Matched (P.μ a) 1) (N : ∀ a, Spherical (W.μ a) 1)
    (h : P.delta = W.delta) : ∀ a, P.μ a = W.μ a := by
  have h₀ := A.low
  rw [h, sub_self] at h₀
  have sat {t : ℝ} (ht : 0 < t) := A.heat.saturated A.high h₀ ht
  obtain ⟨t, ht, hz⟩ := A.heat.global_db.common_time
    (fun t => (A.F t).fisher_nonneg) (show (0:ℝ) < 1 by norm_num)
    (show (1:ℝ) < 2 by norm_num)
    ((sat (by norm_num)).trans (sat (by norm_num)).symm)
  have HS := A.smooth_at (lt_trans zero_lt_one ht.1) hz M N
  have hs := (P.heat W t).gaussian_stars_scaled (κ := hotScale t) E R HS
    (fun a => ((M a).hot (N a) t).var)
  exact fun a => hot_of_spherical (N a) (t := t) (hs a)

include A in
/-- Conditional comparison, with equality only at the level of star laws. -/
theorem star_comparison (E : Expanding B) (R : G.Regular l)
    (M : ∀ a, Matched (P.μ a) 1) (N : ∀ a, Spherical (W.μ a) 1) :
    P.delta ≤ W.delta ∧ (P.delta = W.delta ↔ ∀ a, P.μ a = W.μ a) :=
  ⟨A.upper, A.equality E R M N, P.delta_eq W⟩

end HeatRun
end GaussianWave

end

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

/-!
# Differentiate the mass of any translated Borel set

The first derivative need only be integrable. Translation acts continuously
on L¹. Fubini and the fundamental theorem of calculus thus give a derivative
for the mass even when the set is unbounded and has rough boundary.
-/

namespace GaussianWave
variable {d : ℕ} {f g : Vec d → ℝ}

theorem continuous_shift (hg : Integrable g) (v : Vec d) (A : Set (Vec d)) :
    Continuous (fun t : ℝ => ∫ z in A, g (z + t • v)) := by
  let τ : C(ℝ, C(Vec d, Vec d)) :=
    (⟨fun p => p.2 + p.1 • v, by fun_prop⟩ : C(ℝ × Vec d, Vec d)).curry
  have hp (t : ℝ) : MeasurePreserving (τ t) volume volume :=
    measurePreserving_add_right volume (t • v)
  have h := (continuous_const (y := hg.toL1 g)).compMeasurePreservingLp
    τ.continuous hp ENNReal.one_ne_top
  refine ((continuous_setIntegral A).comp h).congr ?_
  intro t
  exact integral_congr_ae (ae_restrict_of_ae ((Lp.coeFn_compMeasurePreserving _ (hp t)).trans
    ((hp t).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toL1)))

theorem integrable_shift (cg : Continuous g) (hg : Integrable g) (v : Vec d)
    (A : Set (Vec d)) (a b : ℝ) :
    Integrable (Function.uncurry fun t : ℝ => fun z => g (z + t • v))
      ((volume.restrict (Ioc a b)).prod (volume.restrict A)) := by
  rw [show (volume.restrict (Ioc a b)).prod (volume.restrict A) =
      ((volume.restrict (Ioc a b)).prod volume).restrict (univ ×ˢ A) by
    rw [← Measure.prod_restrict, Measure.restrict_univ]]
  apply Integrable.integrableOn
  refine (integrable_prod_iff (Continuous.aestronglyMeasurable (by
    unfold Function.uncurry; fun_prop))).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall (fun t => (measurePreserving_add_right volume (t • v)).integrable_comp_of_integrable hg)
  · change Integrable (fun t : ℝ => ∫ x, ‖g (x + t • v)‖) _
    have H (t : ℝ) : (∫ x, ‖g (x + t • v)‖) = ∫ x, ‖g x‖ :=
      integral_add_right_eq_self (fun x => ‖g x‖) (t • v)
    simp_rw [H]
    exact integrable_const _

theorem shift_integral (cg : Continuous g) (hg : Integrable g) (v : Vec d)
    (A : Set (Vec d)) (a b : ℝ) :
    (∫ t in a..b, ∫ z in A, g (z + t • v)) = ∫ z in A, ∫ t in a..b, g (z + t • v) := by
  have hab := integrable_shift cg hg v A a b
  have hba := integrable_shift cg hg v A b a
  unfold intervalIntegral
  rw [integral_integral_swap hab, integral_integral_swap hba]
  exact (integral_sub hab.integral_prod_right hba.integral_prod_right).symm

theorem shift_derivative (hf : Integrable f) (cg : Continuous g) (hg : Integrable g)
    (v : Vec d) (hd : ∀ z, ∀ t : ℝ, HasDerivAt (fun r : ℝ => f (z+r • v)) (g (z+t • v)) t)
    (A : Set (Vec d)) :
    HasDerivAt (fun t : ℝ => ∫ z in A, f (z + t • v)) (∫ z in A, g z) 0 := by
  have hc := continuous_shift hg v A
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  simp only [zero_smul, add_zero] at h
  have eq : (fun t : ℝ => ∫ z in A, f (z + t • v)) =
      fun t : ℝ => (∫ r in (0:ℝ)..t, ∫ z in A, g (z + r • v)) + ∫ z in A, f z := by
    funext t
    have e (z) : (∫ r in (0:ℝ)..t, g (z + r • v)) = f (z+t • v) - f z := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := t) (fun r _ => hd z r)
        ((show Continuous fun r : ℝ => g (z + r • v) by fun_prop).intervalIntegrable _ _)
    have h1 : Integrable (fun z => f (z + t • v)) :=
      (measurePreserving_add_right _ _).integrable_comp_of_integrable hf
    rw [shift_integral cg hg]
    simp_rw [e]
    rw [integral_sub h1.integrableOn hf.integrableOn, sub_add_cancel]
  rw [eq]
  exact h.add_const _

variable {s : Vec d → Vec d} {μ : Measure (Vec d)}

namespace PositiveDensity
variable (D : PositiveDensity μ f s)
include D

theorem integrable_iff (g : Vec d → ℝ) :
    Integrable g μ ↔ Integrable (fun x => f x * g x) := by
  rw [D.law, integrable_withDensity_iff_integrable_smul'
    D.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (D.positive _).le, smul_eq_mul]

theorem integrable [IsFiniteMeasure μ] : Integrable f := by
  simpa using (D.integrable_iff (fun _ => 1)).mp (integrable_const _)

theorem line_density (z v : Vec d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (z+r • v)) (f (z+t • v) * (s (z+t • v) ⬝ᵥ v)) t := by
  simpa only [Real.exp_log (D.positive _)] using (D.line z v t).exp

theorem integrate_set (g : Vec d → ℝ) {A : Set (Vec d)} (hA : MeasurableSet A) :
    (∫ x in A, g x ∂μ) = ∫ x in A, f x * g x := by
  rw [← integral_indicator hA, D.integrate, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ A <;> simp [h]

theorem test_derivative [IsProbabilityMeasure μ] {v : Vec d}
    (hi : Integrable (fun z => s z ⬝ᵥ v) μ) {A : Set (Vec d)} (hA : MeasurableSet A) :
    HasDerivAt (fun t : ℝ => ∫ z, A.indicator (fun _ => (1:ℝ)) (z - t • v) ∂μ)
      (∫ z in A, s z ⬝ᵥ v ∂μ) 0 := by
  have e : (fun t : ℝ => ∫ z, A.indicator (fun _ => (1:ℝ)) (z - t • v) ∂μ) =
      (fun t : ℝ => ∫ z in A, f (z + t • v)) := by
    funext t
    rw [D.integrate, ← integral_add_right_eq_self _ (t • v), ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ A <;> simp [h]
  rw [e, D.integrate_set _ hA]
  apply shift_derivative D.integrable _ ((D.integrable_iff _).mp hi) v
    (fun z t => D.line_density z v t)
  have hc := D.continuous_score
  have hf := D.continuous
  unfold dotProduct
  fun_prop

end PositiveDensity
end GaussianWave

end

/-!
# Conditional scores under any coisometry

No score identity, product decomposition, or symmetry is assumed. We
compare the derivatives of the same translated event in the two spaces.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set

section
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Y}
  {ι : Type*} {u : Ω → ι → ℝ} {v : Y → ι → ℝ}

theorem projected_of_integrals (hX : Measurable X)
    (hu : ∀ i, Integrable (fun z => u z i) μ)
    (hv : ∀ i, Integrable (fun z => v z i) (μ.map X))
    (hm : ∀ i, Measurable (fun z => v z i))
    (he : ∀ i, ∀ A : Set Y, MeasurableSet A →
      (∫ z in X ⁻¹' A, u z i ∂μ) = ∫ y in A, v y i ∂μ.map X) :
    Projected μ (MeasurableSpace.comap X inferInstance) u (v ∘ X) := by
  have h := measurable_iff_comap_le.mp hX
  refine ⟨h, fun i => EventuallyEq.symm ?_⟩
  apply ae_eq_condExp_of_forall_setIntegral_eq h (hu i)
  · intro A _ _
    exact ((hv i).comp_measurable hX).integrableOn
  · rintro _ ⟨A, hA, rfl⟩ _
    rw [he i A hA, setIntegral_map hA (hm i).aestronglyMeasurable hX.aemeasurable]
    rfl
  · exact ((hm i).comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

end

variable {d m : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
    {f : Vec d → ℝ} {s : Vec d → Vec d}
    {J : Matrix (Fin m) (Fin d) ℝ} {g : Vec m → ℝ} {r : Vec m → Vec m}

theorem score_mul_adjoint (J : Matrix (Fin m) (Fin d) ℝ) (x : Vec d) (i : Fin m) :
    x ⬝ᵥ (Jᵀ *ᵥ Pi.single i 1) = (J *ᵥ x) i := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_single, mul_one]

theorem PositiveDensity.project (D : PositiveDensity μ f s)
    (F : PositiveDensity (μ.map J.mulVec) g r) (hJ : J * Jᵀ = 1)
    (hs : ScoreL2 μ s) (hr : ∀ i, Integrable (fun z => r z i) (μ.map J.mulVec)) :
    Projected μ (MeasurableSpace.comap J.mulVec inferInstance)
      (fun z => J *ᵥ s z) (fun z => r (J *ᵥ z)) := by
  have hM := (continuous_applyMatrix J).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hM.aemeasurable
  have hL (i) : Integrable (fun z => (J *ᵥ s z) i) μ :=
    ((hs.matrix J) i).integrable (by norm_num)
  refine projected_of_integrals (v := r) hM hL hr
    (fun i => (measurable_pi_apply i).comp F.continuous_score.measurable) ?_
  intro i A hA
  let u : Vec m := Pi.single i (1:ℝ)
  have he (t : ℝ) :
      (∫ z, (J.mulVec ⁻¹' A).indicator (fun _ => (1:ℝ)) (z - t • (Jᵀ *ᵥ u)) ∂μ) =
      ∫ y, A.indicator (fun _ => (1:ℝ)) (y - t • u) ∂μ.map J.mulVec := by
    rw [integral_map hM.aemeasurable]
    · apply integral_congr_ae
      filter_upwards with z
      have hx : J *ᵥ (z - t • (Jᵀ *ᵥ u)) = J *ᵥ z - t • u := by
        rw [mulVec_sub, mulVec_smul, mulVec_mulVec, hJ, one_mulVec]
      have hpre : z - t • (Jᵀ *ᵥ u) ∈ J.mulVec ⁻¹' A ↔ J *ᵥ z - t • u ∈ A := by
        change J *ᵥ (z - t • (Jᵀ *ᵥ u)) ∈ A ↔ _
        rw [hx]
      unfold indicator
      split <;> split <;> tauto
    · exact ((measurable_const.indicator hA).comp
        (measurable_id.sub measurable_const)).aestronglyMeasurable
  have h₁ := D.test_derivative (v := Jᵀ *ᵥ u)
    (by simpa only [u, score_mul_adjoint] using hL i) (hM hA)
  have h₂ := F.test_derivative (v := u)
    (by simpa only [u, dotProduct_single, mul_one] using hr i) hA
  rw [funext he] at h₁
  simpa only [u, score_mul_adjoint, dotProduct_single, mul_one] using h₁.unique h₂

theorem PositiveDensity.orthogonal {K : Cov d} {q : Vec d → ℝ} {w : Vec d → Vec d}
    (D : PositiveDensity μ f s) (F : PositiveDensity (μ.map K.mulVec) q w)
    (hK : K * Kᵀ = 1) (hK' : Kᵀ * K = 1)
    (hs : ScoreL2 μ s) (hw : ∀ i, Integrable (fun z => w z i) (μ.map K.mulVec)) :
    (fun z => K *ᵥ s z) =ᵐ[μ] fun z => w (K *ᵥ z) := by
  have h := D.project F hK hs hw
  have me : Measurable[MeasurableSpace.comap K.mulVec inferInstance] (id : Vec d → Vec d) := by
    have he : (id : Vec d → Vec d) = Kᵀ.mulVec ∘ K.mulVec := by
      funext z
      rw [Function.comp_apply, mulVec_mulVec, hK', one_mulVec, id]
    rw [he]
    exact (continuous_applyMatrix Kᵀ).measurable.comp (Measurable.of_comap_le le_rfl)
  have hv (i : Fin d) : (fun z => (K *ᵥ s z) i) =ᵐ[μ] fun z => w (K *ᵥ z) i := by
    have he := h.ae i
    have hmc : Measurable[MeasurableSpace.comap K.mulVec inferInstance]
        (fun z => (K *ᵥ s z) i) := ((measurable_pi_apply i).comp
      ((continuous_applyMatrix K).measurable.comp D.continuous_score.measurable)).comp me
    rw [condExp_of_stronglyMeasurable h.le hmc.stronglyMeasurable
      ((hs.matrix K i).integrable (by norm_num))] at he
    exact he
  filter_upwards [ae_all_iff.mpr hv] with z hz
  exact funext hz

end GaussianWave

end

/-!
# Reversal of actual standardized observations and their scores
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder

theorem inverse_swap {K K' : EdgeMat} (hK : K.PosDef) (hK' : K'.PosDef)
    (e : K' = swap * K * swap) :
    swap * (CFC.sqrt K)⁻¹ = (CFC.sqrt K')⁻¹ * swap := by
  have hu := (isUnit_iff_isUnit_det _).mp hK.posDef_sqrt.isUnit
  have hv := (isUnit_iff_isUnit_det _).mp hK'.posDef_sqrt.isUnit
  have he : CFC.sqrt K' * swap = swap * CFC.sqrt K := by
    rw [e, sqrt_swap hK.posSemidef, Matrix.mul_assoc _ swap swap, swap_sq, Matrix.mul_one]
  conv_lhs => rw [← Matrix.one_mul swap, ← Matrix.nonsing_inv_mul _ hv,
    Matrix.mul_assoc _ (CFC.sqrt K') swap, he, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
    Matrix.mul_one]

def toPair (z : ℝ × ℝ) : EdgeVec := ![z.1, z.2]

theorem toPair_measurable : Measurable toPair := by
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

theorem edge_observation {d : ℕ} (a b x : Vec d) :
    toPair (ordered a b x) = edgeL a b *ᵥ x := by
  funext i
  fin_cases i <;> rfl

theorem reverse_observation {d : ℕ} (a b x : Vec d) :
    swap *ᵥ toPair (ordered b a x) = edgeL a b *ᵥ x := by
  rw [swap_vec, ← edge_observation]
  rfl

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}
    {a b : T} {i : Fin (B.deg a)} {j : Fin (B.deg b)}

theorem StarLaws.swap_observation (P : StarLaws G) (hi : B.dst a i = b)
    (hj : B.dst b j = a) :
    IdentDistrib (swap.mulVec ∘ ((G.star a).J i).mulVec) ((G.star b).J j).mulVec
      (P.μ a) (P.μ b) := by
  let U := (CFC.sqrt ((G.star b).K j))⁻¹
  have e : swap * (CFC.sqrt ((G.star a).K i))⁻¹ = U * swap :=
    inverse_swap ((G.star a).edge i).edge_posDef ((G.star b).edge j).edge_posDef
      (G.swapK a i b j hi hj)
  have h := (P.agree a i b j hi hj).comp
    ((continuous_applyMatrix U).measurable.comp
      ((continuous_applyMatrix swap).measurable.comp toPair_measurable))
  have h₁ : (U.mulVec ∘ swap.mulVec ∘ toPair) ∘
        ordered (G.star a).a ((G.star a).b i) =
      swap.mulVec ∘ ((G.star a).J i).mulVec := by
    funext x
    simp only [Function.comp_apply, edge_observation, mulVec_mulVec]
    rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc]
    rfl
  have h₂ : (U.mulVec ∘ swap.mulVec ∘ toPair) ∘
        ordered ((G.star b).b j) (G.star b).a = ((G.star b).J j).mulVec := by
    funext x
    simp only [Function.comp_apply, reverse_observation, mulVec_mulVec]
    rfl
  rw [h₁, h₂] at h
  exact h

theorem StarLaws.swap_law (P : StarLaws G) (hi : B.dst a i = b) (hj : B.dst b j = a) :
    (P.edgeLaw a i).map swap.mulVec = P.edgeLaw b j := by
  rw [edgeLaw, Measure.map_map (continuous_applyMatrix _).measurable
    (continuous_applyMatrix _).measurable]
  exact (P.swap_observation hi hj).map_eq

/-- A single density with its square-integrable score. -/
structure DensityScore {d : ℕ} (μ : Measure (Vec d)) where
  f : Vec d → ℝ
  s : Vec d → Vec d
  density : PositiveDensity μ f s
  l2 : ScoreL2 μ s

namespace StarLaws

variable (P : StarLaws G)
    (D : ∀ a, DensityScore (P.μ a)) (F : ∀ a i, DensityScore (P.edgeLaw a i))

def scores (a : T) : Scores (G.star a) where
  μ := P.μ a
  prob := P.prob a
  score := (D a).s
  edge i := (F a i).s
  l2 := (D a).l2
  conditional i := (D a).density.project (F a i).density ((G.star a).coisometry i)
    (D a).l2 (fun j => ((F a i).l2 j).integrable (by norm_num))

theorem reverse_scores (hi : B.dst a i = b) (hj : B.dst b j = a) :
    (P.edgeLaw a i).map (swap.mulVec ∘ (F a i).s) = (P.edgeLaw b j).map (F b j).s := by
  have he := P.swap_law hi hj
  have e : PositiveDensity ((P.edgeLaw a i).map swap.mulVec) (F b j).f (F b j).s := by
    rw [he]
    exact (F b j).density
  have h := (F a i).density.orthogonal e (by simp) (by simp) (F a i).l2
    (fun k => by rw [he]; exact ((F b j).l2 k).integrable (by norm_num))
  refine (Measure.map_congr (mβ := inferInstance) h).trans ?_
  exact (Measure.map_map (F b j).density.continuous_score.measurable
    (continuous_applyMatrix _).measurable).symm.trans
      (congrArg (fun ρ : Measure EdgeVec => ρ.map (F b j).s) he)

def snapshot : Snapshot G where
  f := P.scores D F
  swapLaw a i b j hi hj := by
    have hs := (continuous_applyMatrix swap).measurable
    have hc := (F a i).density.continuous_score.measurable
    have hd := (F b j).density.continuous_score.measurable
    have ha := (continuous_applyMatrix ((G.star a).J i)).measurable
    have hb := (continuous_applyMatrix ((G.star b).J j)).measurable
    refine ⟨((hs.comp hc).comp ha).aemeasurable, (hd.comp hb).aemeasurable, ?_⟩
    have h := P.reverse_scores F hi hj
    unfold edgeLaw at h
    rw [Measure.map_map (hs.comp hc) ha, Measure.map_map hd hb] at h
    exact h

end StarLaws
end GaussianWave

end

/-!
# Assemble all times without any score compatibility assumption
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set

variable {d : ℕ} {μ γ : Measure (Vec d)} {s : ℝ → Vec d → Vec d}

theorem Regional.congr_pos {s' : ℝ → Vec d → Vec d} (H : Regional μ γ s)
    (h : ∀ t, 0 < t → s t = s' t) : Regional μ γ s' where
  density t ht := h t ht ▸ H.density t ht
  db := H.db.congr_pos fun t ht => by rw [h t ht]
  hot := H.hot
  cold := H.cold

/-- Conditions on one region, without any comparison of different regions. -/
def Analytic (μ γ : Measure (Vec d)) : Prop :=
  ∃ s, Regional μ γ s ∧ ∀ t, 0 < t → ScoreL2 (hotLaw μ γ t) (s t)

namespace Analytic
variable (H : Analytic μ γ)

def density {t : ℝ} (ht : 0 < t) {ν : Measure (Vec d)} (e : ν = hotLaw μ γ t) :
    DensityScore ν where
  f := (H.choose_spec.1.density t ht).choose
  s := H.choose t
  density := by rw [e]; exact (H.choose_spec.1.density t ht).choose_spec.1
  l2 := by rw [e]; exact H.choose_spec.2 t ht

end Analytic

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}
    {l : ℝ}

namespace StarLaws
variable (P W : StarLaws G)
    (hs : ∀ a, Analytic (P.μ a) (W.μ a))
    (he : ∀ a i, Analytic (P.edgeLaw a i) (W.edgeLaw a i))

/-- The values away from positive times have no mathematical significance. -/
private def clock (t : ℝ) := if 0 < t then t else 1
private theorem clock_pos (t : ℝ) : 0 < clock t := by unfold clock; split <;> positivity

def heatRun : HeatRun P W where
  F t := (P.heat W (clock t)).snapshot
    (fun a => (hs a).density (clock_pos t) rfl)
    (fun a i => (he a i).density (clock_pos t) (P.heat_edge W a i (clock t)))
  law t ht a := by
    change (P.heat W (clock t)).μ a = _
    rw [clock, if_pos ht]
  star a := (hs a).choose_spec.1.congr_pos fun t ht => by
    change (hs a).choose t = (hs a).choose (clock t)
    rw [clock, if_pos ht]
  edge a i := (he a i).choose_spec.1.congr_pos fun t ht => by
    change (he a i).choose t = (he a i).choose (clock t)
    rw [clock, if_pos ht]

include hs he in
theorem star_comparison (E : Expanding B) (R : G.Regular l)
    (M : ∀ a, Matched (P.μ a) 1) (N : ∀ a, Spherical (W.μ a) 1) :
    P.delta ≤ W.delta ∧ (P.delta = W.delta ↔ ∀ a, P.μ a = W.μ a) :=
  (P.heatRun W hs he).star_comparison E R M N

include hs he in
theorem comparison_corrected (E : Expanding B) (R : G.Regular l)
    (M : ∀ a, Matched (P.μ a) 1) (N : ∀ a, Spherical (W.μ a) 1)
    (c : T → ℝ) (k : (a : T) → Fin (B.deg a) → ℝ) :
    P.corrected c k ≤ W.corrected c k ∧
      (P.corrected c k = W.corrected c k ↔ ∀ a, P.μ a = W.μ a) := by
  rw [← sub_nonpos, ← sub_eq_zero, corrected_diff, sub_nonpos, sub_eq_zero]
  exact P.star_comparison W hs he E R M N

end StarLaws
end GaussianWave

end
