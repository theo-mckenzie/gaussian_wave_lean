import GaussianWave.WindowAverages
import GaussianWave.FiniteExceptions

/-!
# Concentration on one spectral point

The continuous Cauchy windows converge strongly on each vector, by
dominated convergence for the scalar spectral measures.
-/

noncomputable section
namespace GaussianWave.TypedTree
open CavitySystem Filter Topology Set
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V)

open MeasureTheory
variable (l : ℝ) (v : Waves V)

theorem window_pointwise (x : ℝ) :
    Tendsto (fun η => window l η x) (𝓝[>] 0) (𝓝 (({l} : Set ℝ).indicator (1 : ℝ → ℝ) x)) := by
  by_cases h : x = l
  · subst x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η he
    simp [window,div_self (pow_ne_zero 2 (show 0 < η from he).ne')]
  have z : Tendsto (fun η : ℝ => η^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).pow 2)
  simpa [window,h] using z.div (tendsto_const_nhds.add z)
    (by simpa using pow_ne_zero 2 (sub_ne_zero.mpr h) : (x-l)^2 + 0 ≠ 0)

theorem atom_square :
    Tendsto (fun η => ‖cfc (window l η) D.A v‖^2) (𝓝[>] 0)
      (𝓝 ((D.spectralMeasure v).real {l})) := by
  rw [← integral_indicator_one (measurableSet_singleton l)]
  apply Tendsto.congr' (f₁ := fun η => ∫ x, (window l η x)^2 ∂D.spectralMeasure v)
  · filter_upwards [self_mem_nhdsWithin] with η p
    exact D.spectral_square v (continuous_window l p)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) (.of_forall ?_)
  · filter_upwards [self_mem_nhdsWithin] with η p
    exact ((continuous_window l p).pow 2).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η p
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (window_pos l p x).le (window_le l p x)
  intro x
  have h := (window_pointwise l x).pow 2
  by_cases t : x = l <;> simpa [t] using h

theorem atom_strong :
    ∃ u : Waves V, Tendsto (fun η => cfc (window l η) D.A v) (𝓝[>] 0) (𝓝 u) := by
  let F := 𝓝[>] (0:ℝ)
  let g (η : ℝ) := cfc (window l η) D.A v
  have w : ∀ᶠ t in F ×ˢ F, 0 < t.1 ∧ 0 < t.2 :=
    (tendsto_fst.eventually self_mem_nhdsWithin).and
      (tendsto_snd.eventually self_mem_nhdsWithin)
  have q : Tendsto (fun t : ℝ × ℝ => ∫ x, (window l t.1 x - window l t.2 x)^2
      ∂D.spectralMeasure v) (F ×ˢ F) (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := D.spectralMeasure v)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) (.of_forall ?_)
    · filter_upwards [w] with t ht
      exact (((continuous_window l ht.1).sub (continuous_window l ht.2)).pow 2).aestronglyMeasurable
    · filter_upwards [w] with t ht
      refine .of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [window_pos l ht.1 x,window_pos l ht.2 x,window_le l ht.1 x,window_le l ht.2 x]
    intro x
    have b := window_pointwise l x
    simpa using ((b.comp (tendsto_fst (g := F))).sub (b.comp (tendsto_snd (f := F)))).pow 2
  apply CompleteSpace.complete (f := Filter.map g F)
  rw [cauchy_map_iff]
  refine ⟨by unfold F; infer_instance,tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  have s := q.sqrt
  rw [Real.sqrt_zero] at s
  refine s.congr' ?_
  filter_upwards [w] with t ht
  rw [D.spectral_square v ((continuous_window l ht.1).sub (continuous_window l ht.2)),
    Real.sqrt_sq (norm_nonneg _),cfc_sub _ _ _ (continuous_window l ht.1).continuousOn
      (continuous_window l ht.2).continuousOn,dist_eq_norm]
  rfl

end GaussianWave.TypedTree

end

/-! # Weighted mass of regular energies and compact approximation -/

noncomputable section
namespace GaussianWave.TypedTree
open CavitySystem Filter Topology Set
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V)

open MeasureTheory IntervalApprox Metric
variable (E : Expanding B)

theorem in_real_spectrum {l : ℝ} (h : D.IsRegular l) : l ∈ spectrum ℝ D.A :=
  (spectrum.algebraMap_mem_iff ℂ).mp h.1

theorem regular_mass :
    D.traceMass E {l | D.IsRegular l} = 1 - D.traceMass E D.nonregular := by
  have e (x : V) : (D.spectralMeasure (unitVector x)).real {l | D.IsRegular l} =
      1 - (D.spectralMeasure (unitVector x)).real D.nonregular := by
    have u := D.spectral_mass (unitVector x)
    have uv : ‖unitVector x‖ = 1 := by rw [unitVector,lp.norm_single (by norm_num),norm_one]
    rw [uv,one_pow] at u
    have r : {l | D.IsRegular l} =ᵐ[D.spectralMeasure (unitVector x)] D.nonregularᶜ := by
      filter_upwards [D.spectral_ae _] with l h
      have y : (l:ℂ) ∈ spectrum ℂ D.A := spectrum.algebraMap_mem ℂ (R := ℝ) (a := D.A) (r := l) h
      apply propext
      exact ⟨fun hl n => n.2 hl,fun e => by_contradiction fun v => e ⟨y,v⟩⟩
    rw [measureReal_congr r,measureReal_compl (D.nonregular_finite E).measurableSet]
    rw [u]
  unfold traceMass
  simp_rw [e,mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,B.normalized]

def buffer (l : ℝ) := infDist l {u | D.IsRegular u}ᶜ

theorem buffer_continuous : Continuous D.buffer := continuous_infDist_pt _

theorem buffer_positive (E : Expanding B) {l : ℝ} :
    0 < D.buffer l ↔ D.IsRegular l := by
  have m : ({u | D.IsRegular u}ᶜ : Set ℝ).Nonempty := by
    refine ⟨D.radius + 1,fun h => ?_⟩
    have p := (D.contains (D.in_real_spectrum h)).2
    linarith
  exact ((D.open_regular E).isClosed_compl.notMem_iff_infDist_pos m).symm.trans not_not

def interiorTest (n : ℕ) (l : ℝ) := ramp (-1) n (D.buffer l)
def interiorBand (n : ℕ) := D.interval ∩ {l : ℝ | 1 ≤ n * D.buffer l}

theorem test_continuous (n : ℕ) : Continuous (D.interiorTest n) := by
  unfold interiorTest ramp
  exact continuous_const.min (continuous_const.max
    (continuous_const.add (continuous_const.mul D.buffer_continuous)))

theorem band_compact (n : ℕ) : IsCompact (D.interiorBand n) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_const.mul D.buffer_continuous))

include E in
theorem band_regular (n : ℕ) : ∀ l ∈ D.interiorBand n, D.IsRegular l := by
  intro l hl
  exact (D.buffer_positive E).mp
    (pos_of_mul_pos_right (zero_lt_one.trans_le hl.2) (Nat.cast_nonneg n))

theorem test_minorant (n : ℕ) {l : ℝ} (h : l ∈ D.interval) :
    D.interiorTest n l ≤ if l ∈ D.interiorBand n then 1 else 0 := by
  split
  · exact (ramp_bounds _ _ _).2
  next b =>
    have u : ¬1 ≤ n * D.buffer l := fun p => b ⟨h,p⟩
    unfold interiorTest ramp
    exact (min_le_right _ _).trans (max_le le_rfl (by linarith))

theorem test_mass (E : Expanding B) (x : V) :
    Tendsto (fun n => ∫ l, D.interiorTest n l ∂D.spectralMeasure (unitVector x)) atTop
      (𝓝 ((D.spectralMeasure (unitVector x)).real {l | D.IsRegular l})) := by
  rw [← integral_indicator_one (D.open_regular E).measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (D.test_continuous n).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => .of_forall fun l => by
      rw [interiorTest,Real.norm_eq_abs,abs_of_nonneg (ramp_bounds _ _ _).1]
      exact (ramp_bounds _ _ _).2
  refine .of_forall fun l => tendsto_const_nhds.congr' ?_
  by_cases p : D.IsRegular l
  · have s := (D.buffer_positive E).mpr p
    filter_upwards [eventual_ramp (-1) s.ne'] with n h
    simp [interiorTest,indicator,p,h,s.le]
  have z : D.buffer l = 0 := infDist_zero_of_mem (show l ∈ {u | D.IsRegular u}ᶜ from p)
  exact .of_forall fun n => by simp [interiorTest,ramp,indicator,p,z]

theorem regular_approximation :
    Tendsto (fun n => D.spectralValue E (D.interiorTest n)) atTop
      (𝓝 (1 - D.traceMass E D.nonregular)) := by
  rw [← D.regular_mass E]
  unfold traceMass
  refine (tendsto_finset_sum Finset.univ fun i _ =>
    (D.test_mass E (D.root E i)).const_mul (B.w i)).congr fun n => ?_
  simp_rw [D.eval_unit _ (D.test_continuous n)]
  rfl

end GaussianWave.TypedTree

end

/-!
# All-basis lower count on a compact regular set

The set is chosen from the tree and the allowed loss before the model
sequence, the radius, the comparison error and the eigenbasis.
-/

noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)
    (g : Shuffle P.color) (b : P.Modes g)

theorem interior_share (m : ℕ) :
    P.spectralAverage g (D.interiorTest m) ≤ P.share (D.interiorBand m) g b := by
  let f := fun x => if x ∈ D.interiorBand m then (1:ℝ) else 0
  have e : P.share (D.interiorBand m) g b = P.spectralAverage g f := by
    rw [← P.mode_mean g b]
    rfl
  rw [e]
  exact P.roots.mono fun i => D.test_minorant m (D.finite_contains P _ i)

def successCount (Λ : Set ℝ) (A : ℝ → Profiles D E → Prop) :=
  (Finset.univ.filter fun i =>
    b.energy i ∈ Λ ∧ A (b.energy i) (P.modeLaw D E g b i)).card

theorem share_split (Λ : Set ℝ) (A : ℝ → Profiles D E → Prop) :
    P.share Λ g b =
      P.defect D E Λ A g b + (P.successCount D E g b Λ A : ℝ) / P.N := by
  have p : (P.successCount D E g b Λ A : ℝ) / P.N =
      P.roots.prob (fun i => b.energy i ∈ Λ ∧ A (b.energy i) (P.modeLaw D E g b i)) := by
    rw [roots,Law.prob_uniform,P.sites,successCount]
    congr 3
    ext
    simp
  rw [p,share,defect,Law.prob,Law.prob,Law.prob,← Law.mean_add]
  apply congrArg P.roots.mean
  funext i
  split_ifs <;> norm_num
  all_goals grind

theorem mass_selection {δ : ℝ} (d : 0 < δ) :
    ∃ Λ : Set ℝ, IsCompact Λ ∧ (∀ l ∈ Λ, D.IsRegular l) ∧
      ∀ (Z : ℕ → B.Parts), Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop →
      ∀ A : ℝ → Profiles D E → Prop, Accepts D E Λ A →
      Tendsto (fun n => (lawOfGraphs Z n).prob (fun g => ∃ u : (Z n).Modes g,
        ((Z n).successCount D E g u Λ A : ℝ) <
          (1 - D.traceMass E D.nonregular - δ) * (Z n).N)) atTop (𝓝 0) := by
  let a := 1 - D.traceMass E D.nonregular
  obtain ⟨m,s⟩ := ((D.regular_approximation E).eventually
    (lt_mem_nhds (show a - δ/2 < a from sub_lt_self _ (half_pos d)))).exists
  refine ⟨D.interiorBand m,D.band_compact m,D.band_regular E m,?_⟩
  intro Z grow A h
  have f := spectral_in_probability D E Z grow _ (D.test_continuous m) _
    (lt_mem_nhds (show a - δ/2 < D.spectralValue E (D.interiorTest m) from s))
  have t := simultaneous_density D E _ A Z grow (compact_profiles D E (realizes D E))
    (support_upgrade D E Z grow) (D.band_compact m) (D.band_regular E m) h (half_pos d)
  have w := f.add t
  rw [add_zero] at w
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w
    (fun _ => Law.prob_nonneg _ _)
  intro n
  apply Law.prob_two
  rintro g ⟨u,v⟩
  by_cases q : a - δ/2 < (Z n).spectralAverage g (D.interiorTest m)
  · right
    refine ⟨u,?_⟩
    have y := q.trans_le ((Z n).interior_share D g u m)
    rw [(Z n).share_split D E g u _ A] at y
    have j := (div_lt_iff₀ (Nat.cast_pos.mpr (Z n).size : (0:ℝ) < (Z n).N)).mpr v
    unfold a at y
    linarith
  exact Or.inl q

theorem mass_corollary {δ : ℝ} (d : 0 < δ) :
    ∃ Λ : Set ℝ, IsCompact Λ ∧ (∀ l ∈ Λ, D.IsRegular l) ∧
      ∀ (Z : ℕ → B.Parts), Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop →
      ∀ (j : ℕ) (ε : ℝ), 0 < ε →
      Tendsto (fun n => (lawOfGraphs Z n).prob (fun g => ∃ u : (Z n).Modes g,
        ((Finset.univ.filter (fun i => u.energy i ∈ Λ ∧
          Xi D E j (u.energy i) ((Z n).modeLaw D E g u i) ≤ ε)).card : ℝ) <
          (1 - D.traceMass E D.nonregular - δ) * (Z n).N)) atTop (𝓝 0) := by
  obtain ⟨Λ,c,r,q⟩ := mass_selection D E d
  refine ⟨Λ,c,r,fun Z grow j ε e => ?_⟩
  have u := q Z grow _ (accept_Xi D E Λ (wave_continuous D E Λ r
    (D.covariance_continuous E Λ r)) j e)
  simpa only [successCount,GaussianAt] using u

theorem mass_all_radii {δ : ℝ} (d : 0 < δ) :
    ∃ Λ : Set ℝ, IsCompact Λ ∧ (∀ l ∈ Λ, D.IsRegular l) ∧
      ∀ (Z : ℕ → B.Parts), Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop →
      ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (lawOfGraphs Z n).prob (fun g => ∃ u : (Z n).Modes g,
        ((Z n).successCount D E g u Λ (chosen D E ε) : ℝ) <
          (1 - D.traceMass E D.nonregular - δ) * (Z n).N)) atTop (𝓝 0) := by
  obtain ⟨Λ,c,r,q⟩ := mass_selection D E d
  refine ⟨Λ,c,r,fun Z grow ε e => ?_⟩
  rw [← compared]
  exact q Z grow _ (accepts_cost D E (allBalls D E) Λ r e)

end Types.Parts
end GaussianWave

end

/-!
# From a spectral atom to an actual eigenvector of the infinite tree
-/

noncomputable section
namespace GaussianWave.TypedTree
open CavitySystem Filter Topology Set
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V)

open MeasureTheory

theorem window_residual (l : ℝ) {η : ℝ} (e : 0 < η) :
    ‖(D.A - l • (1 : Waves V →L[ℂ] Waves V)) * cfc (window l η) D.A‖ ≤ η := by
  rw [← D.cfc_center,← cfc_mul _ _ _ (by fun_prop) (continuous_window l e).continuousOn]
  apply norm_cfc_le e.le
  intro x _
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (window_pos l e _),window,← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  have h : |x-l| * η ≤ (x-l)^2+η^2 := by
    nlinarith [sq_abs (x-l),sq_nonneg (|x-l| - η)]
  convert mul_le_mul_of_nonneg_left h e.le using 1
  ring

theorem eigenvector_from_atom (v : Waves V) (l : ℝ) :
    ∃ u : Waves V, D.A u = (l:ℂ) • u ∧
      ‖u‖^2 = (D.spectralMeasure v).real {l} := by
  obtain ⟨u,h⟩ := D.atom_strong l v
  refine ⟨u,?_,tendsto_nhds_unique (h.norm.pow 2) (D.atom_square l v)⟩
  let T := D.A - l • (1 : Waves V →L[ℂ] Waves V)
  have z : T u = 0 := by
    apply tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp h)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have b : Tendsto (fun η : ℝ => η * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const ‖v‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with η p
    exact ((T * cfc (window l η) D.A).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (D.window_residual l p) (norm_nonneg _))
  rw [Complex.coe_smul]
  exact sub_eq_zero.mp z

theorem atom_eigenvalue (v : Waves V) {l : ℝ} (h : (D.spectralMeasure v).real {l} ≠ 0) :
    Module.End.HasEigenvalue D.A.toLinearMap (l:ℂ) := by
  obtain ⟨u,p,t⟩ := D.eigenvector_from_atom v l
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := u)
    ⟨Module.End.mem_eigenspace_iff.mpr p,?_⟩
  intro e
  rw [e,norm_zero,zero_pow (by decide)] at t
  exact h t.symm

theorem no_exceptional_mass (E : Expanding B)
    (h : ∀ l : ℝ, l ∈ D.nonregular → ¬Module.End.HasEigenvalue D.A.toLinearMap (l:ℂ)) :
    D.traceMass E D.nonregular = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  let v := unitVector (D.root E i)
  apply mul_eq_zero_of_right
  let S := (D.nonregular_finite E).toFinset
  have z : (↑S : Set ℝ) = D.nonregular := (D.nonregular_finite E).coe_toFinset
  rw [← z,← sum_measureReal_singleton]
  exact Finset.sum_eq_zero fun l hl => by_contradiction fun n =>
    h l (z ▸ (show l ∈ (↑S : Set ℝ) from hl)) (D.atom_eigenvalue v n)

end GaussianWave.TypedTree

namespace GaussianWave.Types.Parts
open Filter Topology Set Counting
open scoped Classical
attribute [local instance 2000] shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B)

theorem mass_no_eigenvalues
    (h : ∀ z : ℂ, ¬Module.End.HasEigenvalue D.A.toLinearMap z) {δ : ℝ} (d : 0 < δ) :
    ∃ Λ : Set ℝ, IsCompact Λ ∧ (∀ l ∈ Λ, D.IsRegular l) ∧
      ∀ (Z : ℕ → B.Parts), Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop →
      ∀ (j : ℕ) (ε : ℝ), 0 < ε →
      Tendsto (fun n => (lawOfGraphs Z n).prob (fun g => ∃ u : (Z n).Modes g,
        ((Finset.univ.filter (fun i => u.energy i ∈ Λ ∧
          Xi D E j (u.energy i) ((Z n).modeLaw D E g u i) ≤ ε)).card : ℝ) <
          (1 - δ) * (Z n).N)) atTop (𝓝 0) := by
  simpa only [D.no_exceptional_mass E (fun l _ => h l),sub_zero] using mass_corollary D E d

end GaussianWave.Types.Parts

end
