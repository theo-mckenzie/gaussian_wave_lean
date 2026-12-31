import GaussianWave.GaussianProjections
import GaussianWave.PairingConcentration

/-! Joint law for any graph experiment and one independent Gaussian per site. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Superposition
variable (P : B.Parts) (Z : ℕ → B.Parts)

/-- A single graph and one vector of vertex coefficients at the selected size. -/
structure Trial where
  n : ℕ
  graph : Shuffle (Z n).color
  coeff : (Z n).Site → ℝ

namespace LocalLimit
variable (Q : Law (Shuffle P.color))
/-- The graph average of the probability of the section at that graph. -/
def chance (p : Shuffle P.color → (P.Site → ℝ) → Prop) :=
  Q.mean (fun g => (iid P.Site).real {ξ | p g ξ})

theorem chance_nonneg (p) : 0 ≤ chance P Q p :=
  Law.mean_nonneg _ fun _ => measureReal_nonneg

theorem chance_mono {p q : Shuffle P.color → (P.Site → ℝ) → Prop}
    (e : ∀ g ξ, p g ξ → q g ξ) : chance P Q p ≤ chance P Q q :=
  Law.mono _ fun g => measureReal_mono (fun ξ h => e g ξ h)

theorem chance_union (p q : Shuffle P.color → (P.Site → ℝ) → Prop) :
    chance P Q (fun g ξ => p g ξ ∨ q g ξ) ≤ chance P Q p + chance P Q q := by
  unfold chance
  rw [← Law.mean_add]
  exact Law.mono _ fun g => measureReal_union_le {ξ | p g ξ} {ξ | q g ξ}

theorem chance_graph (p : Shuffle P.color → Prop) :
    chance P Q (fun g _ => p g) = Q.prob p := by
  apply congrArg Q.mean
  funext g
  by_cases h : p g <;> simp [h]

variable (U : Experiment Z)

def risk (A : Set (Trial Z)) (n : ℕ) := chance (Z n) (U n) (fun g ξ => ⟨n,g,ξ⟩ ∉ A)

def high : Filter (Trial Z) where
  sets := {A | Tendsto (risk Z U A) atTop (𝓝 0)}
  univ_sets := by
    have e : risk Z U univ = fun _ => 0 := by
      funext n
      simp [risk,chance,Law.avg_const]
    change Tendsto _ _ _
    rw [e]
    exact tendsto_const_nhds
  sets_of_superset := by
    intro A B h f
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => chance_nonneg (Z n) (U n) _) (fun n => chance_mono (Z n) (U n) fun g ξ r s => r (f s))
  inter_sets := by
    intro A B h q
    have t := Tendsto.add (show Tendsto (risk Z U A) atTop (𝓝 0) from h)
      (show Tendsto (risk Z U B) atTop (𝓝 0) from q)
    rw [add_zero] at t
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun n => chance_nonneg (Z n) (U n) _)
    intro n
    exact le_trans (chance_mono (Z n) (U n) fun g ξ r => not_and_or.mp r)
      (chance_union (Z n) (U n) _ _)

theorem high_iff (p : Trial Z → Prop) :
    (∀ᶠ z in high Z U, p z) ↔ Tendsto (fun n =>
      chance (Z n) (U n) (fun g ξ => ¬ p ⟨n,g,ξ⟩)) atTop (𝓝 0) := Iff.rfl

theorem high_graph {A : Type} [TopologicalSpace A] {F : ∀ n, Shuffle (Z n).color → A}
    {x : A} (h : InProb U F x) :
    Tendsto (fun z : Trial Z => F z.n z.graph) (high Z U) (𝓝 x) := by
  refine tendsto_def.mpr fun S p => ?_
  change Tendsto (fun n => chance (Z n) (U n) (fun g _ => F n g ∉ S)) atTop (𝓝 0)
  simp_rw [chance_graph]
  exact h _ p

theorem high_index : Tendsto Trial.n (high Z U) atTop := by
  refine tendsto_atTop.2 fun m => ?_
  rw [high_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n h
  simp [h,chance,Law.avg_const]

theorem high_second {X : Trial Z → ℝ} {x : ℝ}
    (u : ∀ n g, Integrable (fun ξ => (X ⟨n,g,ξ⟩-x)^2) (iid (Z n).Site))
    (w : Tendsto (fun n => (U n).mean (fun g =>
      ∫ ξ, (X ⟨n,g,ξ⟩-x)^2 ∂iid (Z n).Site)) atTop (𝓝 0)) :
    Tendsto X (high Z U) (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  rw [high_iff]
  have t := w.div_const (ε^2)
  rw [zero_div] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun n => chance_nonneg (Z n) (U n) _)
  intro n
  rw [le_div_iff₀ (sq_pos_of_pos e),mul_comm]
  unfold chance
  rw [← Law.mean_const_mul]
  apply Law.mono
  intro g
  apply le_trans _ (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ => sq_nonneg _) (u n g) (ε^2))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine measureReal_mono fun ξ q => ?_
  change ¬ dist (X ⟨n,g,ξ⟩) x < ε at q
  rw [Real.dist_eq,not_lt] at q
  simpa only [sq_abs] using pow_le_pow_left₀ e.le q 2

end LocalLimit
end Types.Parts
end GaussianWave

end

/-! # Joint graph and vertex Gaussian probability
Specialize the independent vertex Gaussians to the configuration model.
We allow outer probabilities, so bounds also apply to arbitrary adaptive perturbations.
-/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Superposition Config.Numbering
namespace Types.Parts
variable (P : B.Parts)

/-- The graph average of the probability of the section at that graph. -/
def chance (p : Shuffle P.color → (P.Site → ℝ) → Prop) :=
  (draws P.color).mean (fun g => (iid P.Site).real {ξ | p g ξ})

theorem chance_nonneg (p) : 0 ≤ P.chance p :=
  LocalLimit.chance_nonneg P (draws P.color) p

theorem chance_mono {p q : Shuffle P.color → (P.Site → ℝ) → Prop}
    (e : ∀ g ξ, p g ξ → q g ξ) : P.chance p ≤ P.chance q :=
  LocalLimit.chance_mono P (draws P.color) e

theorem chance_union (p q : Shuffle P.color → (P.Site → ℝ) → Prop) :
    P.chance (fun g ξ => p g ξ ∨ q g ξ) ≤ P.chance p + P.chance q :=
  LocalLimit.chance_union P (draws P.color) p q

theorem chance_graph (p : Shuffle P.color → Prop) :
    P.chance (fun g _ => p g) = (draws P.color).prob p :=
  LocalLimit.chance_graph P (draws P.color) p

variable (Z : ℕ → B.Parts)

def risk (A : Set (Trial Z)) (n : ℕ) := (Z n).chance (fun g ξ => ⟨n,g,ξ⟩ ∉ A)

def high : Filter (Trial Z) := LocalLimit.high Z (lawOfGraphs Z)

theorem high_iff (p : Trial Z → Prop) :
    (∀ᶠ z in high Z, p z) ↔ Tendsto (fun n =>
      (Z n).chance (fun g ξ => ¬ p ⟨n,g,ξ⟩)) atTop (𝓝 0) := Iff.rfl

theorem high_graph {A : Type} [TopologicalSpace A] {F : ∀ n, Shuffle (Z n).color → A}
    {x : A} (h : InProb (lawOfGraphs Z) F x) :
    Tendsto (fun z : Trial Z => F z.n z.graph) (high Z) (𝓝 x) :=
  LocalLimit.high_graph Z (lawOfGraphs Z) h

theorem high_index : Tendsto Trial.n (high Z) atTop :=
  LocalLimit.high_index Z (lawOfGraphs Z)

theorem high_second {X : Trial Z → ℝ} {x : ℝ}
    (u : ∀ n g, Integrable (fun ξ => (X ⟨n,g,ξ⟩-x)^2) (iid (Z n).Site))
    (w : Tendsto (fun n => (lawOfGraphs Z n).mean (fun g =>
      ∫ ξ, (X ⟨n,g,ξ⟩-x)^2 ∂iid (Z n).Site)) atTop (𝓝 0)) :
    Tendsto X (high Z) (𝓝 x) :=
  LocalLimit.high_second Z (lawOfGraphs Z) (X := X) (x := x) u w

end Types.Parts
end GaussianWave

end

/-! # Convergence in joint probability of empirical tests on a fixed window -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Sampling Superposition
namespace Types.Parts
variable {D : TypedTree B V} {E : Expanding B} {x : V} {C : ℝ} {d : ℕ}
    (W : WindowSpec D E) (Z : ℕ → B.Parts)
    (T : ∀ n, Rows (Z n) D x C)
    (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (h : 0 ≤ C) (e : Fin d → V)

instance sample_gaussian (P : B.Parts) (g : Shuffle P.color) (a b : ℝ) :
    IsGaussian ((iid P.Site).map (P.sampleGaussian g a b)) :=
  labels_gaussian _ _

theorem sample_measurable (P : B.Parts) (g : Shuffle P.color) (a b : ℝ) :
    Measurable (P.sampleGaussian g a b) := (continuous_applyMatrix _).measurable

def Trial.gauss (z : Trial Z) (a b : ℝ) :=
  (Z z.n).sampleGaussian z.graph a b z.coeff

include grow h in
theorem Rows.joint_test {μ : Measure (Vec d)} [IsGaussian μ]
    (u : CenteredCov μ (Matrix.of fun i j => W.K (e i) (e j)))
    (f : BoundedContinuousFunction (Vec d) ℝ) :
    Tendsto (fun z : Trial Z => (T z.n).law.mean (fun r =>
      f (restrictLabels ((T z.n).site z.graph r ∘ e) (z.gauss Z W.lo W.hi))))
      (high Z) (𝓝 (∫ x, f x ∂μ)) := by
  let ν (n : ℕ) (g : Shuffle (Z n).color) :=
    (iid (Z n).Site).map ((Z n).sampleGaussian g W.lo W.hi)
  haveI (n : ℕ) (g : Shuffle (Z n).color) : IsGaussian (ν n g) := sample_gaussian _ _ _ _
  let v (n : ℕ) (g : Shuffle (Z n).color) (r : (T n).R) := (T n).site g r ∘ e
  have a := gaussian_expectation (double_cov u)
    (ν := fun n w => (ν n w.1).map (restrictLabels (pick2 (v n w.1) w.2)))
    (fun n w => gaussian_coords _) (fun n w =>
      ((Z n).sampleGaussian_cov w.1 W.lo W.hi).coords (pick2 (v n w.1) w.2))
    (scaled_pair W Z T grow h e) (productTest μ f)
  rw [double_zero] at a
  apply high_second
  · intro n g
    exact (deviation_integrable μ f (T n).law (v n g) (ν n g)).comp_measurable
      ((Z n).sample_measurable g W.lo W.hi)
  apply a.congr
  intro n
  dsimp only [pairDraw]
  rw [Law.joint_mean]
  refine congrArg (lawOfGraphs Z n).mean (funext fun g => ?_)
  refine (deviation_formula μ f (T n).law (v n g) (ν n g)).symm.trans ?_
  exact integral_map ((Z n).sample_measurable g W.lo W.hi).aemeasurable
    (deviation_integrable μ f (T n).law (v n g) (ν n g)).aestronglyMeasurable

/-- Each vertex in the tree ball has its own order. This is the sampler of
`empirical`, including for graphs in which finite images collide. -/
def freshRows (D : TypedTree B V) (E : Expanding B) (k : ℕ) (i : I) (P : B.Parts) :
    Rows P D (D.root E i) (B.w i)⁻¹ where
  R := Fin (P.n i) × P.FreshTable D E k i
  law := Law.uniform (P.fresh_total D E k i)
  lift g z := markedCover g (P.chart D ⟨i,z.1⟩ (D.root_type E i)) (P.expandTable D E k i z.2)
  root g f h := by
    rw [LawUniform_prod (P.root_pos i) (P.fresh_pos D E k i)]
    simp_rw [marked_root]
    exact (Law.avg_const _ _).le.trans (P.type_bound i f h)

def Trial.observations (z : Trial Z) (D : TypedTree B V) (E : Expanding B)
    (y : (Z z.n).Site → ℝ) : Profiles D E :=
  (Z z.n).empirical D E z.graph y

include grow in
theorem fixed_gaussian :
    Tendsto (fun z : Trial Z => z.observations Z D E (z.gauss Z W.lo W.hi))
      (high Z) (𝓝 W.reference) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro i
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  haveI := (W.reference_cov k i).2
  have q := Rows.joint_test W Z (fun n => (Z n).freshRows D E k i)
    grow (inv_pos.mpr (B.positive i)).le (orderOfSet (region D E k i))
    (W.reference_cov k i).1 f
  refine q.congr fun z => ?_
  simp only [Trial.observations,empirical,freshObserved,uniform_integral]
  rfl

include grow in
theorem fixed_fraction :
    Tendsto (fun z : Trial Z => (Z z.n).fraction z.graph W.lo W.hi)
      (high Z) (𝓝 W.weight) :=
  high_graph Z (F := fun n g => (Z n).fraction g W.lo W.hi) (x := W.weight) (fraction_limit D E Z grow W.left W.right)

include grow in
theorem fixed_positive : ∀ᶠ z : Trial Z in high Z, 0 < ((Z z.n).proj z.graph W.lo W.hi).rank := by
  filter_upwards [(fixed_fraction W Z grow).eventually (lt_mem_nhds W.mass)] with z p
  rw [fraction_eq_rank] at p
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (Z z.n).size),zero_mul] at p
  exact Nat.cast_pos.mp p

include grow in
theorem fixed_ball (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Z n).chance (fun g ξ =>
      ((Z n).proj g W.lo W.hi).rank = 0 ∨ ε <
        ballDist D E k ((Z n).empirical D E g ((Z n).sampleGaussian g W.lo W.hi ξ))
          W.reference)) atTop (𝓝 0) := by
  have q := ((ballDist_continuous D E k).tendsto (W.reference,W.reference)).comp
    ((fixed_gaussian W Z grow).prodMk_nhds (tendsto_const_nhds (x := W.reference)))
  have p := q.eventually (gt_mem_nhds ((ballDist_self D E k W.reference).trans_lt hε))
  have m := (high_iff Z _).mp ((fixed_positive W Z grow).and p)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds m
    (fun _ => chance_nonneg _ _)
  intro n
  apply chance_mono
  rintro g ξ (e|e) ⟨a,b⟩
  · exact a.ne' e
  exact e.not_ge (le_of_lt b)

end Types.Parts
end GaussianWave

end

/-! # Shrinking the window after the large graph limit -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Types.Parts
namespace WindowSpec
variable {D : TypedTree B V} {E : Expanding B} {l : ℝ}
    (r : D.IsRegular l) (W : ℕ → WindowSpec D E)

include r in
theorem wave_limit (a : Tendsto (fun n => (W n).lo) atTop (𝓝 l))
    (b : Tendsto (fun n => (W n).hi) atTop (𝓝 l))
    (p : ∀ᶠ n in atTop, (W n).lo < (W n).hi) :
    Tendsto (fun n => (W n).reference) atTop (𝓝 (waveProfile D E l 1)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro i
  apply CompactLaw.gaussian_limit (fun n => ((W n).reference_cov k i).1)
    (wave_cov D E r 1 k i).1 (fun n => ((W n).reference_cov k i).2)
    (wave_cov D E r 1 k i).2
  intro x y
  let v := orderOfSet (region D E k i)
  have t := D.projection_ratio E r (v x) (v y) a b p
  simp only [profileCov,smul_apply,smul_eq_mul,one_mul,inv_pow,
    Real.sq_sqrt (normalizer_pos D E r).le,of_apply,← div_eq_inv_mul]
  exact t

end WindowSpec

namespace Types.Parts
open Warming
variable (D : TypedTree B V) (E : Expanding B)
    (Λ : Set ℝ) (c : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (k : ℕ) {ε : ℝ} (p : 0 < ε)

include c r p in
theorem reference_uniform :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ l ∈ Λ,
      ∃ W : WindowSpec D E, W.lo = l-h ∧ W.hi = l+h ∧ D.IsRegular W.lo ∧ D.IsRegular W.hi ∧
        ballDist D E k W.reference (waveProfile D E l 1) < ε := by
  by_contra! no
  choose h hp hb x hx w using fun n => no (height n) (pos n)
  obtain ⟨l,hl,φ,m,s⟩ := c.tendsto_subseq hx
  have b := r l hl
  have z : Tendsto (h ∘ φ) atTop (𝓝 0) :=
    (squeeze_zero (fun n => (hp n).le) hb (down.mono_right nhdsWithin_le_nhds)).comp m.tendsto_atTop
  let a n := x (φ n) - h (φ n)
  let d n := x (φ n) + h (φ n)
  have u : Tendsto a atTop (𝓝 l) := by simpa only [sub_zero] using s.sub z
  have v : Tendsto d atTop (𝓝 l) := by simpa only [add_zero] using s.add z
  have g (n) : a n < d n := by unfold a d; linarith [hp (φ n)]
  have y := D.positive_trace E b u v (.of_forall g)
  have reg := (D.open_regular E).mem_nhds b
  obtain ⟨N,t⟩ := eventually_atTop.1 (y.and ((u.eventually reg).and (v.eventually reg)))
  let j (n : ℕ) := n + N
  have jt : Tendsto j atTop atTop := tendsto_add_atTop_nat N
  have e (n : ℕ) := t (j n) (Nat.le_add_left N n)
  let U (n : ℕ) : WindowSpec D E := ⟨a (j n),d (j n),(g _).le,
    D.regular_atom E (e n).2.1,D.regular_atom E (e n).2.2,(e n).1⟩
  have f := WindowSpec.wave_limit b U (u.comp jt) (v.comp jt) (.of_forall fun n => g _)
  have s' : Tendsto (x ∘ φ ∘ j) atTop (𝓝[Λ] l) :=
    tendsto_nhdsWithin_iff.mpr ⟨s.comp jt,.of_forall fun n => hx _⟩
  have z' := ((wave_continuous D E Λ r (D.covariance_continuous E Λ r) 1
    ⟨zero_le_one,le_rfl⟩ l hl).tendsto).comp s'
  have q := ((ballDist_continuous D E k).tendsto _).comp (f.prodMk_nhds z')
  obtain ⟨n,hn⟩ := (q.eventually
    (gt_mem_nhds ((ballDist_self D E k (waveProfile D E l 1)).trans_lt p))).exists
  exact (w (φ (j n)) (U n) rfl rfl (e n).2.1 (e n).2.2).not_gt hn

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)

include grow p in
theorem gaussian_superposition {l : ℝ} (hl : D.IsRegular l) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      Tendsto (fun n => (Z n).chance (fun g ξ =>
        ((Z n).proj g (l-h) (l+h)).rank = 0 ∨ ε <
          ballDist D E k ((Z n).empirical D E g ((Z n).sampleGaussian g (l-h) (l+h) ξ))
            (waveProfile D E l 1))) atTop (𝓝 0) := by
  obtain ⟨u,v,t⟩ := reference_uniform D E {l} isCompact_singleton
    (fun y e => (mem_singleton_iff.mp e).symm ▸ hl) k (half_pos p)
  refine ⟨u,v,fun h a b => ?_⟩
  obtain ⟨W,s,z,_,_,w⟩ := t h a b l rfl
  rw [← s,← z]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (fixed_ball W Z grow k (half_pos p)) (fun _ => chance_nonneg _ _)
  intro n
  apply chance_mono
  rintro g ξ (e|e)
  · exact Or.inl e
  right
  have q := e.trans_le (ballDist_triangle D E k _ W.reference _)
  linarith

end Types.Parts
end GaussianWave

end
