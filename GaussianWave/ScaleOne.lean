import GaussianWave.ZeroEnergy

/-!
# Actual window averages as probability measures on each typed ball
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

attribute [local instance] markedMetric markedBorel
attribute [local instance 2000] markedSpace
open BoundedTests

variable {Ω : Type} [Fintype Ω] (Q : Law Ω) (L M : Ω → Profiles D E)

def mixture : Profiles D E := fun k i =>
  ⟨∑ j, ENNReal.ofReal (Q.p j) • (L j k i : Measure _),by
    constructor
    rw [Measure.finset_sum_apply]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => Q.nonneg j),Q.mass,ENNReal.ofReal_one]⟩

theorem mixture_integral (k : ℕ) (i : I) (f : Vec (card (region D E k i)) → ℝ)
    (t : ∀ j, Integrable f (L j k i : Measure _)) :
    (∫ z, f z ∂(mixture D E Q L k i : Measure _)) =
      Q.mean (fun j => ∫ z, f z ∂(L j k i : Measure _)) := by
  change (∫ z, f z ∂(∑ j, ENNReal.ofReal (Q.p j) • (L j k i : Measure _))) = _
  rw [integral_finset_sum_measure]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_smul_measure,ENNReal.toReal_ofReal (Q.nonneg j),smul_eq_mul]
  exact fun j _ => (t j).smul_measure ENNReal.ofReal_ne_top

theorem mixture_value (k : ℕ) (f : BoundedTests.Test (MarkedBall D E k)) :
    value (ballLP D E k (mixture D E Q L)) f =
      Q.mean (fun j => value (ballLP D E k (L j)) f) := by
  change (∫ z, f.val z ∂(mixTypes D E k (mixture D E Q L k) : Measure _)) =
    Q.mean (fun j => ∫ z, f.val z ∂(mixTypes D E k (L j k) : Measure _))
  simp_rw [mixed_integral]
  rw [show (fun j => ∑ i, B.w i * ∫ z, f.val (tag D E k i z) ∂(L j k i : Measure _)) =
    ∑ i, fun j => B.w i * ∫ z, f.val (tag D E k i z) ∂(L j k i : Measure _) by
      funext j; rw [Finset.sum_apply],map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Law.mean_const_mul,mixture_integral]
  exact fun j => (f.val.compContinuous (tag D E k i)).integrable _

theorem mixture_blend :
    localDistance D E (mixture D E Q L) (mixture D E Q M) = blendDistance D E Q L M := by
  unfold localDistance testTerm bl blendDistance blendTerm
  simp_rw [mixture_value]

theorem mixture_to_fixed (X : Profiles D E) :
    localDistance D E (mixture D E Q L) X ≤ Q.mean (fun i => localDistance D E (L i) X) := by
  have h := blend_le D E Q L (fun _ => X)
  unfold blendDistance blendTerm at h
  simp_rw [Law.avg_const] at h
  unfold localDistance testTerm bl
  simp_rw [mixture_value]
  exact h

theorem local_nonneg (X Y : Profiles D E) : 0 ≤ localDistance D E X Y :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (nonneg _ _)

theorem root_local (w : RootTest I) (X Y : Profiles D E) :
    |rootValue D E 0 w X - rootValue D E 0 w Y| ≤ 2 * localDistance D E X Y := by
  have t : testTerm D E X Y 0 ≤ localDistance D E X Y :=
    (test_summable D E X Y).le_tsum 0 fun _ _ => mul_nonneg (by positivity) (nonneg _ _)
  rw [testTerm,pow_one] at t
  linarith [root_bl D E 0 w X Y]

end Types.Parts
end GaussianWave

end

/-! # Truncating the root second moment and the loss of scale -/

noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

def tailSquare (M x : ℝ) := if M < |x| then x^2 else 0
def cutSquare (M x : ℝ) := (min |x| M)^2
def cutBound (M : ℝ) := (M+1)^2

theorem cut_pos {M : ℝ} (a : 0 ≤ M) : 0 < cutBound M := by
  unfold cutBound
  positivity

theorem tail_nonneg (M x : ℝ) : 0 ≤ tailSquare M x := by
  unfold tailSquare
  split <;> positivity

theorem cut_le {M : ℝ} (a : 0 ≤ M) (x : ℝ) : cutSquare M x ≤ x^2 := by
  rw [cutSquare,← sq_abs x]
  exact pow_le_pow_left₀ (le_min (abs_nonneg _) a) (min_le_left _ _) _

theorem cut_lower (M x : ℝ) : x^2 ≤ cutSquare M x + tailSquare M x := by
  unfold cutSquare tailSquare
  split
  · exact le_add_of_nonneg_left (sq_nonneg _)
  next t => rw [min_eq_left (not_lt.mp t),sq_abs,add_zero]

theorem cut_diff {M : ℝ} (a : 0 ≤ M) (x y : ℝ) :
    |cutSquare M x - cutSquare M y| ≤ cutBound M * |x-y| := by
  let f (x : ℝ) := min |x| M
  have q (x) : f x ∈ Icc (0:ℝ) M := ⟨le_min (abs_nonneg _) a,min_le_right _ _⟩
  have u : |f x - f y| ≤ |x-y| := by
    have e := abs_le.mp (abs_abs_sub_abs_le_abs_sub x y)
    rw [abs_le]
    unfold f
    grind
  change |f x ^ 2 - f y ^ 2| ≤ _
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (q x).1 (q y).1)]
  apply mul_le_mul _ u (abs_nonneg _) (cut_pos a).le
  unfold cutBound
  nlinarith [(q x).2,(q y).2]

def squareTest {M : ℝ} (a : 0 ≤ M) : RootTest I where
  read _ x := cutSquare M x / cutBound M
  range _ x := by
    refine ⟨div_nonneg (sq_nonneg _) (cut_pos a).le,(div_le_one (cut_pos a)).mpr ?_⟩
    exact pow_le_pow_left₀ (le_min (abs_nonneg _) a)
      ((min_le_right _ _).trans (le_add_of_nonneg_right zero_le_one)) _
  diff _ x y := by
    rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos (cut_pos a),
      div_le_iff₀ (cut_pos a),mul_comm]
    exact cut_diff a x y

variable {M l : ℝ}

theorem cut_wave (a : 0 ≤ M) (r : D.IsRegular l) (s : ℝ) :
    cutBound M * rootValue D E 0 (squareTest a) (waveProfile D E l s) ≤ s^2 := by
  let Y := (r.unique_wave E).exists.choose
  let X := (Y.unitWave E).dilate s
  have y : Y.Eigen (D.covariance l) := (r.unique_wave E).exists.choose_spec.2
  have t : X.SolutionL2 l := (Y.unitWave E).dilate_solution
    (Y.dilate_solution (y.solution E r) _) s
  have h : X.rootSecond E = s^2 := by
    unfold X
    rw [Process.second_dilate,Y.unit_second E r y,mul_one]
  rw [waveProfile,dif_pos r,root_profile,← h,Process.rootSecond,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (B.positive _).le
  let x := D.root E i
  change cutBound M * (∫ z, cutSquare M (z x) / cutBound M ∂X.μ) ≤ _
  rw [integral_div,mul_div_cancel₀ _ (cut_pos a).ne']
  have j : Integrable (fun z => z x ^ 2) X.μ := (t.square x).integrable_sq
  have q : Integrable (fun z => cutSquare M (z x)) X.μ := by
    refine j.mono' (show Measurable (fun z : V → ℝ => cutSquare M (z x)) by
      unfold cutSquare; fun_prop).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact cut_le a _
  exact integral_mono q j (fun z => cut_le a _)

variable (g : Shuffle P.color) (u : P.Modes g)

def modeTail (M : ℝ) (i : P.Site) :=
  P.roots.mean fun v => tailSquare M (P.rescale g u i v)

theorem cut_mode (a : 0 ≤ M) (i : P.Site) :
    1 ≤ cutBound M * rootValue D E 0 (squareTest a) (P.modeLaw D E g u i) +
      P.modeTail g u M i := by
  rw [modeLaw,root_empirical,modeTail,← P.rescale_unit g u i,← Law.mean_const_mul,← Law.mean_add]
  apply Law.mono
  intro v
  simp only [squareTest,mul_div_cancel₀ _ (cut_pos a).ne']
  exact cut_lower M _

theorem mode_deficit (a : 0 ≤ M) (r : D.IsRegular l) (i : P.Site) (s : ℝ) :
    1 - s^2 ≤ P.modeTail g u M i +
      (2 * cutBound M) * localDistance D E (P.modeLaw D E g u i) (waveProfile D E l s) := by
  have v := root_local D E (squareTest a) (P.modeLaw D E g u i) (waveProfile D E l s)
  have t := mul_le_mul_of_nonneg_left (abs_le.mp v).2 (cut_pos a).le
  linarith [P.cut_mode D E g u a i,cut_wave D E a r s]

end Types.Parts
end GaussianWave

end

/-!
# Window costs and the exact two failure probabilities for scale one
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

variable {l : ℝ}

theorem scale_modulus (r : D.IsRegular l) {ρ : ℝ} (a : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1,
      localDistance D E (waveProfile D E l s) (waveProfile D E l 1) ≤ ρ + C*(1-s^2) := by
  have c : Continuous (fun s => waveProfile D E l s) :=
    (joint_wave D E {l} (by simpa using r)).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => Set.mem_singleton _)
  have h := (test_continuous D E).comp (c.prodMk (continuous_const (y := waveProfile D E l 1)))
  simp only [Function.comp_def] at h
  have y : localDistance D E (waveProfile D E l 1) (waveProfile D E l 1) < ρ :=
    ((allBalls D E).self (waveProfile D E l 1)).trans_lt a
  obtain ⟨δ,d,t⟩ := Metric.mem_nhds_iff.mp ((h.tendsto 1).eventually (gt_mem_nhds y))
  refine ⟨2/δ,by positivity,?_⟩
  rintro s ⟨p,q⟩
  have b : 1-s ≤ 1-s^2 := by nlinarith
  by_cases u : 1-s < δ
  · have v : s ∈ Metric.ball (1:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr q)]
      linarith
    exact (show localDistance D E (waveProfile D E l s) (waveProfile D E l 1) < ρ
      from t v).le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith)))
  have m := mul_le_mul_of_nonneg_left ((not_lt.mp u).trans b) (by positivity : 0 ≤ 2/δ)
  rw [div_mul_cancel₀ _ d.ne'] at m
  exact (distance_bound D E _ _).trans (m.trans (le_add_of_nonneg_left a.le))

variable (g : Shuffle P.color) (u : P.Modes g) (l h : ℝ)

def windowTail (M : ℝ) :=
  if q : 0 < P.rankShare g u l h then
    (P.windowWeight g u l h q).mean (P.modeTail g u M) else 0

def nearestCost :=
  if q : 0 < P.rankShare g u l h then
    (P.windowWeight g u l h q).mean (fun i =>
      localDistance D E (P.modeLaw D E g u i)
        (scaledFamily D E (P.modeLaw D E g u) l i)) else 0

def unitCost :=
  if q : 0 < P.rankShare g u l h then
    (P.windowWeight g u l h q).mean (fun i =>
      localDistance D E (P.modeLaw D E g u i) (waveProfile D E l 1)) else 0

def selectionRisk (ε : ℝ) :=
  if q : 0 < P.rankShare g u l h then
    (P.windowWeight g u l h q).prob (fun i =>
      ε < localDistance D E (P.modeLaw D E g u i) (waveProfile D E l 1)) else 0

def mixtureFailure (ε : ℝ) :=
  ∃ q : 0 < P.rankShare g u l h, ε < localDistance D E
    (mixture D E (P.windowWeight g u l h q) (P.modeLaw D E g u)) (waveProfile D E l 1)

theorem nearest_range : P.nearestCost D E g u l h ∈ Icc (0:ℝ) 2 := by
  unfold nearestCost
  split
  next q =>
    refine ⟨Law.mean_nonneg _ (fun i => local_nonneg _ _ _ _),?_⟩
    exact (Law.mono _ (fun i => distance_bound D E _ _)).trans_eq (Law.avg_const _ 2)
  exact ⟨le_rfl,by norm_num⟩

theorem nearest_le {ε : ℝ} (a : 0 < ε) :
    P.nearestCost D E g u l h ≤ ε + 2 * P.badFraction D E (allBalls D E) g u l h ε := by
  unfold nearestCost
  split
  next q =>
    let Q := P.windowWeight g u l h q
    have t : P.badFraction D E (allBalls D E) g u l h ε = Q.prob
        (fun i => ¬ compares D E (allBalls D E) ε l (P.modeLaw D E g u i)) := by
      unfold badFraction badShare Law.prob Law.mean Q
      simp only [LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_div,windowWeight]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp_all
    rw [t,compared,Law.prob,← Law.mean_const_mul]
    refine le_trans ?_ (le_of_eq (congrArg (· + _) (Q.avg_const ε)))
    dsimp only
    rw [← Law.mean_add]
    apply Q.mono
    intro i
    split
    · rw [mul_one]
      exact (distance_bound D E _ _).trans (le_add_of_nonneg_left a.le)
    next h =>
      rw [mul_zero,add_zero]
      exact not_not.mp h
  exact add_nonneg a.le (mul_nonneg (by norm_num) (P.fraction_bounds D E g u _ _ _ _).1)

theorem two_risks (ε : ℝ) :
    ε * (P.selectionRisk D E g u l h ε + if P.mixtureFailure D E g u l h ε then 1 else 0)
      ≤ 2 * P.unitCost D E g u l h := by
  by_cases p : 0 < P.rankShare g u l h
  · let Q := P.windowWeight g u l h p
    have t : ε * P.selectionRisk D E g u l h ε ≤ P.unitCost D E g u l h := by
      rw [selectionRisk,dif_pos p,unitCost,dif_pos p,Law.prob,← Law.mean_const_mul]
      apply Q.mono
      intro i
      split
      next e => simpa using e.le
      rw [mul_zero]
      exact local_nonneg _ _ _ _
    have m : ε * (if P.mixtureFailure D E g u l h ε then 1 else 0) ≤ P.unitCost D E g u l h := by
      rw [unitCost,dif_pos p]
      split
      next b =>
        obtain ⟨_,q⟩ := b
        rw [mul_one]
        exact q.le.trans (mixture_to_fixed D E Q _ _)
      rw [mul_zero]
      exact Q.mean_nonneg fun _ => local_nonneg _ _ _ _
    rw [mul_add,two_mul]
    exact add_le_add t m
  simp [selectionRisk,unitCost,mixtureFailure,p]

end Types.Parts
end GaussianWave

end

/-! # Convergence to the nearest scale and a quantitative uniform integrability bound -/

noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

variable (g : Shuffle P.color) (u : P.Modes g) {l : ℝ} (h : ℝ)

theorem cost_bound (r : D.IsRegular l) {ρ C M : ℝ} (a : 0 < ρ) (c : 0 < C) (m : 0 ≤ M)
    (s : ∀ x ∈ Icc (0:ℝ) 1, localDistance D E (waveProfile D E l x) (waveProfile D E l 1) ≤
      ρ + C*(1-x^2)) :
    P.unitCost D E g u l h ≤ ρ + C * P.windowTail g u l h M +
      (1 + C * (2 * cutBound M)) * P.nearestCost D E g u l h := by
  unfold unitCost windowTail nearestCost
  split
  next q =>
    let Q := P.windowWeight g u l h q
    rw [← Q.avg_const ρ,← Law.mean_const_mul,← Law.mean_const_mul,← Law.mean_add,← Law.mean_add]
    apply Q.mono
    intro i
    let L := P.modeLaw D E g u i
    let t := optimalScale D E l L
    let W := waveProfile D E l
    have y := mul_le_mul_of_nonneg_left (P.mode_deficit D E g u m r i t) c.le
    have b := s t (optimal_range D E l L)
    have z : localDistance D E L (W 1) ≤
        localDistance D E L (W t) + localDistance D E (W t) (W 1) :=
      (allBalls D E).triangle L (W t) (W 1)
    change localDistance D E L (W 1) ≤ ρ + C * P.modeTail g u M i +
      (1 + C*(2*cutBound M)) * localDistance D E L (W t)
    dsimp only [W,L] at *
    linarith
  simp [a.le]

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)

include grow in
theorem nearest_small (r : D.IsRegular l) {ρ : ℝ} (p : 0 < ρ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ u : ∀ g, (Z n).Modes g,
      (lawOfGraphs Z n).mean (fun g => (Z n).nearestCost D E g (u g) l h) ≤ ρ := by
  obtain ⟨h₀,y,t⟩ := uniform_window D E {l} Z grow isCompact_singleton (by simpa using r)
    (show 0 < ρ/4 by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds y)] with h a b
  obtain ⟨c,_,w⟩ := t h a b
  filter_upwards [(w (ρ/8) (by positivity)).eventually (ge_mem_nhds (by positivity : 0 < ρ/4))]
    with n e
  intro v
  let U := lawOfGraphs Z n
  let F := (Z n).windowFailure D E (allBalls D E) {l} h (ρ/4) (ρ/8) c
  have q : U.mean (fun g => (Z n).nearestCost D E g (v g) l h) ≤ ρ/2 + 2 * U.prob F := by
    rw [← U.avg_const (ρ/2),Law.prob,← Law.mean_const_mul,← Law.mean_add]
    apply U.mono
    intro g
    split
    · rw [mul_one]
      exact ((Z n).nearest_range D E g (v g) l h).2.trans (le_add_of_nonneg_left (by positivity))
    next hn =>
      have z : (Z n).badFraction D E (allBalls D E) g (v g) l h (ρ/4) ≤ ρ/8 :=
        le_of_not_gt fun u => hn ⟨_,l,rfl,.inr u⟩
      linarith [(Z n).nearest_le D E g (v g) l h (show 0 < ρ/4 by positivity)]
  have f : U.prob F ≤ ρ/4 := e
  exact q.trans (by linarith)

end Types.Parts
end GaussianWave

end

/-!
# The scale-one criterion

For nonnegative bounded quantities the nested eventual bounds below
express the iterated upper limits. The cutoff is chosen first, then the
width and finally the graph size. Bases can depend on width and graph.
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

variable (Z : ℕ → B.Parts) (u : ℝ → ∀ n g, (Z n).Modes g) (l : ℝ)

def TailCondition : Prop :=
  ∀ t : ℝ, 0 < t → ∀ᶠ M : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
    (lawOfGraphs Z n).mean (fun g => (Z n).windowTail g (u h n g) l h M) ≤ t

variable (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (r : D.IsRegular l) (a : TailCondition Z u l)
include grow r a

theorem mean_unit_small {t : ℝ} (p : 0 < t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (lawOfGraphs Z n).mean (fun g => (Z n).unitCost D E g (u h n g) l h) ≤ t := by
  obtain ⟨C,c,s⟩ := scale_modulus D E r (show 0 < t/3 by positivity)
  obtain ⟨M,m,b⟩ := ((eventually_ge_atTop (0:ℝ)).and (a ((t/3)/C) (by positivity))).exists
  let K := 1 + C*(2*cutBound M)
  have k : 0 < K := by have := cut_pos m; unfold K; positivity
  filter_upwards [b,nearest_small D E Z grow r (show 0 < (t/3)/K by positivity)] with h x y
  filter_upwards [x,y] with n e j
  let U := lawOfGraphs Z n
  have w := U.mono fun g => (Z n).cost_bound D E g (u h n g) h r
    (show 0 < t/3 by positivity) c m s
  rw [Law.mean_add,Law.mean_add,Law.avg_const,Law.mean_const_mul,Law.mean_const_mul] at w
  have v := (le_div_iff₀' c).mp e
  have z := (le_div_iff₀' k).mp (j (u h n))
  unfold K at z
  exact w.trans (by linarith)

/-- The two terms are the probability over graph and random index, and the
graph probability for the actual averaged probability measures. Both are
zero on empty windows. The statement permits a different basis per graph. -/
theorem scale_one {ε : ℝ} (e : 0 < ε) :
    ∀ t : ℝ, 0 < t → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (lawOfGraphs Z n).mean (fun g => (Z n).selectionRisk D E g (u h n g) l h ε) +
      (lawOfGraphs Z n).prob (fun g => (Z n).mixtureFailure D E g (u h n g) l h ε) ≤ t := by
  intro t p
  filter_upwards [mean_unit_small D E Z u l grow r a (show 0 < ε*t/2 by positivity)] with h q
  filter_upwards [q] with n b
  have w := (lawOfGraphs Z n).mono fun g => (Z n).two_risks D E g (u h n g) l h ε
  rw [Law.mean_const_mul,Law.mean_add,Law.mean_const_mul] at w
  rw [Law.prob]
  apply le_of_mul_le_mul_left _ e
  exact w.trans (by linarith)

end Types.Parts
end GaussianWave

end

/-!
# The tail hypothesis as a root integral under the averaged empirical law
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

open Sampling

variable (g : Shuffle P.color) (u : P.Modes g) (l h : ℝ)

def averagedLaw (q : 0 < P.rankShare g u l h) : Profiles D E :=
  mixture D E (P.windowWeight g u l h q) (P.modeLaw D E g u)

def weightedRootIntegral (k : ℕ) (F : ℝ → ℝ) (L : Profiles D E) :=
  ∑ i, B.w i * ∫ z : Vec (card (region D E k i)), F (z (centerIndex D E k i)) ∂(L k i : Measure _)

theorem weighted_empirical (k : ℕ) (f : P.Site → ℝ) (F : ℝ → ℝ) :
    weightedRootIntegral D E k F (P.empirical D E g f) = P.roots.mean (fun v => F (f v)) := by
  have e (i : I) : (∫ z : Vec (card (region D E k i)), F (z (centerIndex D E k i))
      ∂(P.empirical D E g f k i : Measure _)) =
      (∑ v, F (f ⟨i,v⟩)) / (P.n i:ℝ) := by
    change (∫ z : Vec (card (region D E k i)), F (z (centerIndex D E k i))
      ∂((uniformImage (P.fresh_total D E k i) (P.freshBall D E k i g f)) : Measure _)) = _
    rw [uniform_integral,LawUniform_prod (P.root_pos i) (P.fresh_pos D E k i)]
    have u (z : Fin (P.n i) × P.FreshTable D E k i) :
        P.freshBall D E k i g f z (centerIndex D E k i) = f ⟨i,z.1⟩ := by
      simp only [freshBall,centerIndex,Function.comp_apply,Equiv.symm_apply_apply,markedTrace]
      exact congrArg f (marked_root _ _ _)
    simp_rw [u]
    rw [Law.avg_const,Law.mean_uniform,card_fin]
  unfold weightedRootIntegral
  simp_rw [e]
  rw [roots,Law.mean_uniform,P.sites,Fintype.sum_sigma,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have a := B.positive i
  have b : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  rw [P.ratio]
  field_simp

theorem weighted_average (q : 0 < P.rankShare g u l h) (k : ℕ) (F : ℝ → ℝ) :
    weightedRootIntegral D E k F (P.averagedLaw D E g u l h q) =
      (P.windowWeight g u l h q).mean (fun j =>
        P.roots.mean (fun v => F (P.rescale g u j v))) := by
  let Q := P.windowWeight g u l h q
  have b (j : P.Site) (i : I) : Integrable
      (fun z : Vec (card (region D E k i)) => F (z (centerIndex D E k i)))
      (P.modeLaw D E g u j k i : Measure _) := by
    unfold modeLaw empirical freshObserved uniformImage
    apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr
      (Nat.cast_ne_zero.mpr (P.fresh_total D E k i).ne'))
    exact integrable_finset_sum_measure.mpr fun _ _ => integrable_dirac (by finiteness)
  simp_rw [← P.weighted_empirical D E g k _ F]
  unfold weightedRootIntegral averagedLaw
  change _ = ∑ j, Q.p j * ∑ i, B.w i *
    ∫ z : Vec (card (region D E k i)), F (z (centerIndex D E k i)) ∂(P.modeLaw D E g u j k i : Measure _)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => Q.p j * (B.w i *
    ∫ z : Vec (card (region D E k i)), F (z (centerIndex D E k i)) ∂(P.modeLaw D E g u j k i : Measure _)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [mixture_integral D E Q (P.modeLaw D E g u) k i _ (fun j => b j i)]
  unfold Law.mean
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _)

theorem windowTail_eq (q : 0 < P.rankShare g u l h) (k : ℕ) (M : ℝ) :
    P.windowTail g u l h M = weightedRootIntegral D E k (tailSquare M)
      (P.averagedLaw D E g u l h q) := by
  rw [windowTail,dif_pos q,weighted_average]
  rfl

theorem window_average_comparison (q : 0 < P.rankShare g u l h) {ε : ℝ} (a : 0 < ε) :
    localDistance D E (P.averagedLaw D E g u l h q)
      (mixture D E (P.windowWeight g u l h q) (scaledFamily D E (P.modeLaw D E g u) l)) ≤
        ε + 2 * P.badFraction D E (allBalls D E) g u l h ε := by
  rw [averagedLaw,mixture_blend]
  exact P.window_error D E g u l h q a

end Types.Parts
end GaussianWave

end
