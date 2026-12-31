import GaussianWave.Typicality
import Mathlib.Topology.MetricSpace.Gluing

/-!
# Arbitrary real eigenbases, including rotations in repeated eigenspaces
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

structure RealBasis (M : Matrix ι ι ℝ) where
  U : unitaryGroup ι ℝ
  energy : ι → ℝ
  spec : M = U.val * diagonal energy * star U.val

namespace RealBasis
variable (b : RealBasis M)

def canonical (h : M.IsHermitian) : RealBasis M :=
  ⟨h.eigenvectorUnitary,h.eigenvalues,h.spectral_theorem⟩

def vec (i : ι) := fun v => b.U.val v i

theorem unit (i : ι) : ∑ v, b.vec i v ^ 2 = 1 := by
  have q := congrArg (fun A : Matrix ι ι ℝ => A i i) (unitary.coe_star_mul_self b.U)
  simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_apply,transpose_apply,one_apply_eq,vec,pow_two] using q

theorem right : M * b.U.val = b.U.val * diagonal b.energy := by
  calc M * b.U.val = (b.U.val * diagonal b.energy * star b.U.val) * b.U.val :=
          congrArg (· * b.U.val) b.spec
       _ = _ := by rw [Matrix.mul_assoc,unitary.coe_star_mul_self,mul_one]

theorem equation (i : ι) : M *ᵥ b.vec i = b.energy i • b.vec i := by
  funext v
  change (M * b.U.val) v i = _
  rw [b.right,mul_diagonal]
  exact mul_comm _ _

def apply (f : ℝ → ℝ) := b.U.val * diagonal (fun i => f (b.energy i)) * star b.U.val

theorem left : star b.U.val * M = diagonal b.energy * star b.U.val := by
  calc star b.U.val * M = star b.U.val * (b.U.val * diagonal b.energy * star b.U.val) :=
          congrArg (star b.U.val * ·) b.spec
       _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,unitary.coe_star_mul_self,one_mul]

theorem intertwine (c : RealBasis M) (f : ℝ → ℝ) :
    diagonal (fun i => f (b.energy i)) * (star b.U.val * c.U.val) =
    (star b.U.val * c.U.val) * diagonal (fun i => f (c.energy i)) := by
  have q : diagonal b.energy * (star b.U.val * c.U.val) =
      (star b.U.val * c.U.val) * diagonal c.energy := by
    rw [← Matrix.mul_assoc,← b.left,Matrix.mul_assoc,c.right,Matrix.mul_assoc]
  ext i j
  have p := congrArg (fun A : Matrix ι ι ℝ => A i j) q
  simp only [diagonal_mul,mul_diagonal,mul_comm _ (c.energy j)] at p ⊢
  by_cases e : (star b.U.val * c.U.val) i j = 0
  · simp [e]
  rw [mul_right_cancel₀ e p,mul_comm]

theorem independent (c : RealBasis M) (f : ℝ → ℝ) : b.apply f = c.apply f := by
  have d (w : unitaryGroup ι ℝ) : w.val * star w.val = 1 := unitary.coe_mul_star_self w
  have u : b.apply f * c.U.val = c.apply f * c.U.val := by
    unfold apply
    rw [Matrix.mul_assoc,Matrix.mul_assoc _ (star c.U.val),unitary.coe_star_mul_self,
      mul_one,Matrix.mul_assoc,b.intertwine,← Matrix.mul_assoc,← Matrix.mul_assoc,
      d,one_mul]
  simpa only [Matrix.mul_assoc,d,mul_one] using
    congrArg (· * star c.U.val) u

theorem trace (f : ℝ → ℝ) : (b.apply f).trace = ∑ i, f (b.energy i) := by
  rw [apply,trace_mul_comm,← Matrix.mul_assoc,unitary.coe_star_mul_self,one_mul,trace_diagonal]

theorem histogram (c : RealBasis M) (f : ℝ → ℝ) :
    ∑ i, f (b.energy i) = ∑ i, f (c.energy i) := by
  rw [← b.trace,← c.trace,b.independent c]

end RealBasis
end GaussianWave

end

/-!
# Vanishing mass near finitely many regular energies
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

abbrev Modes (g : Shuffle P.color) := RealBasis (P.matrix (P.draw g))

theorem mode_mean (g : Shuffle P.color) (b : P.Modes g) (f : ℝ → ℝ) :
    P.roots.mean (fun i => f (b.energy i)) = P.spectralAverage g f := by
  rw [spectralAverage,roots,Law.mean_uniform,Law.mean_uniform,
    b.histogram (RealBasis.canonical (P.hermitian (P.draw g)))]
  rfl

open Warming
theorem boundary_vanish {l : ℝ} (h : D.IsRegular l) :
    Tendsto (fun m => D.spectralValue E (window l (height m))) atTop (𝓝 0) := by
  have u (i : I) :
      Tendsto (fun m => B.w i * (height m * (D.fullG l (height m) (D.root E i)).im))
        atTop (𝓝 0) := by
    have v : Tendsto (fun m => (D.fullG l (height m) (D.root E i)).im) atTop
        (𝓝 (D.covariance l (D.root E i) (D.root E i))) :=
      (h.2.data.covariance_limit E _ _).comp down
    simpa only [zero_mul,mul_zero] using (down.mono_right nhdsWithin_le_nhds |>.mul v).const_mul (B.w i)
  simp_rw [D.window_value E l (pos _)]
  simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => u i)

variable (F : Finset ℝ)

def envelope (m : ℕ) (x : ℝ) := ∑ l ∈ F, 2 * window l (height m) x

theorem envelope_nonneg (m : ℕ) (x : ℝ) : 0 ≤ envelope F m x :=
  Finset.sum_nonneg fun l _ => mul_nonneg (by norm_num) (window_pos l (pos m) x).le

theorem envelope_large (m : ℕ) (x : ℝ)
    (u : ∃ l ∈ F, |x-l| < height m) : 1 ≤ envelope F m x := by
  obtain ⟨l,r,t⟩ := u
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun l => 2 * window l (height m) x)
    (fun y _ => mul_nonneg (by norm_num) (window_pos y (pos m) x).le) r)
  change 1 ≤ 2 * window l (height m) x
  rw [window,← mul_div_assoc,le_div_iff₀ (by have := pos m; positivity)]
  nlinarith [sq_abs (x-l),sq_nonneg (|x-l|),abs_nonneg (x-l)]

theorem envelope_mean (m : ℕ) :
    (draws P.color).mean (fun g => P.spectralAverage g (envelope F m)) =
      ∑ l ∈ F, 2 * (draws P.color).mean
        (fun g => P.spectralAverage g (window l (height m))) := by
  have e (g : Shuffle P.color) : P.spectralAverage g (envelope F m) =
      ∑ l ∈ F, 2 * P.spectralAverage g (window l (height m)) := by
    unfold spectralAverage
    simp_rw [← smul_eq_mul (a := (2:ℝ)),← map_smul,← map_sum]
    congr 1
    funext i
    simp [envelope]
  simp_rw [e,← smul_eq_mul (a := (2:ℝ)),← map_smul,← map_sum]
  congr 1
  funext i
  simp

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)

include E grow in
theorem negligible (h : ∀ l ∈ F, D.IsRegular l) {δ : ℝ} (p : 0 < δ) :
    ∃ m, ∀ᶠ n in atTop, (draws (Z n).color).mean
      (fun g => (Z n).spectralAverage g (envelope F m)) < δ := by
  have u := tendsto_finset_sum F fun l hl => (boundary_vanish D E (h l hl)).const_mul 2
  simp only [mul_zero,Finset.sum_const_zero] at u
  obtain ⟨m,r⟩ := (u.eventually (gt_mem_nhds p)).exists
  refine ⟨m,?_⟩
  simp_rw [envelope_mean]
  exact (tendsto_finset_sum F fun l _ =>
    (spectral_expectation D E Z grow _ (continuous_window l (pos m))).const_mul 2).eventually
      (gt_mem_nhds r)

end Types.Parts
end GaussianWave

end

/-!
# Means of invariant solutions and the finite exceptional set
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

open MeasureTheory
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} (E : Expanding B) (X : Process D)

def Types.meanOperator (B : Types I) : Module.End ℝ (I → ℝ) where
  toFun m i := ∑ j, m (B.dst i j)
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' a x := by ext; simp [Finset.mul_sum]

def Expanding.finiteObstacles : Set ℝ :=
  E.excluded ∪ {l | B.meanOperator.HasEigenvalue l}

theorem Expanding.obstacles_finite : E.finiteObstacles.Finite :=
  E.excluded_finite.union B.meanOperator.finite_hasEigenvalue

namespace Process

def partMean (i : I) := ∫ z, z (D.root E i) ∂X.μ

theorem mean_typed (x : V) : (∫ z, z x ∂X.μ) = X.partMean E (D.ty x) := by
  have q := congrArg (fun μ : Measure (Labels (B.deg (D.ty x))) =>
    ∫ z, z none ∂μ) (X.same_star (x := x) rfl (D.root_type E (D.ty x)))
  dsimp only [starLaw] at q
  rw [integral_map (measurable_restrictLabels _).aemeasurable
    (measurable_pi_apply _).aestronglyMeasurable,
    integral_map (measurable_restrictLabels _).aemeasurable
    (measurable_pi_apply _).aestronglyMeasurable] at q
  exact q

theorem mean_equation {l : ℝ} (h : X.SolutionL2 l) :
    B.meanOperator (X.partMean E) = l • X.partMean E := by
  have u (x : V) : B.meanOperator (X.partMean E) (D.ty x) = (l • X.partMean E) (D.ty x) := by
    have q := integral_congr_ae (μ := X.μ)
      (f := fun z => ∑ i, z (D.nbr x i)) (g := fun z => l * z x)
      (h.equation.mono (fun _ t => t x))
    rw [integral_finset_sum _ (fun i _ => (h.square (D.nbr x i)).integrable (by norm_num)),
      integral_const_mul] at q
    simp_rw [X.mean_typed E,D.nbr_ty] at q
    exact q
  funext i
  obtain ⟨x,rfl⟩ := D.types_onto E i
  exact u x

theorem center_off {l : ℝ} (h : X.SolutionL2 l) (p : l ∉ E.finiteObstacles) :
    X.CenteredSolution l := by
  have a : X.partMean E = 0 := by
    by_contra r
    exact p (.inr (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (X.mean_equation E h),r⟩))
  exact ⟨fun x => by rw [X.mean_typed E,a]; rfl,h.square,h.equation⟩

end Process
end GaussianWave

end

/-!
# Reading stars under the empirical cover and under a weak limit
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

open MeasureTheory Sampling

abbrev Profiles := ∀ k, Obs D E k
def profile (X : Process D) : Profiles D E := fun k => target D E k X
def empirical (g : Shuffle P.color) (f : P.Site → ℝ) : Profiles D E :=
  fun k => P.freshObserved D E k g f

variable (i : I)

def embedStar (j : GaussianWave.Site (B.deg i)) : region D E 1 i :=
  ⟨D.site (D.root_type E i) j, by
    cases j with
    | none => exact (D.depth_self _).le.trans (Nat.zero_le _)
    | some v => exact (D.depth_adj (D.slots (D.root_type E i) v).property).le⟩

def extractStar (x : Vec (card (region D E 1 i))) : Labels (B.deg i) :=
  fun j => x (equivFin _ (embedStar D E i j))

theorem extract_cont : Continuous (extractStar D E i) := continuous_pi fun _ => continuous_apply _

def starImage (g : Shuffle P.color) (f : P.Site → ℝ)
    (z : Fin (P.n i) × P.FreshTable D E 1 i) :=
  extractStar D E i (P.freshBall D E 1 i g f z)

theorem star_reading (g : Shuffle P.color) (f : P.Site → ℝ)
    (z : Fin (P.n i) × P.FreshTable D E 1 i) (j : GaussianWave.Site (B.deg i)) :
    P.starImage D E i g f z j = f (P.markedTrace D E 1 i g z.1 z.2 (embedStar D E i j)) := by
  simp only [starImage,extractStar,freshBall,Function.comp_apply,Equiv.symm_apply_apply]

theorem star_center (g : Shuffle P.color) (f : P.Site → ℝ)
    (z : Fin (P.n i) × P.FreshTable D E 1 i) :
    P.starImage D E i g f z none = f ⟨i,z.1⟩ := by
  rw [star_reading]
  unfold markedTrace
  exact congrArg f (marked_root _ _ _)

theorem Cover.equation {P : B.Parts} {Q : Pairing P.Port} (L : P.Cover D Q)
    {f : P.Site → ℝ} {l : ℝ} (e : P.matrix Q *ᵥ f = l • f)
    {x : V} (p : D.ty x = i) : Solution l (restrictLabels (D.site p) (f ∘ L.map)) := by
  subst i
  have q := congrFun e (L.map x)
  rw [P.action,← (L.localSlots x).sum_comp (fun j => f (P.peer Q (L.map x) j))] at q
  simp_rw [L.peer_at] at q
  exact q

theorem star_exact (g : Shuffle P.color) (f : P.Site → ℝ) {l : ℝ}
    (e : P.matrix (P.draw g) *ᵥ f = l • f) (z : Fin (P.n i) × P.FreshTable D E 1 i) :
    Solution l (P.starImage D E i g f z) := by
  let L := markedCover g (P.chart D ⟨i,z.1⟩ (D.root_type E i)) (P.expandTable D E 1 i z.2)
  rw [show P.starImage D E i g f z = restrictLabels (D.site (D.root_type E i)) (f ∘ L.map)
    from funext (P.star_reading D E i g f z)]
  exact L.equation D i e (D.root_type E i)

def testMean (g : Shuffle P.color) (f : P.Site → ℝ) (w : Labels (B.deg i) → ℝ) :=
  (Law.uniform (P.fresh_total D E 1 i)).mean (fun z => w (P.starImage D E i g f z))

theorem star_limit {Z : ℕ → B.Parts} {g : ∀ n, Shuffle (Z n).color}
    {f : ∀ n, (Z n).Site → ℝ} {X : Process D}
    (t : Tendsto (fun n => (Z n).empirical D E (g n) (f n)) atTop (𝓝 (profile D E X)))
    (w : Labels (B.deg i) → ℝ) (c : Continuous w) {M : ℝ} (u : ∀ z, w z ∈ Set.Icc (0:ℝ) M) :
    Tendsto (fun n => (Z n).testMean D E i (g n) (f n) w) atTop
      (𝓝 (∫ z, w z ∂X.starLaw (D.root_type E i))) := by
  let F := w ∘ extractStar D E i
  let W := BoundedContinuousFunction.mkOfBound (⟨F,c.comp (extract_cont D E i)⟩ :
    C(Vec (card (region D E 1 i)),ℝ)) M (by
      intro x y
      change dist (F x) (F y) ≤ M
      rw [Real.dist_eq,abs_le]
      have a : F x ∈ Set.Icc (0:ℝ) M := u _
      have b : F y ∈ Set.Icc (0:ℝ) M := u _
      constructor <;> linarith [a.1,a.2,b.1,b.2])
  have q := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t 1) i) W
  change Tendsto (fun n => ∫ z, F z ∂((uniformImage ((Z n).fresh_total D E 1 i) ((Z n).freshBall D E 1 i (g n) (f n))) : Measure _)) atTop (𝓝 (∫ z, F z ∂regionLaw X (region D E 1 i))) at q
  simp_rw [uniform_integral,reg_eq] at q
  rw [integral_map (measurable_restrictLabels _).aemeasurable
    (c.comp (extract_cont D E i)).aestronglyMeasurable] at q
  rw [Process.starLaw,integral_map (measurable_restrictLabels _).aemeasurable c.aestronglyMeasurable]
  have p (z : V → ℝ) :
      (w ∘ extractStar D E i) (restrictLabels (orderOfSet (region D E 1 i)) z) =
        w (restrictLabels (D.site (D.root_type E i)) z) := by
    apply congrArg w
    funext j
    simp [extractStar,orderOfSet,restrictLabels,embedStar]
  simp_rw [p] at q
  exact q

end Types.Parts
end GaussianWave

end

/-!
# The surviving second moment can be less than one
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

open MeasureTheory

theorem truncate_limit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (h : Measurable f) {C : ℝ}
    (q : ∀ n : ℕ, (∫ z, min (f z ^ 2) (n:ℝ) ∂μ) ≤ C) :
    MemLp f 2 μ ∧ Tendsto (fun n : ℕ => ∫ z, min (f z ^ 2) (n:ℝ) ∂μ) atTop
      (𝓝 (∫ z, f z ^ 2 ∂μ)) := by
  let w (n : ℕ) (z : Ω) := min (f z ^ 2) (n:ℝ)
  have p (n : ℕ) (z : Ω) : 0 ≤ w n z := by unfold w; positivity
  have m (n) : Measurable (w n) := (h.pow_const _).min measurable_const
  have t (n) : Integrable (w n) μ :=
    .of_bound (m n).aestronglyMeasurable n (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (p n z)]; exact min_le_right _ _)
  have a (z) : Monotone (fun n => w n z) := fun _ _ u => min_le_min le_rfl (Nat.cast_le.mpr u)
  have b (z) : ∃ n, w n z = f z^2 := by
    obtain ⟨n,u⟩ := exists_nat_ge (f z^2)
    exact ⟨n,min_eq_left u⟩
  have r : Integrable (fun z => f z ^ 2) μ := by
    refine ⟨(h.pow_const _).aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
    have e (z) : ENNReal.ofReal ‖f z^2‖ = ⨆ n, ENNReal.ofReal (w n z) := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      obtain ⟨n,u⟩ := b z
      exact le_antisymm (le_iSup_of_le n (by rw [u]))
        (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    simp_rw [e]
    rw [lintegral_iSup (fun n => (m n).ennreal_ofReal)
      (fun _ _ l z => ENNReal.ofReal_le_ofReal (a z l))]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := C))
    rw [← ofReal_integral_eq_lintegral_ofReal (t n) (.of_forall (p n))]
    exact ENNReal.ofReal_le_ofReal (q n)
  refine ⟨(memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr r,
    integral_tendsto_of_tendsto_of_monotone t r (.of_forall a) (.of_forall ?_)⟩
  intro z
  exact tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (f z ^ 2))).mono fun _ u => (min_eq_left u).symm)

open Config.Numbering
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

theorem root_test (g : Shuffle P.color) (f : P.Site → ℝ) (w : ℝ → ℝ) :
    ∑ i, B.w i * P.testMean D E i g f (fun z => w (z none)) =
      P.roots.mean (fun v => w (f v)) := by
  have e (i) : P.testMean D E i g f (fun z => w (z none)) =
      (∑ v, w (f ⟨i,v⟩)) / (P.n i:ℝ) := by
    rw [testMean,LawUniform_prod (P.root_pos i) (P.fresh_pos D E 1 i)]
    simp_rw [star_center]
    rw [Law.avg_const,Law.mean_uniform,card_fin]
  simp_rw [e]
  rw [roots,Law.mean_uniform,P.sites,Fintype.sum_sigma,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have a := B.positive i
  have b : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  rw [P.ratio]
  field_simp

theorem square_bound {Z : ℕ → B.Parts} {g : ∀ n, Shuffle (Z n).color}
    {f : ∀ n, (Z n).Site → ℝ} {X : Process D}
    (t : Tendsto (fun n => (Z n).empirical D E (g n) (f n)) atTop (𝓝 (profile D E X)))
    (m : ∀ n, (Z n).roots.mean (fun v => (f n v)^2) ≤ 1) (k : ℕ) :
    ∑ i, B.w i * (∫ z, min (z (D.root E i)^2) (k:ℝ) ∂X.μ) ≤ 1 := by
  let w (x : ℝ) := min (x^2) (k:ℝ)
  have u (i) := (star_limit D E i t (fun z => w (z none)) (by unfold w; fun_prop)
    (M := k) (fun z => ⟨by unfold w; positivity,min_le_right _ _⟩)).const_mul (B.w i)
  have q := tendsto_finset_sum Finset.univ (fun i _ => u i)
  simp_rw [root_test] at q
  have e (i : I) : (∫ z, w (z none) ∂X.starLaw (D.root_type E i)) =
      ∫ z, w (z (D.root E i)) ∂X.μ := by
    rw [Process.starLaw,integral_map (measurable_restrictLabels _).aemeasurable
      (Measurable.aestronglyMeasurable (by unfold w; fun_prop))]
    rfl
  simp_rw [e] at q
  exact le_of_tendsto q (.of_forall fun n => ((Z n).roots.mono fun _ => min_le_left _ _).trans (m n))

theorem square_limit {Z : ℕ → B.Parts} {g : ∀ n, Shuffle (Z n).color}
    {f : ∀ n, (Z n).Site → ℝ} {X : Process D}
    (t : Tendsto (fun n => (Z n).empirical D E (g n) (f n)) atTop (𝓝 (profile D E X)))
    (m : ∀ n, (Z n).roots.mean (fun v => (f n v)^2) ≤ 1) :
    (∀ x : V, MemLp (fun z => z x) 2 X.μ) ∧ X.rootSecond E ≤ 1 := by
  have u (i : I) (k : ℕ) :
      (∫ z, min (z (D.root E i)^2) (k:ℝ) ∂X.μ) ≤ 1 / B.w i := by
    rw [le_div_iff₀ (B.positive i),mul_comm]
    exact le_trans (Finset.single_le_sum (f := fun j => B.w j *
      (∫ z, min (z (D.root E j)^2) (k:ℝ) ∂X.μ))
      (fun j _ => mul_nonneg (B.positive j).le (integral_nonneg (fun z => by positivity)))
      (Finset.mem_univ i)) (square_bound D E t m k)
  have v (i) := truncate_limit (measurable_pi_apply _) (u i)
  refine ⟨?_,le_of_tendsto (tendsto_finset_sum Finset.univ fun i _ =>
    (v i).2.const_mul (B.w i)) (.of_forall (square_bound D E t m))⟩
  intro x
  have a {y : V} {i : I} (h : D.ty y = i) :
      MemLp (fun z => z none) 2 (X.starLaw h) ↔ MemLp (fun z => z y) 2 X.μ :=
    memLp_map_measure_iff (measurable_pi_apply _).aestronglyMeasurable
      (measurable_restrictLabels _).aemeasurable
  rw [← a (y := x) rfl,X.same_star rfl (D.root_type E (D.ty x)),a]
  exact (v _).1

end Types.Parts
end GaussianWave

end

/-!
# Passing the eigenvector equation to weak limits with varying energy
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

open MeasureTheory

def residual {d : ℕ} (l : ℝ) (z : Labels d) : ℝ :=
  min (|(∑ j, z (some j)) - l * z none| / (1 + |z none|)) 1

theorem residual_range {d : ℕ} (l : ℝ) (z : Labels d) :
    residual l z ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold residual; positivity,min_le_right _ _⟩

theorem residual_small {d : ℕ} {l a : ℝ} {z : Labels d} (h : Solution a z) :
    residual l z ≤ |a-l| := by
  unfold residual
  apply (min_le_left _ _).trans
  rw [show (∑ j, z (some j)) = a * z none from h,← sub_mul,abs_mul,
    div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)

theorem star_equation {Z : ℕ → B.Parts} {g : ∀ n, Shuffle (Z n).color}
    {f : ∀ n, (Z n).Site → ℝ} {X : Process D} {a : ℕ → ℝ} {l : ℝ}
    (t : Tendsto (fun n => (Z n).empirical D E (g n) (f n)) atTop (𝓝 (profile D E X)))
    (q : Tendsto a atTop (𝓝 l))
    (m : ∀ n, (Z n).matrix ((Z n).draw (g n)) *ᵥ f n = a n • f n) (i : I) :
    ∀ᵐ z ∂X.starLaw (D.root_type E i), Solution l z := by
  let μ := X.starLaw (D.root_type E i)
  have c : Continuous (residual (d := B.deg i) l) := by
    unfold residual
    exact Continuous.min (Continuous.div (by fun_prop) (by fun_prop)
      (fun _ => by positivity)) continuous_const
  have u := star_limit D E i t (residual l) c (residual_range l)
  have b := (q.sub_const l).abs
  rw [sub_self,abs_zero] at b
  have r : (∫ z, residual l z ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg fun z => (residual_range _ z).1)
    apply le_of_tendsto_of_tendsto u b
    filter_upwards with n
    rw [testMean,← (Law.uniform ((Z n).fresh_total D E 1 i)).avg_const |a n - l|]
    exact Law.mono _ (fun z => residual_small ((Z n).star_exact D E i _ _ (m n) z))
  have j : Integrable (residual l) μ := .of_bound c.aestronglyMeasurable 1
    (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (residual_range _ _).1]
      exact (residual_range _ z).2)
  have p := (integral_eq_zero_iff_of_nonneg_ae
    (.of_forall (fun z => (residual_range _ z).1)) j).mp r
  filter_upwards [p] with z w
  by_contra e
  have s : (∑ j, z (some j)) ≠ l * z none := e
  have x : 0 < |(∑ j, z (some j)) - l * z none| := abs_pos.mpr (sub_ne_zero.mpr s)
  exact (ne_of_gt (show 0 < residual l z by unfold residual; positivity)) w

theorem mode_limit {Z : ℕ → B.Parts} {g : ∀ n, Shuffle (Z n).color}
    {f : ∀ n, (Z n).Site → ℝ} {X : Process D} {a : ℕ → ℝ} {l : ℝ}
    (t : Tendsto (fun n => (Z n).empirical D E (g n) (f n)) atTop (𝓝 (profile D E X)))
    (q : Tendsto a atTop (𝓝 l))
    (m : ∀ n, (Z n).matrix ((Z n).draw (g n)) *ᵥ f n = a n • f n)
    (s : ∀ n, (Z n).roots.mean (fun v => (f n v)^2) ≤ 1) :
    X.SolutionL2 l ∧ X.rootSecond E ≤ 1 := by
  have r := square_limit D E t s
  refine ⟨⟨r.1,?_⟩,r.2⟩
  haveI := D.countable
  apply ae_all_iff.mpr
  intro x
  have c := star_equation D E t q m (D.ty x)
  rw [← X.same_star (x := x) rfl (D.root_type E (D.ty x)),Process.starLaw] at c
  have b : MeasurableSet {z : Labels (B.deg (D.ty x)) | Solution l z} := by
    unfold Solution
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  exact (ae_map_iff (measurable_restrictLabels _).aemeasurable b).mp c

end Types.Parts
end GaussianWave

end

/-!
# Persistent support of a random set

A neighborhood must have non-vanishing hitting probabilities along
some subsequence. No measurable selection of a vector is needed.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

namespace Sampling
variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    {Z : Type} [TopologicalSpace Z]
    (U : ∀ n, Law (Ω n)) (R : ∀ n, Ω n → Z → Prop)

def hits (W : Set Z) (n : ℕ) (g : Ω n) := ∃ y ∈ W, R n g y

def Persistent (x : Z) :=
  ∀ W ∈ 𝓝 x, ¬ Tendsto (fun n => (U n).prob (hits R W n)) atTop (𝓝 0)

variable {U R} {x : Z}

theorem Persistent.closure (p : Persistent U R x) (W : Set Z) (h : W ∈ 𝓝 x) :
    ∃ n g, hits R W n g := by
  by_contra! q
  apply p W h
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  simp only [Law.prob,if_neg (q _ _),Law.avg_const]

theorem Persistent.choose [FrechetUrysohnSpace Z] (p : Persistent U R x) :
    ∃ (n : ℕ → ℕ) (g : ∀ j, Ω (n j)) (y : ℕ → Z),
      Tendsto y atTop (𝓝 x) ∧ ∀ j, R (n j) (g j) (y j) := by
  have e : x ∈ _root_.closure {y | ∃ n g, R n g y} := by
    apply mem_closure_iff_nhds.mpr
    intro W h
    obtain ⟨n,g,y,a,b⟩ := p.closure W h
    exact ⟨y,a,n,g,b⟩
  obtain ⟨y,b,t⟩ := mem_closure_iff_seq_limit.mp e
  change ∀ j, ∃ n g, R n g (y j) at b
  choose n g h using b
  exact ⟨n,g,y,t,h⟩

theorem compact_avoid {K : Set Z} (h : IsCompact K)
    (a : ∀ x ∈ K, ¬ Persistent U R x) :
    Tendsto (fun n => (U n).prob (hits R K n)) atTop (𝓝 0) := by
  have u (x : Z) : ∃ W ∈ 𝓝 x, x ∈ K →
      Tendsto (fun n => (U n).prob (hits R W n)) atTop (𝓝 0) := by
    by_cases e : x ∈ K
    · have r := a x e
      unfold Persistent at r
      push_neg at r
      obtain ⟨W,t,b⟩ := r
      exact ⟨W,t,fun _ => b⟩
    exact ⟨Set.univ,Filter.univ_mem,fun f => (e f).elim⟩
  choose W m b using u
  obtain ⟨J,j,c⟩ := h.elim_nhds_subcover W (fun x _ => m x)
  have t := tendsto_finset_sum Finset.univ fun v : J => fun _ => b v (j v v.property)
  rw [Finset.sum_const_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun n => (U n).prob_nonneg _) (fun n => (U n).union_bound _
      (fun v : J => hits R (W v) n) ?_)
  rintro g ⟨x,hx,r⟩
  obtain ⟨v,p,l⟩ := Set.mem_iUnion₂.mp (c hx)
  exact ⟨⟨v,p⟩,x,l,r⟩

end Sampling
end GaussianWave

end

/-!
# A conditional transfer from support of empirical laws to individual modes

Compactness and the upgrade from positive probability of hitting each
neighborhood to a ball approximation are separated from identification.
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

open MeasureTheory Sampling

def waveProfile (l s : ℝ) : Profiles D E :=
  if h : D.IsRegular l then
    profile D E ((((h.unique_wave E).exists.choose).unitWave E).dilate s)
  else fun _ _ => ⟨Measure.dirac 0,inferInstance⟩

theorem wave_identify {X : Process D} {l : ℝ} (h : D.IsRegular l)
    (u : l ∉ E.finiteObstacles) (a : X.BallLimit E) (v : X.SolutionL2 l) :
    profile D E X = waveProfile D E l (Real.sqrt (X.rootSecond E)) := by
  obtain ⟨Y,G,M,_,q⟩ := identification_of_balls D E h
  have e := (q X a).2 (fun r => u (.inl r)) (X.center_off E v u)
  have b := (h.unique_wave E).unique (h.unique_wave E).exists.choose_spec (show
    Y.Gaussian ∧ Y.Eigen (D.covariance l) from ⟨G,M⟩)
  rw [waveProfile,dif_pos h,b]
  exact congrArg (profile D E) (Process.eq_of_law e)

def Normal (f : P.Site → ℝ) : Prop := P.roots.mean (fun v => (f v)^2) ≤ 1

def ProfilesCompact : Prop :=
  ∃ K : Set (Profiles D E), IsCompact K ∧
    (∀ (P : B.Parts) g f, P.Normal f → P.empirical D E g f ∈ K) ∧
    ∀ L ∈ K, ∃ X : Process D, profile D E X = L

def labels (g : Shuffle P.color) (L : Profiles D E) :=
  ∃ f, P.Normal f ∧ L = P.empirical D E g f

def mode (g : Shuffle P.color) (z : ℝ × Profiles D E) :=
  ∃ f, P.Normal f ∧ P.matrix (P.draw g) *ᵥ f = z.1 • f ∧ z.2 = P.empirical D E g f

variable (Z : ℕ → B.Parts)
def lawOfGraphs (n : ℕ) := draws (Z n).color

def SupportUpgrade : Prop :=
  ∀ X : Process D, Persistent (lawOfGraphs Z) (fun n => (Z n).labels D E) (profile D E X) →
    X.BallLimit E

theorem persistent_mode {l : ℝ} {X : Process D}
    (a : Persistent (lawOfGraphs Z) (fun n => (Z n).mode D E) (l,profile D E X)) :
    X.SolutionL2 l ∧ X.rootSecond E ≤ 1 ∧
      Persistent (lawOfGraphs Z) (fun n => (Z n).labels D E) (profile D E X) := by
  obtain ⟨n,g,z,t,b⟩ := a.choose
  unfold mode at b
  choose f m q r using b
  have e : Tendsto (fun j => (Z (n j)).empirical D E (g j) (f j)) atTop (𝓝 (profile D E X)) :=
    t.snd_nhds.congr' (.of_forall r)
  have w := mode_limit D E (Z := fun j => Z (n j)) (g := g) (f := f) e t.fst_nhds q m
  refine ⟨w.1,w.2,?_⟩
  intro W v u
  apply a (Prod.snd ⁻¹' W) (continuous_snd.continuousAt.preimage_mem_nhds v)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun _ => Law.prob_nonneg _ _) (fun j => Law.prob_mono _ ?_)
  rintro i ⟨y,k,f',b',_,r'⟩
  exact ⟨y.2,k,f',b',r'⟩

def Accepts (Λ : Set ℝ) (A : ℝ → Profiles D E → Prop) :=
  ∀ l ∈ Λ, ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∀ᶠ z : ℝ × Profiles D E in 𝓝 (l,waveProfile D E l s), z.1 ∈ Λ → A z.1 z.2

def failure (Λ : Set ℝ) (A : ℝ → Profiles D E → Prop) (g : Shuffle P.color) :=
  ∃ z, P.mode D E g z ∧ z.1 ∈ Λ ∧ ¬ A z.1 z.2

theorem no_bad_mode (c : ProfilesCompact D E) (s : SupportUpgrade D E Z)
    {Λ : Set ℝ} (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (u : ∀ l ∈ Λ, l ∉ E.finiteObstacles) {A : ℝ → Profiles D E → Prop}
    (a : Accepts D E Λ A) :
    Tendsto (fun n => (lawOfGraphs Z n).prob ((Z n).failure D E Λ A)) atTop (𝓝 0) := by
  obtain ⟨K,h,t,p⟩ := c
  let R (n : ℕ) (g : Shuffle (Z n).color) (z : ℝ × Profiles D E) :=
    (Z n).mode D E g z ∧ z.1 ∈ Λ ∧ ¬ A z.1 z.2
  have w : ∀ z ∈ Λ ×ˢ K, ¬ Persistent (lawOfGraphs Z) R z := by
    rintro ⟨l,L⟩ ⟨hl,hL⟩ b
    obtain ⟨X,rfl⟩ := p L hL
    have d : Persistent (lawOfGraphs Z) (fun n => (Z n).mode D E) (l,profile D E X) := by
      intro W hW y
      exact b W hW (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
        (fun _ => Law.prob_nonneg _ _) (fun _ => Law.prob_mono _ fun _ ⟨z,e,v⟩ => ⟨z,e,v.1⟩))
    obtain ⟨v,e,y⟩ := persistent_mode D E Z d
    have m := wave_identify D E (r l hl) (u l hl) (s X y) v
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
  obtain ⟨f,e,_,j⟩ := a'
  exact ⟨z,⟨hz,j.symm ▸ t (Z n) g f e⟩,m,hz,q⟩

end Types.Parts
end GaussianWave

end

/-!
# Density one for every basis simultaneously, with one test across all radii

The test may use the energy of the mode. It must accept a neighborhood
of each of the scaled reference laws, relative to the specified set.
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

variable (Λ : Set ℝ) (A : ℝ → Profiles D E → Prop)
    (g : Shuffle P.color) (b : P.Modes g)

def rescale (i : P.Site) := Real.sqrt P.N • b.vec i

theorem rescale_unit (i : P.Site) : P.roots.mean (fun v => (P.rescale g b i v)^2) = 1 := by
  have a : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  simp only [roots,Law.mean_uniform,rescale,Pi.smul_apply,smul_eq_mul,mul_pow,
    Real.sq_sqrt a.le,← Finset.mul_sum,b.unit,sites,mul_one,div_self a.ne']

theorem rescale_equation (i : P.Site) :
    P.matrix (P.draw g) *ᵥ P.rescale g b i = b.energy i • P.rescale g b i := by
  rw [rescale,mulVec_smul,b.equation,smul_comm]

def modeLaw (i : P.Site) := P.empirical D E g (P.rescale g b i)

def defect := P.roots.prob (fun i => b.energy i ∈ Λ ∧ ¬ A (b.energy i) (P.modeLaw D E g b i))

theorem defect_count :
    P.defect D E Λ A g b = ((Finset.univ.filter (fun i =>
      b.energy i ∈ Λ ∧ ¬ A (b.energy i) (P.modeLaw D E g b i))).card : ℝ) / P.N := by
  rw [defect,roots,Law.prob_uniform,P.sites]
  congr 3
  ext
  simp

def away (F : Finset ℝ) (m : ℕ) := Λ ∩ {x | ∀ l ∈ F, height m ≤ |x-l|}

theorem away_compact (k : IsCompact Λ) (F : Finset ℝ) (m : ℕ) : IsCompact (away Λ F m) := by
  apply k.inter_right
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

theorem defect_le (F : Finset ℝ) (m : ℕ) :
    P.defect D E Λ A g b ≤ P.spectralAverage g (envelope F m) +
      if P.failure D E (away Λ F m) A g then 1 else 0 := by
  by_cases p : P.failure D E (away Λ F m) A g
  · rw [if_pos p,defect,Law.prob]
    refine le_trans ?_ (le_add_of_nonneg_left
      (show 0 ≤ P.spectralAverage g (envelope F m) from P.roots.mean_nonneg
        fun _ => envelope_nonneg _ _ _))
    apply le_trans _ (P.roots.avg_const 1).le
    exact P.roots.mono fun _ => by split <;> simp
  rw [if_neg p,add_zero,← P.mode_mean g b,defect,Law.prob]
  apply Law.mono
  intro i
  split
  next h =>
    apply envelope_large
    by_contra! a
    exact p ⟨(b.energy i,P.modeLaw D E g b i),
      ⟨P.rescale g b i,(P.rescale_unit g b i).le,P.rescale_equation g b i,rfl⟩,⟨h.1,a⟩,h.2⟩
  exact envelope_nonneg _ _ _

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (c : ProfilesCompact D E) (s : SupportUpgrade D E Z)
    (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l) (a : Accepts D E Λ A)

include grow c s k r a in
theorem density_expectation (b : ∀ n g, (Z n).Modes g) :
    Tendsto (fun n => (lawOfGraphs Z n).mean
      (fun g => (Z n).defect D E Λ A g (b n g))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε h
  let F := (E.obstacles_finite.inter_of_right Λ).toFinset
  have e (l) : l ∈ F ↔ l ∈ Λ ∧ l ∈ E.finiteObstacles := Set.Finite.mem_toFinset _
  obtain ⟨m,u⟩ := negligible D E F Z grow (fun l hl => r l ((e l).mp hl).1) (half_pos h)
  have v := no_bad_mode D E Z c s (away_compact Λ k F m) (fun l hl => r l hl.1)
    (fun l hl w => (not_lt.mpr (hl.2 l ((e l).mpr ⟨hl.1,w⟩))) (by simp [pos m]))
    (A := A) (fun l hl x hx => (a l hl.1 x hx).mono (fun _ p g => p g.1))
  filter_upwards [u,v.eventually (gt_mem_nhds (half_pos h))] with n u' v'
  have d := (lawOfGraphs Z n).mono (fun g => (Z n).defect_le D E Λ A g (b n g) F m)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ (lawOfGraphs Z n).mean
    (fun g => (Z n).defect D E Λ A g (b n g)) from (lawOfGraphs Z n).mean_nonneg
      (fun _ => Law.prob_nonneg _ _))]
  apply d.trans_lt
  have y := add_lt_add u' v'
  rw [add_halves] at y
  unfold Law.prob at y
  unfold lawOfGraphs at y
  rw [← map_add] at y
  exact y

include grow c s k r a in
theorem simultaneous_density {δ : ℝ} (p : 0 < δ) :
    Tendsto (fun n => (lawOfGraphs Z n).prob (fun g =>
      ∃ b : (Z n).Modes g, δ < (Z n).defect D E Λ A g b)) atTop (𝓝 0) := by
  have q (n : ℕ) (g : Shuffle (Z n).color) : ∃ b : (Z n).Modes g,
      (∃ w, δ < (Z n).defect D E Λ A g w) → δ ≤ (Z n).defect D E Λ A g b := by
    by_cases t : ∃ w, δ < (Z n).defect D E Λ A g w
    · obtain ⟨w,u⟩ := t
      exact ⟨w,fun _ => u.le⟩
    exact ⟨RealBasis.canonical ((Z n).hermitian _),fun e => (t e).elim⟩
  choose b u using q
  have v := (density_expectation D E Λ A Z grow c s k r a b).div_const δ
  rw [zero_div] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
    (fun _ => Law.prob_nonneg _ _) (fun n => ?_)
  rw [le_div_iff₀ p,mul_comm]
  exact (lawOfGraphs Z n).markov (fun _ => Law.prob_nonneg _ _) _ (u n)

end Types.Parts
end GaussianWave

end

/-!
# Lévy–Prokhorov distance on the randomly rooted typed ball

Coordinate spaces use Euclidean distance truncated at one. Distinct
root types have distance one. Each root type is weighted by B.w.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

open MeasureTheory

def cappedMetric (T : Type) [MetricSpace T] : MetricSpace T := by
  refine MetricSpace.ofDistTopology (fun x y : T => min (dist x y) 1)
    (by simp) (fun x y => by dsimp; rw [dist_comm]) ?_ ?_ ?_
  · intro x y z
    have a := dist_triangle x y z
    have b := dist_nonneg (x := x) (y := y)
    have c := dist_nonneg (x := y) (y := z)
    grind
  · intro s
    rw [Metric.isOpen_iff]
    constructor
    · intro h x hx
      obtain ⟨ε,p,u⟩ := h x hx
      refine ⟨min ε 1,lt_min p zero_lt_one,fun y a => u ?_⟩
      rw [Metric.mem_ball,dist_comm]
      grind
    intro h x hx
    obtain ⟨ε,p,u⟩ := h x hx
    refine ⟨ε,p,fun y a => u y ?_⟩
    rw [Metric.mem_ball,dist_comm] at a
    exact (min_le_left _ _).trans_lt a
  intro x y e
  apply dist_eq_zero.mp
  grind

namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) (k : ℕ)

abbrev MarkedBall := Σ i, EuclideanSpace ℝ (Fin (card (region D E k i)))

local instance markedMetric : MetricSpace (MarkedBall D E k) :=
  @cappedMetric _ Metric.Sigma.metricSpace

local instance (priority := 2000) markedSpace : MeasurableSpace (MarkedBall D E k) :=
  borel _
local instance markedBorel : BorelSpace (MarkedBall D E k) := ⟨rfl⟩

def tag (i : I) : C(Vec (card (region D E k i)),MarkedBall D E k) :=
  ⟨fun z => ⟨i,WithLp.toLp 2 z⟩,continuous_sigmaMk.comp (PiLp.continuous_toLp 2 _)⟩

def mixTypes (L : Obs D E k) : ProbabilityMeasure (MarkedBall D E k) :=
  ⟨∑ i, ENNReal.ofReal (B.w i) • (L i : Measure _).map (tag D E k i), by
    constructor
    rw [Measure.finset_sum_apply]
    simp only [Measure.smul_apply,smul_eq_mul,show ∀ i,
      ((L i : Measure _).map (tag D E k i)) Set.univ = _ from fun i => Measure.map_apply
      (tag D E k i).continuous.measurable MeasurableSet.univ,Set.preimage_univ,
      measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (B.positive i).le), B.normalized,
      ENNReal.ofReal_one]⟩

theorem mixed_integral (L : Obs D E k) (F : BoundedContinuousFunction (MarkedBall D E k) ℝ) :
    (∫ z, F z ∂(mixTypes D E k L : Measure _)) =
      ∑ i, B.w i * (∫ z, F (tag D E k i z) ∂(L i : Measure _)) := by
  change (∫ z, F z ∂(∑ i, ENNReal.ofReal (B.w i) •
    (L i : Measure _).map (tag D E k i))) = _
  rw [integral_finset_sum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure,ENNReal.toReal_ofReal (B.positive _).le,smul_eq_mul,
      integral_map (tag D E k i).continuous.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  intro i _
  exact (F.integrable _).smul_measure ENNReal.ofReal_ne_top

def ballLP (L : Profiles D E) :=
  homeomorph_probabilityMeasure_levyProkhorov (mixTypes D E k (L k))

theorem ballLP_continuous : Continuous (ballLP D E k) := by
  apply homeomorph_probabilityMeasure_levyProkhorov.continuous.comp
  apply continuous_iff_continuousAt.mpr
  intro L
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  simp only [mixed_integral]
  apply tendsto_finset_sum
  intro i _
  have c : Continuous (fun w : Profiles D E => w k i) :=
    (continuous_apply i).comp (continuous_apply k)
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (c.tendsto L) (F.compContinuous (tag D E k i))).const_mul (B.w i)

def ballDist (L M : Profiles D E) := dist (ballLP D E k L) (ballLP D E k M)

theorem ballDist_self (L : Profiles D E) : ballDist D E k L L = 0 := dist_self _

theorem ballDist_nonneg (L M : Profiles D E) : 0 ≤ ballDist D E k L M := dist_nonneg

theorem ballDist_triangle (L M N : Profiles D E) : ballDist D E k L N ≤
    ballDist D E k L M + ballDist D E k M N := dist_triangle _ _ _

theorem ballDist_continuous : Continuous (fun p : Profiles D E × Profiles D E =>
    ballDist D E k p.1 p.2) :=
  ((ballLP_continuous D E k).comp continuous_fst).dist
    ((ballLP_continuous D E k).comp continuous_snd)

end Types.Parts
end GaussianWave

end

/-!
# Comparison at each mode's own energy

The conclusion quantifies over all bases on each graph. The exceptional
count is divided by the full number of sites.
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
    (c : ProfilesCompact D E) (s : SupportUpgrade D E Z)
    (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)

def WaveContinuity : Prop :=
  ∀ b ∈ Set.Icc (0:ℝ) 1, ContinuousOn (fun l => waveProfile D E l b) Λ

variable (w : WaveContinuity D E Λ)

def Xi (j : ℕ) (l : ℝ) (L : Profiles D E) :=
  ⨅ b : Set.Icc (0:ℝ) 1, ballDist D E j L (waveProfile D E l b)

theorem Xi_le (j : ℕ) (l : ℝ) (L : Profiles D E) (b : ℝ) (h : b ∈ Set.Icc (0:ℝ) 1) :
    Xi D E j l L ≤ ballDist D E j L (waveProfile D E l b) :=
  ciInf_le (show BddBelow (Set.range (fun x : Set.Icc (0:ℝ) 1 =>
    ballDist D E j L (waveProfile D E l x))) from
      ⟨0,by rintro _ ⟨i,rfl⟩; exact ballDist_nonneg _ _ _ _ _⟩) ⟨b,h⟩

include w in
theorem near_wave {l b : ℝ} (h : l ∈ Λ) (p : b ∈ Set.Icc (0:ℝ) 1)
    (j : ℕ) {ε : ℝ} (a : 0 < ε) :
    ∀ᶠ z : ℝ × Profiles D E in 𝓝 (l,waveProfile D E l b), z.1 ∈ Λ →
      ballDist D E j z.2 (waveProfile D E z.1 b) < ε := by
  let y := (l,waveProfile D E l b)
  let S : Set (ℝ × Profiles D E) := Prod.fst ⁻¹' Λ
  have f : Tendsto Prod.fst (𝓝[S] y) (𝓝[Λ] l) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto y).mono_left nhdsWithin_le_nhds,
      self_mem_nhdsWithin⟩
  have t := (continuous_snd.tendsto y).mono_left nhdsWithin_le_nhds
    |>.prodMk_nhds ((w b p l h).tendsto.comp f)
  have u := ((ballDist_continuous D E j).tendsto _).comp t
  exact eventually_nhdsWithin_iff.mp (u.eventually (gt_mem_nhds
    ((ballDist_self D E j (waveProfile D E l b)).trans_lt a)))

def GaussianAt (j : ℕ) (ε l : ℝ) (L : Profiles D E) := Xi D E j l L ≤ ε

include w in
theorem accept_Xi (j : ℕ) {ε : ℝ} (a : 0 < ε) :
    Accepts D E Λ (GaussianAt D E j ε) := by
  intro l hl b p
  filter_upwards [near_wave D E Λ w hl p j a] with z e m
  exact (Xi_le D E j z.1 z.2 b p).trans (e m).le

include grow c s k r w in
theorem almost_all_conditional (j : ℕ) {ε δ : ℝ} (a : 0 < ε) (p : 0 < δ) :
    Tendsto (fun n => (lawOfGraphs Z n).prob (fun g => ∃ b : (Z n).Modes g,
      δ < ((Finset.univ.filter (fun i => b.energy i ∈ Λ ∧
        ε < Xi D E j (b.energy i) ((Z n).modeLaw D E g b i))).card : ℝ) / (Z n).N))
      atTop (𝓝 0) := by
  have v := simultaneous_density D E Λ _ Z grow c s k r (accept_Xi D E Λ w j a) p
  simp_rw [defect_count,GaussianAt,not_le] at v
  exact v

end Types.Parts
end GaussianWave

end

/-!
# A single scale across all radii and root types

Choose a best feasible integer resolution up to graph size. The choice
is independent of the ball radius and tolerance in the final test.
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

open Quant

def matchesThrough (l : ℝ) (L : Profiles D E) (j : ℕ) (b : ℝ) :=
  ∀ i ≤ j, ballDist D E i L (waveProfile D E l b) < (step j)⁻¹

def feasible (j : ℕ) (l : ℝ) (L : Profiles D E) :=
  ∃ b ∈ Set.Icc (0:ℝ) 1, matchesThrough D E l L j b

theorem choose_scale (N : ℕ) (l : ℝ) (L : Profiles D E) :
    ∃ b ∈ Set.Icc (0:ℝ) 1, ∀ j ≤ N, feasible D E j l L → matchesThrough D E l L j b := by
  let S := (Finset.range (N+1)).filter (fun j => feasible D E j l L)
  have e (j : ℕ) (h : j ≤ N) (v : feasible D E j l L) : j ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),v⟩
  by_cases a : S.Nonempty
  · obtain ⟨m,u,q⟩ := S.exists_max_image id a
    obtain ⟨b,p,t⟩ := (Finset.mem_filter.mp u).2
    refine ⟨b,p,fun j h v i r => ?_⟩
    have d : j ≤ m := q _ (e j h v)
    apply (t i (r.trans d)).trans_le
    apply inv_anti₀ (step_pos j)
    unfold step
    gcongr
  exact ⟨0,⟨le_rfl,zero_le_one⟩,fun j h v => (a ⟨j,e j h v⟩).elim⟩

def scaleAt (N : ℕ) (l : ℝ) (L : Profiles D E) := (choose_scale D E N l L).choose

theorem scale_range (N : ℕ) (l : ℝ) (L : Profiles D E) :
    scaleAt D E N l L ∈ Set.Icc (0:ℝ) 1 := (choose_scale D E N l L).choose_spec.1

variable (Λ : Set ℝ) (Z : ℕ → B.Parts)
    (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (c : ProfilesCompact D E) (s : SupportUpgrade D E Z)
    (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (w : WaveContinuity D E Λ)

include w in
theorem accepts_feasible (j : ℕ) : Accepts D E Λ (feasible D E j) := by
  intro l hl b p
  have v : ∀ᶠ z : ℝ × Profiles D E in 𝓝 (l,waveProfile D E l b),
      ∀ i : Fin (j+1), z.1 ∈ Λ →
        ballDist D E i z.2 (waveProfile D E z.1 b) < (step j)⁻¹ :=
    eventually_all.mpr fun i => near_wave D E Λ w hl p _ (inv_pos.mpr (step_pos j))
  filter_upwards [v] with z u a
  exact ⟨b,p,fun i h => u ⟨i,Nat.lt_succ_of_le h⟩ a⟩

def scaledAt (N : ℕ) (i : ℕ) (ε l : ℝ) (L : Profiles D E) :=
  ballDist D E i L (waveProfile D E l (scaleAt D E N l L)) ≤ ε

include grow c s k r w in
theorem one_scale_conditional (i : ℕ) {ε δ : ℝ} (a : 0 < ε) (p : 0 < δ) :
    Tendsto (fun n => (lawOfGraphs Z n).prob (fun g => ∃ b : (Z n).Modes g,
      δ < (Z n).defect D E Λ (scaledAt D E (Z n).N i ε) g b)) atTop (𝓝 0) := by
  obtain ⟨j,u,v⟩ := ((eventually_ge_atTop i).and (fine.eventually (gt_mem_nhds a))).exists
  have e := simultaneous_density D E Λ _ Z grow c s k r (accepts_feasible D E Λ w j) p
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (.of_forall fun _ => Law.prob_nonneg _ _)
  filter_upwards [grow.eventually (eventually_ge_atTop (j:ℝ))] with n h
  apply Law.prob_mono
  rintro g ⟨b,hb⟩
  refine ⟨b,hb.trans_le ?_⟩
  apply Law.prob_mono
  rintro x ⟨q,d⟩
  exact ⟨q,fun y => d (((choose_scale D E (Z n).N _ _).choose_spec.2 j
    (Nat.cast_le.mp h) y i u).le.trans v.le)⟩

end Types.Parts
end GaussianWave

end
