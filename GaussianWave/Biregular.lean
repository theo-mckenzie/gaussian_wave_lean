import GaussianWave.Superpositions
import GaussianWave.SpectralMass

/-!
# A branch test without the general finite exclusions

At nonzero energy an immediate branching neighbor can be chosen with
nonzero correlation if all neighbors branch. Alternatively the two-step
path through a degree-two type may return to the starting type. This
makes the two normalized variances equal without a correlation assumption.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory
open scoped Classical NNReal

variable {T : Type} [Fintype T] [DecidableEq T] {B : Types T} {l : ℝ}

def Types.BranchTest (B : Types T) : Prop :=
  ∃ a, 3 ≤ B.deg a ∧ ((∀ i, 3 ≤ B.deg (B.dst a i)) ∨
    ∃ i, B.deg (B.dst a i) = 2 ∧ ∀ j, B.dst (B.dst a i) j = a)

theorem StarLaws.branch_test {G : StarSystem B} (P : StarLaws G)
    (E : Expanding B) (R : G.Regular l) (x : B.BranchTest) (n : l ≠ 0) (H : P.Smooth) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ v, Spherical (P.μ v) r := by
  obtain ⟨a,d,y|⟨i,y,k⟩⟩ := x
  · let S := G.star a
    have w : ∃ i, S.a ⬝ᵥ S.b i ≠ 0 := by
      by_contra! z
      have t : S.a ⬝ᵥ (∑ i, S.b i) = S.a ⬝ᵥ (l • S.a) := congrArg _ (R a).eigenvectors
      rw [dotProduct_sum,dotProduct_smul,smul_eq_mul] at t
      simp_rw [z,Finset.sum_const_zero] at t
      let i : Fin (B.deg a) := ⟨0,by omega⟩
      exact mul_ne_zero n (self_pos (S.root_ne i)).ne' t.symm
    obtain ⟨i,v⟩ := w
    obtain ⟨j,u⟩ := B.opposite (rfl : B.dst a i = B.dst a i)
    refine P.two_branches E R H d (y i) (Chain.start rfl u) one_ne_zero (Or.inl ?_)
    simpa [combine] using v
  · obtain ⟨j,u⟩ := B.opposite (rfl : B.dst a i = B.dst a i)
    obtain ⟨m,_,p⟩ := Finset.exists_mem_ne (s := Finset.univ)
      (by rw [Finset.card_univ,Fintype.card_fin,y]; decide) j
    have c : Chain B l a i a i (-1) (0 + l*1) :=
      (Chain.start rfl u).extend y m p (k m) rfl
    exact P.two_branches E R H d d c (by simpa using n) (Or.inr rfl)

namespace Process

variable {V : Type} {D : TypedTree B V} (X Y : Process D) (E : Expanding B)
variable (h : D.IsRegular l) (M : X.CenteredSolution l) (N : Y.Eigen (D.covariance l))
    (G : Y.Gaussian) (F : Frames B l)

include h N G M in
theorem branch_stars (x : B.BranchTest) (n : l ≠ 0)
    (a : X.AllPlanes (h.2.data.boundary E) F) :
    ∃ c : ℝ, 0 < c ∧ X.SameStars (Y.dilate c) := by
  let C := h.2.data.boundary E
  let S := M.laws E C F
  exact X.scaled_stars_of_spherical Y E h M N G F
    (S.branch_test E (C.regular F) x n (M.smooth E C F a.branches))

include h N G M in
theorem branch_identification (x : B.BranchTest) (n : l ≠ 0) (p : X.BallLimit E) :
    X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ := by
  let F := E.frames l
  let Z := X.warm Y 1
  have ht : (0:ℝ) < 1 := zero_lt_one
  have m := X.heat_centered Y M (N.centered_solution E h) 1
  have u := X.warmed_noise Y E h N G (X.numbered_ordered E (X.balls_numbered E p)) M.toL2
  have z : Z.LocalFinite Y := X.warm_finite_solution Y E h N G M.toL2 ht
  have a : ∀ j, ∃ k ≥ j, (Z.levels Y E).value k ≤ 0 := by
    intro j
    refine ⟨j,le_rfl,Z.level_nonpos Y E h N G m.toL2 z j ?_⟩
    exact fun ε b => ⟨_,half_pos b,half_lt_self b,(neg_nonpos.mpr b.le).trans
      (Z.typical_entropy_of_noise Y E h N G m.toL2 z u j (half_pos b))⟩
  have f : Z.FiniteStars F := ((lemma_5_3 E h F M.toL2 N G).2.2.1 1 ht).1
  have q := X.planes_at_max Y E h N G F M.toL2 ht
    (sub_nonneg.mpr (Z.star_bound_of_levels Y E h N G F m.toL2 z f a))
  obtain ⟨s,b,e⟩ := Z.branch_stars Y E h m N G F x n q
  have y := Z.scaled_local Y (Y.regular_ref E h N G) m.square z (inv_pos.mpr b).ne'
  have r : ∀ j, ∃ k ≥ j, ((Z.dilate s⁻¹).levels Y E).value k ≤ 0 := by
    simp_rw [Z.level_scale Y E h N G m.toL2 z f (inv_pos.mpr b).ne']
    exact a
  have v := (Z.dilate s⁻¹).all_radii Y E (Y.regular_ref E h N G) y (Z.undilate Y b e) r
  have w : Z.μ = (Y.dilate s).μ := by
    have t := congrArg (fun ν => scaleLaw ν s) v
    change scaleLaw (scaleLaw Z.μ s⁻¹) s = _ at t
    rwa [scale_scale,mul_inv_cancel₀ b.ne',scale_one] at t
  exact X.scale_identification Y E h N (Real.sqrt_nonneg _)
    (X.remove_scaled_wave Y E h N G ht.le w)

include E in
theorem center_off_mean (v : X.SolutionL2 l) (u : ¬B.meanOperator.HasEigenvalue l) :
    X.CenteredSolution l := by
  have b : X.partMean E = 0 := by
    by_contra r
    exact u (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (X.mean_equation E v),r⟩)
  exact ⟨fun x => by rw [X.mean_typed E,b]; rfl,v.square,v.equation⟩

end Process

namespace Types.Parts
variable {V : Type} (D : TypedTree B V) (E : Expanding B)

def Identified (D : TypedTree B V) (E : Expanding B) (l : ℝ) :=
  ∀ X : Process D, X.BallLimit E → X.SolutionL2 l →
    profile D E X = waveProfile D E l (Real.sqrt (X.rootSecond E))

theorem identified_branch (h : D.IsRegular l) (b : B.BranchTest)
    (n : l ≠ 0) (m : ¬B.meanOperator.HasEigenvalue l) : Identified D E l := by
  intro X p v
  obtain ⟨Y,⟨G,N⟩,u⟩ := h.unique_wave E
  have e := X.branch_identification Y E h (X.center_off_mean E v m) N G b n p
  have w := u _ (h.unique_wave E).exists.choose_spec
  rw [waveProfile,dif_pos h,w]
  exact congrArg (profile D E) (Process.eq_of_law e)

end Types.Parts
end GaussianWave

end

/-!
# Passing a vanishing mean square residual to the limiting equation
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

def equationError (g : Shuffle P.color) (f : P.Site → ℝ) (a : ℝ) :=
  P.matrix (P.draw g) *ᵥ f - a • f

def meanError (g : Shuffle P.color) (f : P.Site → ℝ) (a : ℝ) :=
  P.roots.mean fun v => P.equationError g f a v ^ 2

theorem meanError_nonneg (g : Shuffle P.color) (f : P.Site → ℝ) (a : ℝ) :
    0 ≤ P.meanError g f a :=
  Law.mean_nonneg _ fun _ => sq_nonneg _

theorem star_error (i : I) (g : Shuffle P.color) (f : P.Site → ℝ) (a : ℝ)
    (z : Fin (P.n i) × P.FreshTable D E 1 i) :
    (∑ j, P.starImage D E i g f z (some j)) - a * P.starImage D E i g f z none =
      P.equationError g f a ⟨i,z.1⟩ := by
  let L := markedCover g (P.chart D ⟨i,z.1⟩ (D.root_type E i)) (P.expandTable D E 1 i z.2)
  have q : ∀ (x : V) (b : I) (p : D.ty x = b),
      (∑ j, f (L.map (D.site p (some j)))) - a * f (L.map (D.site p none)) =
        P.equationError g f a (L.map x) := by
    intro x b p
    subst b
    rw [equationError,Pi.sub_apply,P.action,← (L.localSlots x).sum_comp
      (fun j => f (P.peer (P.draw g) (L.map x) j))]
    simp_rw [L.peer_at]
    rfl
  rw [show P.starImage D E i g f z = restrictLabels (D.site (D.root_type E i)) (f ∘ L.map)
    from funext (P.star_reading D E i g f z)]
  exact (q _ _ (D.root_type E i)).trans (congrArg (P.equationError g f a) (marked_root _ _ _))

theorem mean_abs_le {Ω : Type} [Fintype Ω] (U : Law Ω) (f : Ω → ℝ) :
    U.mean (fun i => |f i|) ≤ Real.sqrt (U.mean (fun i => f i ^ 2)) := by
  let m := U.mean (fun i => |f i|)
  have h := U.mean_nonneg (f := fun i => (|f i|-m)^2) (fun i => sq_nonneg _)
  simp only [sub_sq,sq_abs,Law.mean_add,Law.mean_sub,Law.mean_mul_const,Law.mean_const_mul,
    Law.avg_const] at h
  apply Real.le_sqrt_of_sq_le
  unfold m at h
  linarith

theorem star_error_bound (i : I) (g : Shuffle P.color) (f : P.Site → ℝ) (a l : ℝ) :
    B.w i * P.testMean D E i g f (residual l) ≤
      Real.sqrt (P.meanError g f a) + B.w i * |a-l| := by
  let R := P.equationError g f a
  let T (b : I) := P.testMean D E b g R (fun z => |z none|)
  have h : B.w i * T i ≤ Real.sqrt (P.meanError g f a) := by
    have q := P.root_test D E g R abs
    refine le_trans ?_ (mean_abs_le P.roots R)
    rw [← q]
    exact Finset.single_le_sum (f := fun j => B.w j * T j)
      (fun j _ => mul_nonneg (B.positive _).le (Law.mean_nonneg _ fun _ => abs_nonneg _))
      (Finset.mem_univ i)
  apply le_trans _ (add_le_add_right h (B.w i * |a-l|))
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (B.positive _).le
  unfold T testMean
  rw [← (Law.uniform (P.fresh_total D E 1 i)).avg_const |a-l|,← Law.mean_add]
  apply Law.mono
  intro z
  dsimp only
  rw [star_center D E P i g R z]
  dsimp only [R]
  rw [← P.star_error D E i g f a z]
  let y := P.starImage D E i g f z
  unfold residual
  apply (min_le_left _ _).trans
  rw [div_le_iff₀ (by positivity)]
  have u := abs_add_le ((∑ j, y (some j)) - a * y none) ((a-l) * y none)
  rw [show (∑ j, y (some j)) - a * y none + (a-l) * y none =
      (∑ j, y (some j)) - l * y none by ring,abs_mul] at u
  exact u.trans (by
    dsimp only [y]
    nlinarith [mul_nonneg (abs_nonneg ((∑ j, y (some j)) - a * y none))
      (abs_nonneg (y none)),abs_nonneg (a-l)])

theorem star_approx {Z : ℕ → B.Parts} {g : ∀ n, Shuffle (Z n).color}
    {f : ∀ n, (Z n).Site → ℝ} {X : Process D} {a : ℕ → ℝ} {l : ℝ}
    (t : Tendsto (fun n => (Z n).empirical D E (g n) (f n)) atTop (𝓝 (profile D E X)))
    (q : Tendsto a atTop (𝓝 l))
    (m : Tendsto (fun n => (Z n).meanError (g n) (f n) (a n)) atTop (𝓝 0)) (i : I) :
    ∀ᵐ z ∂X.starLaw (D.root_type E i), Solution l z := by
  let μ := X.starLaw (D.root_type E i)
  have c : Continuous (residual (d := B.deg i) l) := by
    unfold residual
    exact Continuous.min (Continuous.div (by fun_prop) (by fun_prop)
      (fun _ => by positivity)) continuous_const
  have u := star_limit D E i t (residual l) c (residual_range l)
  have b := m.sqrt.add ((q.sub_const l).abs.const_mul (B.w i))
  rw [Real.sqrt_zero,sub_self,abs_zero,mul_zero,add_zero] at b
  have r : (∫ z, residual l z ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg fun z => (residual_range _ z).1)
    have p := le_of_tendsto_of_tendsto (u.const_mul (B.w i)) b
      (.of_forall fun n => (Z n).star_error_bound D E i (g n) (f n) (a n) l)
    exact nonpos_of_mul_nonpos_right p (B.positive i)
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

theorem approximate_mode_limit {Z : ℕ → B.Parts} {g : ∀ n, Shuffle (Z n).color}
    {f : ∀ n, (Z n).Site → ℝ} {X : Process D} {a : ℕ → ℝ} {l : ℝ}
    (t : Tendsto (fun n => (Z n).empirical D E (g n) (f n)) atTop (𝓝 (profile D E X)))
    (q : Tendsto a atTop (𝓝 l))
    (m : Tendsto (fun n => (Z n).meanError (g n) (f n) (a n)) atTop (𝓝 0))
    (s : ∀ n, (Z n).roots.mean (fun v => (f n v)^2) ≤ 1) :
    X.SolutionL2 l ∧ X.rootSecond E ≤ 1 := by
  have r := square_limit D E t s
  refine ⟨⟨r.1,?_⟩,r.2⟩
  haveI := D.countable
  apply ae_all_iff.mpr
  intro x
  have c := star_approx D E t q m (D.ty x)
  rw [← X.same_star (x := x) rfl (D.root_type E (D.ty x)),Process.starLaw] at c
  have b : MeasurableSet {z : Labels (B.deg (D.ty x)) | Solution l z} := by
    unfold Solution
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  exact (ae_map_iff (measurable_restrictLabels _).aemeasurable b).mp c

end Types.Parts
end GaussianWave

end

/-!
# Support and simultaneous comparison for approximate solutions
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
variable (Z : ℕ → B.Parts) (τ : ℕ → ℝ)

def almostMode (u : ℝ) (g : Shuffle P.color) (z : ℝ × Profiles D E) :=
  ∃ f, P.Normal f ∧ P.meanError g f z.1 ≤ u ∧ z.2 = P.empirical D E g f

theorem persistent_almost {l : ℝ} {X : Process D} (d : Tendsto τ atTop (𝓝 0))
    (a : Persistent (lawOfGraphs Z) (fun n => (Z n).almostMode D E (τ n)) (l,profile D E X)) :
    X.SolutionL2 l ∧ X.rootSecond E ≤ 1 ∧
      Persistent (lawOfGraphs Z) (fun n => (Z n).labels D E) (profile D E X) := by
  let R (n : ℕ) (g : Shuffle (Z n).color) (z : ℝ × ℝ × Profiles D E) :=
    z.1 = τ n ∧ (Z n).almostMode D E (τ n) g z.2
  have h : Persistent (lawOfGraphs Z) R (0,l,profile D E X) := by
    intro S s q
    obtain ⟨U,u,W,w,e⟩ := mem_nhds_prod_iff.mp s
    apply a W w
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
      (.of_forall fun _ => Law.prob_nonneg _ _) ?_
    filter_upwards [d.eventually u] with n hn
    apply Law.prob_mono
    rintro g ⟨z,b,c⟩
    exact ⟨(τ n,z),e ⟨hn,b⟩,rfl,c⟩
  obtain ⟨n,g,z,t,b⟩ := h.choose
  choose f m q r using fun j => (b j).2
  have e : Tendsto (fun j => (Z (n j)).empirical D E (g j) (f j)) atTop (𝓝 (profile D E X)) :=
    t.snd_nhds.snd_nhds.congr' (.of_forall r)
  have w := approximate_mode_limit D E (Z := fun j => Z (n j)) (g := g) (f := f)
    e t.snd_nhds.fst_nhds (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      t.fst_nhds (fun _ => meanError_nonneg _ _ _ _) (fun j => (q j).trans_eq (b j).1.symm)) m
  refine ⟨w.1,w.2,?_⟩
  intro W v u
  apply a (Prod.snd ⁻¹' W) (continuous_snd.continuousAt.preimage_mem_nhds v)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun _ => Law.prob_nonneg _ _) (fun j => Law.prob_mono _ ?_)
  rintro i ⟨y,k,f',b',_,r'⟩
  exact ⟨y.2,k,f',b',r'⟩

def almostFailure (Λ : Set ℝ) (A : ℝ → Profiles D E → Prop) (u : ℝ) (g : Shuffle P.color) :=
  ∃ z, P.almostMode D E u g z ∧ z.1 ∈ Λ ∧ ¬ A z.1 z.2

theorem no_bad_almost (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (rate : Tendsto τ atTop (𝓝 0)) {Λ : Set ℝ} (k : IsCompact Λ)
    (u : ∀ l ∈ Λ, Identified D E l) {A : ℝ → Profiles D E → Prop}
    (a : Accepts D E Λ A) :
    Tendsto (fun n => (lawOfGraphs Z n).prob
      ((Z n).almostFailure D E Λ A (τ n))) atTop (𝓝 0) := by
  obtain ⟨K,h,t,p⟩ := compact_profiles D E (realizes D E)
  let R (n : ℕ) (g : Shuffle (Z n).color) (z : ℝ × Profiles D E) :=
    (Z n).almostMode D E (τ n) g z ∧ z.1 ∈ Λ ∧ ¬ A z.1 z.2
  have w : ∀ z ∈ Λ ×ˢ K, ¬ Persistent (lawOfGraphs Z) R z := by
    rintro ⟨l,L⟩ ⟨hl,hL⟩ b
    obtain ⟨X,rfl⟩ := p L hL
    have d : Persistent (lawOfGraphs Z) (fun n => (Z n).almostMode D E (τ n)) (l,profile D E X) := by
      intro W hW y
      exact b W hW (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
        (fun _ => Law.prob_nonneg _ _) (fun _ => Law.prob_mono _ fun _ ⟨z,e,v⟩ => ⟨z,e,v.1⟩))
    obtain ⟨v,e,y⟩ := persistent_almost D E Z τ rate d
    have m := u l hl X (support_upgrade D E Z grow X y) v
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

open Superposition

theorem amplified_residual (g : Shuffle P.color) (f : P.Site → ℝ) (l : ℝ) :
    P.meanError g (P.amplify f) l = length₂ (P.equationError g f l) ^ 2 := by
  rw [length_square,← P.squareMean_amplify]
  have h : P.equationError g (P.amplify f) l = P.amplify (P.equationError g f l) := by
    rw [equationError,amplify,mulVec_smul,smul_comm l,← smul_sub]
    rfl
  exact congrArg P.squareMean h

def allApproximate (Λ : Set ℝ) (A : ℝ → Profiles D E → Prop)
    (δ : ℝ) (g : Shuffle P.color) := ∀ l ∈ Λ, ∀ ψ : P.Site → ℝ,
      length₂ ψ = 1 → length₂ (P.equationError g ψ l) ≤ δ →
      A l (P.empirical D E g (P.amplify ψ))

theorem approximate_success (Λ : Set ℝ) (A : ℝ → Profiles D E → Prop) (δ : ℝ) :
    1 - (draws P.color).prob (P.almostFailure D E Λ A (δ^2)) ≤
      (draws P.color).prob (P.allApproximate D E Λ A δ) := by
  let U := draws P.color
  have r : U.prob (fun _ => True) = 1 := by simp [Law.prob,Law.avg_const]
  refine sub_le_iff_le_add.mpr ?_
  rw [← r]
  apply Law.prob_two
  intro g _
  refine or_iff_not_imp_left.mpr ?_
  unfold allApproximate
  push_neg
  rintro ⟨l,h,ψ,n,b,e⟩
  refine ⟨(l,P.empirical D E g (P.amplify ψ)),⟨P.amplify ψ,?_,?_,rfl⟩,h,e⟩
  · change P.squareMean (P.amplify ψ) ≤ 1
    rw [P.squareMean_amplify,← length_square,n,one_pow]
  · rw [P.amplified_residual]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) b _

theorem approximate_threshold {Λ : Set ℝ} (k : IsCompact Λ)
    (u : ∀ l ∈ Λ, Identified D E l) {A : ℝ → Profiles D E → Prop}
    (a : Accepts D E Λ A) {p : ℝ} (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, N₀ ≤ Q.N →
      1 - p ≤ (draws Q.color).prob (Q.allApproximate D E Λ A δ) := by
  by_contra! h
  choose Z grow bad using fun n => h n _ (Warming.pos n)
  have w := no_bad_almost D E Z (fun n => Warming.height n ^ 2)
    (tendsto_atTop_mono (fun n => Nat.cast_le.mpr (grow n)) tendsto_natCast_atTop_atTop)
    (by simpa using (Warming.down.mono_right nhdsWithin_le_nhds).pow 2) k u a
  obtain ⟨n,b⟩ := (w.eventually (gt_mem_nhds pp)).exists
  exact (bad n).not_ge ((sub_le_sub_left (show (lawOfGraphs Z n).prob _ < p from b).le 1).trans
    ((Z n).approximate_success D E Λ A _))

theorem almost_away {Λ : Set ℝ} (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (o : ∀ l ∈ Λ, l ∉ E.finiteObstacles) (j : ℕ) {ε p : ℝ} (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, N₀ ≤ Q.N →
      1 - p ≤ (draws Q.color).prob (Q.allApproximate D E Λ (GaussianAt D E j ε) δ) :=
  approximate_threshold D E k (fun l h _ t v => wave_identify D E (r l h) (o l h) t v)
    (accept_Xi D E Λ (wave_continuous D E Λ r (D.covariance_continuous E Λ r)) j e) pp

theorem almost_branch {Λ : Set ℝ} (k : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (b : B.BranchTest) (z : ∀ l ∈ Λ, l ≠ 0) (m : ∀ l ∈ Λ, ¬ B.meanOperator.HasEigenvalue l)
    (j : ℕ) {ε p : ℝ} (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, N₀ ≤ Q.N →
      1 - p ≤ (draws Q.color).prob (Q.allApproximate D E Λ (GaussianAt D E j ε) δ) :=
  approximate_threshold D E k (fun l h => identified_branch D E (r l h) b (z l h) (m l h))
    (accept_Xi D E Λ (wave_continuous D E Λ r (D.covariance_continuous E Λ r)) j e) pp

end Types.Parts
end GaussianWave

end

/-!
# The two alternating cavity equations and their discriminant
-/

noncomputable section
namespace GaussianWave.Biregular
open CavitySystem Filter Topology Set
open scoped Classical

variable {p q l : ℝ}

def inside (p q l : ℝ) :=
  Real.sqrt p - Real.sqrt q < |l| ∧ |l| < Real.sqrt p + Real.sqrt q

theorem discriminant (a : 0 < p) (b : 0 < q) (y : inside p q l)
    (o : q ≤ p) : (l^2 + q - p)^2 < 4*q*l^2 := by
  have k := Real.sq_sqrt a.le
  have j := Real.sq_sqrt b.le
  have u : (Real.sqrt p - Real.sqrt q)^2 < l^2 := by
    rw [← sq_abs l]
    exact pow_lt_pow_left₀ y.1 (sub_nonneg.mpr (Real.sqrt_le_sqrt o)) (by decide)
  have v : l^2 < (Real.sqrt p + Real.sqrt q)^2 := by
    rw [← sq_abs l]
    exact pow_lt_pow_left₀ y.2 (abs_nonneg _) (by decide)
  have x := mul_pos (sub_pos.mpr u) (sub_pos.mpr v)
  have m : 4*q*l^2 - (l^2 + q - p)^2 =
      (l^2-(Real.sqrt p-Real.sqrt q)^2)*((Real.sqrt p+Real.sqrt q)^2-l^2) := by
    generalize hx : Real.sqrt p = s at *
    generalize hy : Real.sqrt q = t at *
    rw [← k,← j]
    ring
  exact sub_pos.mp (m.symm ▸ x)

theorem inside_nonzero (o : q ≤ p) (y : inside p q l) : l ≠ 0 :=
  abs_pos.mp ((sub_nonneg.mpr (Real.sqrt_le_sqrt o)).trans_lt y.1)

theorem below_trivial (a : 0 < p) (b : 0 < q) (y : inside p q l) :
    l ^ 2 < (p+1)*(q+1) := by
  have v : l^2 < (Real.sqrt p + Real.sqrt q)^2 := by
    rw [← sq_abs l]
    exact pow_lt_pow_left₀ y.2 (abs_nonneg _) (by decide)
  apply v.trans_le
  have k := Real.sq_sqrt a.le
  have j := Real.sq_sqrt b.le
  generalize hx : Real.sqrt p = s at *
  generalize hy : Real.sqrt q = t at *
  rw [← k,← j]
  nlinarith [sq_nonneg (s*t-1)]

def quadratic (p q : ℝ) (z u : ℂ) :=
  q*z*u^2 + (z^2 + q - p)*u + z

theorem eliminate {z u v : ℂ}
    (h : u * (-z - p*v) = 1) (k : v * (-z - q*u) = 1) :
    quadratic p q z u = 0 := by
  unfold quadratic
  linear_combination -(z + q*u)*h + p*u*k

theorem nonreal_root (d : (l^2 + q - p)^2 < 4*q*l^2) {u : ℂ}
    (h : quadratic p q (l:ℂ) u = 0) (e : 0 ≤ u.im) : 0 < u.im := by
  refine lt_of_le_of_ne e ?_
  intro z
  have w : (u.re:ℂ) = u := Complex.ext rfl z
  have r : q*l*u.re^2+(l^2+q-p)*u.re+l = 0 := by
    unfold quadratic at h
    have t := h
    rw [← w] at t
    exact_mod_cast t
  have s : (2*q*l*u.re + (l^2+q-p))^2 = (l^2+q-p)^2 - 4*q*l^2 := by
    linear_combination 4*q*l*r
  linarith [sq_nonneg (2*q*l*u.re + (l^2+q-p))]

theorem quadratic_limit {g : ℂ → ℂ} (a : Branch g)
    (b : ∀ z ∈ upper, quadratic p q z (g z) = 0)
    (k : q ≠ 0) (n : l ≠ 0) :
    Tendsto g (𝓝[upper] (l:ℂ)) (𝓝 (edgeValue g l)) := by
  haveI : NeBot (𝓝[upper] (l:ℂ)) := (vertical_upper l).neBot
  by_cases h : ∃ c, MapClusterPt c (𝓝[upper] (l:ℂ)) g
  · obtain ⟨c,t⟩ := h
    rw [edgeValue,(a.extend t).limUnder_eq]
    exact a.extend t
  have u : Tendsto g (𝓝[upper] (l:ℂ)) (cocompact ℂ) := by
    intro s hs
    obtain ⟨K,hK,hKs⟩ := mem_cocompact.mp hs
    have m : ∀ᶠ z in 𝓝[upper] (l:ℂ), g z ∉ K := by
      by_contra! y
      obtain ⟨c,_,hc⟩ := hK.exists_mapClusterPt_of_frequently y
      exact h ⟨c,hc⟩
    exact m.mono fun z hz => hKs hz
  have v : Tendsto (fun z => (g z)⁻¹) (𝓝[upper] (l:ℂ)) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (by rwa [Metric.cobounded_eq_cocompact])
  let f (w : ℂ × ℂ) := (q:ℂ)*w.1 + (w.1^2 + q - p)*w.2 + w.1*w.2^2
  have c : Continuous f := by unfold f; fun_prop
  have e : f (l,0) = 0 := by
    apply tendsto_nhds_unique ((c.tendsto _).comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds v))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      u.eventually (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz hn
    have y : g z ≠ 0 := hn
    have m := b z hz
    unfold quadratic at m
    change 0 = (q:ℂ)*z + (z^2 + q - p)*(g z)⁻¹ + z*((g z)⁻¹)^2
    field_simp
    linear_combination -m
  simp [f,k,n] at e

theorem good_root {g : ℂ → ℂ} (a : Branch g)
    (b : ∀ z ∈ upper, quadratic p q z (g z) = 0)
    (s : ∀ z ∈ upper, 0 < (g z).im)
    (k : q ≠ 0) (n : l ≠ 0) (d : (l^2 + q - p)^2 < 4*q*l^2) : Good g l := by
  have t := quadratic_limit a b k n
  haveI : NeBot (𝓝[upper] (l:ℂ)) := (vertical_upper l).neBot
  refine ⟨_,t.comp (vertical_upper l),nonreal_root d ?_ ?_⟩
  · have c : Continuous (fun w : ℂ × ℂ => quadratic p q w.1 w.2) := by
      unfold quadratic
      fun_prop
    apply tendsto_nhds_unique ((c.tendsto ((l:ℂ),edgeValue g l)).comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds t))
    exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz => (b z hz).symm)
  · exact ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp t)
      (eventually_mem_nhdsWithin.mono fun z hz => (s z hz).le)

end GaussianWave.Biregular

end

/-! # The alternating cavity system of a bipartite biregular cover -/

noncomputable section
namespace GaussianWave.Biregular
open CavitySystem Filter Topology Set
open scoped Classical
variable {B : Types Bool} {V : Type} {D : TypedTree B V} {x y : V} {l : ℝ}

structure Data (B : Types Bool) : Prop where
  cross : ∀ i j, B.dst i j = !i
  order : B.deg false ≤ B.deg true
  small : 2 ≤ B.deg false
  large : 3 ≤ B.deg true

namespace Data
variable (b : Data B)
include b

theorem expanding : Expanding B where
  min_degree i := by cases i; exact b.small; exact b.small.trans b.order
  branch := ⟨true,b.large⟩
  connected := by
    intro i j
    by_cases e : i = j
    · subst j
      exact .refl
    have h : B.adj i j := by
      have m : 0 < B.deg i := by cases i <;> have := b.small <;> have := b.large <;> omega
      exact ⟨⟨0,m⟩,(b.cross _ _).trans (by cases i <;> cases j <;> simp_all)⟩
    exact Relation.ReflTransGen.single h

theorem branches : B.BranchTest := by
  refine ⟨true,b.large,?_⟩
  by_cases w : 3 ≤ B.deg false
  · exact Or.inl fun i => by rw [b.cross]; exact w
  right
  let i : Fin (B.deg true) := ⟨0,by have := b.large; omega⟩
  refine ⟨i,?_,?_⟩
  · rw [b.cross]
    change B.deg false = 2
    have := b.small
    omega
  intro j
  simp [b.cross]

theorem opposite (a : D.graph.Adj x y) : D.ty y = !D.ty x := by
  obtain ⟨i,rfl⟩ := D.nbr_onto a
  exact (D.nbr_ty _ _).trans (b.cross _ _)

end Data

def forward (B : Types Bool) (i : Bool) : ℝ := ↑(B.deg i - 1)
def bulk (B : Types Bool) := {l : ℝ | inside (forward B true) (forward B false) l}

namespace Data
variable (b : Data B)
include b

theorem degree (i : Bool) : forward B i + 1 = (B.deg i : ℝ) := by
  unfold forward
  rw [Nat.cast_sub (le_trans (by decide) (b.expanding.min_degree _)),Nat.cast_one,sub_add_cancel]

theorem positive (i : Bool) : 0 < forward B i := by
  have e := b.expanding.min_degree i
  unfold forward
  exact_mod_cast (show 0 < B.deg i - 1 by omega)

theorem sorted : forward B false ≤ forward B true :=
  Nat.cast_le.mpr (Nat.sub_le_sub_right b.order 1)

theorem nonzero (h : l ∈ bulk B) : l ≠ 0 := inside_nonzero b.sorted h

theorem disc (i : Bool) (h : l ∈ bulk B) :
    (l^2 + forward B (!i) - forward B i)^2 < 4 * forward B (!i) * l^2 := by
  have v := discriminant (b.positive true) (b.positive false) h b.sorted
  cases i
  · simp only [Bool.not_false]
    linarith
  exact v

theorem deleted {z : ℂ} (hz : z ∈ upper) (a : D.graph.Adj x y) :
    D.cavityEntry x y z * (-z - (forward B (D.ty y):ℂ) * D.cavityEntry y x z) = 1 := by
  obtain ⟨i,hi⟩ := D.nbr_onto a.symm
  have e := (D.columns hz).deleted y i
  rw [hi] at e
  have t (j) : D.cavityEntry y (D.nbr y j) z = D.cavityEntry y x z :=
    (D.columns hz).cavity_type (D.nbr_adj _ _) a.symm rfl
      ((b.opposite (D.nbr_adj _ _)).trans (b.opposite a.symm).symm)
  change D.cavityEntry x y z * (-z - ∑ j ∈ Finset.univ.erase i, D.cavityEntry y (D.nbr y j) z) = 1 at e
  simpa only [t,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,forward,Complex.ofReal_natCast] using e

theorem regular (D : TypedTree B V) (h : l ∈ bulk B) : D.IsRegular l := by
  apply (D.regular_cavities b.expanding).mpr
  intro x y a
  refine good_root (D.algebraic_cavity a) ?_ (fun z hz => D.diagonal_positive _ hz _)
    (b.positive _).ne' (b.nonzero h) (b.disc (D.ty y) h)
  intro z hz
  rw [← b.opposite a.symm]
  exact eliminate (b.deleted hz a) (b.deleted hz a.symm)

theorem mean_square (m : Bool → ℝ) (i : Bool) :
    B.meanOperator (B.meanOperator m) i = (B.deg true:ℝ) * B.deg false * m i := by
  have u (f : Bool → ℝ) (j : Bool) : B.meanOperator f j = (B.deg j:ℝ) * f (!j) := by
    change (∑ k, f (B.dst j k)) = _
    simp [b.cross]
  rw [u,u]
  cases i <;> simp only [Bool.not_true,Bool.not_false] <;> ring

theorem no_mean (h : l ∈ bulk B) : ¬B.meanOperator.HasEigenvalue l := by
  have s := below_trivial (b.positive true) (b.positive false) h
  rw [b.degree,b.degree] at s
  intro q
  obtain ⟨m,p,v⟩ := q.exists_hasEigenvector
  have z := Module.End.mem_eigenspace_iff.mp p
  have t : B.meanOperator (B.meanOperator m) = (l^2) • m := by
    rw [z,map_smul,z,smul_smul,sq]
  apply v
  funext i
  have y := congrFun t i
  rw [b.mean_square,Pi.smul_apply,smul_eq_mul] at y
  exact (mul_eq_zero.mp (by rw [sub_mul,sub_eq_zero]; exact y :
    ((B.deg true:ℝ) * B.deg false - l^2) * m i = 0)).resolve_left (sub_ne_zero.mpr s.ne')

open Types.Parts Counting Config Config.Numbering Superposition Matrix
attribute [local instance 2000] Types.Parts.shFinite

/-- The conclusion holds simultaneously for all vector and energy choices.
Here true is the type of degree d₁ and false the type of degree d₂. -/
theorem all_almost (D : TypedTree B V) {Λ : Set ℝ} (c : IsCompact Λ)
    (k : Λ ⊆ bulk B) (j : ℕ) {ε p : ℝ} (e : 0 < ε) (pp : 0 < p) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Q : B.Parts, N₀ ≤ Q.N →
      1 - p ≤ (draws Q.color).prob (fun g => ∀ l ∈ Λ, ∀ ψ : Q.Site → ℝ,
        length₂ ψ = 1 → length₂ (Q.matrix (Q.draw g) *ᵥ ψ - l • ψ) ≤ δ →
        Xi D b.expanding j l (Q.empirical D b.expanding g (Real.sqrt Q.N • ψ)) ≤ ε) :=
  almost_branch D b.expanding c (fun _ u => b.regular D (k u)) b.branches
    (fun _ u => b.nonzero (k u)) (fun _ u => b.no_mean (k u)) j e pp

end Data
end GaussianWave.Biregular

end
