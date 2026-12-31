import GaussianWave.Quantization

/-!
# Differential entropy recovery for all noisy regional marginals
-/

noncomputable section
namespace GaussianWave
open MeasureTheory Matrix Filter Topology Region Quant Counting
open scoped Classical

namespace Ambient
variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {s : ℝ}

def mixture (s : ℝ) := hotLaw (ordered μ) ((standard _).map (raw M).mulVec) s

instance mixture_prob (s : ℝ) : IsProbabilityMeasure (mixture M μ s) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ)
    (show Measurable (fun x : ι → ℝ => x ∘ (Fintype.equivFin ι).symm) by fun_prop).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := standard _)
    (continuous_applyMatrix (raw M)).measurable.aemeasurable
  unfold mixture ordered
  infer_instance

theorem mixture_smooth (p : M.PosDef) (m : ScoreL2 μ id) (hs : 0 < s) :
    ∃ φ, Smooth (mixture M μ s) φ := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ)
    (continuous_applyMatrix (whiten M)).measurable.aemeasurable
  have a : SecondMoment (μ.map (whiten M).mulVec) := by
    rw [SecondMoment,integrable_map_measure (quadratic_cont _).aestronglyMeasurable
      (continuous_applyMatrix _).measurable.aemeasurable]
    exact (m.matrix (whiten M)).dot (m.matrix (whiten M))
  have q := smooth_image a (standard_spherical _) hs (raw_unit M p)
  rw [hot_map_matrix,raw_signal M p] at q
  exact q

end Ambient

namespace TypedTree
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I} (D : TypedTree B V)
  (E : Expanding B) {l η s : ℝ} (μ : Measure (V → ℝ)) [IsProbabilityMeasure μ]

def mixedLaw (l η s : ℝ) (S : Set V) [Fintype S] :=
  Ambient.mixture (covMat (D.noiseK l η) S) (law μ S) s

instance mixed_prob (l η s : ℝ) (S : Set V) [Fintype S] :
    IsProbabilityMeasure (D.mixedLaw μ l η s S) := by
  unfold mixedLaw
  infer_instance

def binStat (l η s : ℝ) (n : ℕ) : Statistic V := by
  intro S
  letI := S.property.fintype
  exact H (discrete (D.mixedLaw μ l η s S.val) (step n) (bits n) 0).p

def mixedH (l η s : ℝ) : Statistic V := by
  intro S
  letI := S.property.fintype
  exact entropy (D.mixedLaw μ l η s S.val)

theorem bin_limit (m : ScoreL2 μ id) (a : 0 < η) (b : 0 < s) (k : ℕ) :
    Tendsto (fun n => D.L E k (D.binStat μ l η s n) - Real.log (step n)) atTop
      (𝓝 (D.L E k (D.mixedH μ l η s))) := by
  let F (n : ℕ) := D.binStat μ l η s n -
    Real.log (step n) • (fun S => (S.val.ncard : ℝ))
  have g (S : Set V) (f : S.Finite) :
      Tendsto (fun n => F n ⟨S,f⟩) atTop (𝓝 (D.mixedH μ l η s ⟨S,f⟩)) := by
    letI := f.fintype
    obtain ⟨φ,h⟩ := Ambient.mixture_smooth _ _ (D.noise_strict l a S) (region_second m S) b
    have r := h.limit
    simp only [F,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card,mul_comm (Real.log _)]
    exact r
  have r := D.L_tendsto E (f := F) (g := D.mixedH μ l η s) k
    (fun x => g _ (D.ball_finite x _)) (fun x y _ => g _ (D.lens_finite x y _))
  simpa only [F,map_sub,map_smul,smul_eq_mul,D.size_constant,mul_one] using r

theorem mixed_eq (h : D.IsRegular l) (m : ScoreL2 μ id) (a : 0 < η) (b : 0 < s) :
    D.mixedH μ l η s = h.noiseGain μ η s + D.noiseH l η s := by
  funext S
  letI := S.property.fintype
  have r := Ambient.raw_difference _ (D.noise_strict l a S.val)
    (region_second m S.val) b
  exact (sub_eq_iff_eq_add.mp r.symm)

end TypedTree
end GaussianWave

end

/-!
# Total mean square of the finite Gaussian noise
-/

noncomputable section
namespace GaussianWave
open MeasureTheory Matrix Fintype ProbabilityTheory
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
  {s η : ℝ}

theorem Eigenbasis.trace_apply (h : M.IsHermitian) (f : ℝ → ℝ) :
    (Eigenbasis.apply h f).trace = ∑ i, f (h.eigenvalues i) := by
  rw [Eigenbasis.apply,trace_mul_comm,← Matrix.mul_assoc,unitary.coe_star_mul_self,
    one_mul,trace_diagonal]

theorem noise_trace_bound (h : M.IsHermitian) (l : ℝ) (a : 0 < η) :
    (finiteNoise M l η).trace ≤ (card ι : ℝ) := by
  rw [finiteNoise_eq h l a,Eigenbasis.trace_apply]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => window_le l a (h.eigenvalues i))

theorem Ambient.gaussian_prob (M : Matrix ι ι ℝ) (b : 0 < s) :
    IsProbabilityMeasure (gaussianLaw M s) := by
  haveI := normal_prob (card ι) b
  exact Measure.isProbabilityMeasure_map (continuous_applyMatrix _).measurable.aemeasurable

theorem Ambient.gaussian_second (M : Matrix ι ι ℝ) (b : 0 < s) :
    SecondMoment (gaussianLaw M s) := by
  haveI := normal_prob (card ι) b
  exact SecondMoment.matrix (normal_spherical (card ι) b).matched.quadratic (raw M)

theorem Ambient.gaussian_moment (p : M.PosDef) (b : 0 < s) :
    moment (gaussianLaw M s) = s * M.trace := by
  haveI := normal_prob (card ι) b
  have h := (normal_spherical (card ι) b).matched
  let A := raw M
  let e := (Fintype.equivFin ι).symm
  have v (i : Fin (card ι)) :
      (∫ x, (A *ᵥ x) i * (A *ᵥ x) i ∂normal (card ι) s) = s * M (e i) (e i) := by
    have u := h.var (A i)
    rw [variance_of_integral_eq_zero (continuous_label _).measurable.aemeasurable
      (h.centered.mean _),Real.coe_toNNReal _ b.le] at u
    have z : A i ⬝ᵥ A i = M (e i) (e i) := congrArg (fun N => N i i) (raw_cov M p)
    rw [z] at u
    simp only [sq] at u
    exact u
  have i (j : Fin (card ι)) (_ : j ∈ Finset.univ) :
      Integrable (fun x => (A *ᵥ x) j * (A *ᵥ x) j) (normal (card ι) s) :=
    (h.square (A j)).integrable_mul (h.square (A j))
  rw [moment,gaussianLaw,integral_map (continuous_applyMatrix _).measurable.aemeasurable
    (quadratic_cont _).aestronglyMeasurable]
  change (∫ x, ∑ j, (A *ᵥ x) j * (A *ᵥ x) j ∂normal (card ι) s) = _
  rw [integral_finset_sum _ i]
  simp_rw [v,← Finset.mul_sum]
  exact congrArg (s * ·) (Equiv.sum_comp e (fun i => M i i))

end GaussianWave

end

/-!
# Actual finite labelings for the entropy count
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

namespace Counting.Law
variable {A C : Type} [Fintype A] [Fintype C] (P : Law A) (f : A → C)

def recode : Law C where
  p j := ∑ i, if f i = j then P.p i else 0
  nonneg j := Finset.sum_nonneg (fun i _ => by split; exact P.nonneg _; exact le_rfl)
  mass := by rw [Finset.sum_comm]; simp [P.mass]

theorem recode_H (h : Function.Injective f) : H (P.recode f).p = H P.p := by
  have e (j : C) : (P.recode f).p j * Real.log ((P.recode f).p j) =
      ∑ i, if f i = j then P.p i * Real.log (P.p i) else 0 := by
    by_cases a : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := a
      simp [recode,h.eq_iff]
    · push_neg at a
      simp [recode,a]
  unfold H
  simp_rw [e]
  rw [Finset.sum_comm]
  simp

end Counting.Law

namespace Types.Parts
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (P : B.Parts) (l : ℝ) {η s : ℝ}

def noiseMatrix (l η : ℝ) (g : Shuffle P.color) := finiteNoise (P.matrix (P.draw g)) l η

def codeLaw (l η : ℝ) (b : 0 < s) (r : ℕ) (g : Shuffle P.color) (f : P.Site → ℝ) := by
  letI := Ambient.gaussian_prob (P.noiseMatrix l η g) b
  exact discrete (Ambient.gaussianLaw (P.noiseMatrix l η g) s) (step r) (bits r)
    (f ∘ (Fintype.equivFin P.Site).symm)

def observations (l η : ℝ) (b : 0 < s) (r : ℕ) (f : Shuffle P.color → P.Site → ℝ)
    (g : Shuffle P.color) : Law (P.Site → Symbol (bits r)) :=
  (P.codeLaw l η b r g (f g)).recode (fun w => w ∘ Fintype.equivFin P.Site)

def offset (r : ℕ) (s : ℝ) := base (step r) - (step r)⁻¹ * s

theorem entropy_site (a : 0 < η) (b : 0 < s) (r : ℕ) (f : Shuffle P.color → P.Site → ℝ)
    (g : Shuffle P.color) :
    P.noiseEntropy l η s g + offset r s ≤ H (P.observations l η b r f g).p / P.N := by
  let M := P.noiseMatrix l η g
  letI := Ambient.gaussian_prob M b
  have u := P.hermitian (P.draw g)
  have p : M.PosDef := finiteNoise_positive u l a
  have t : M.trace ≤ (card P.Site : ℝ) := noise_trace_bound u l a
  have e := residue_lower (step_pos r) (bits_good r) (f g ∘ (Fintype.equivFin P.Site).symm)
    (Ambient.gaussian_entropy p b).1 (Ambient.gaussian_second M b)
  have z : (card P.Site : ℝ) = (P.N : ℝ) := congrArg Nat.cast P.sites
  rw [Ambient.gaussian_moment p b,z] at e
  rw [P.sites] at t
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t b.le) (inv_pos.mpr (step_pos r)).le
  have n : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  rw [observations,Law.recode_H _ _ (by
    intro i j m
    funext k
    obtain ⟨v,rfl⟩ := (Fintype.equivFin P.Site).surjective k
    exact congrFun m v)]
  change entropy (Ambient.gaussianLaw M s) / (P.N:ℝ) + offset r s ≤
    H (discrete (Ambient.gaussianLaw M s) (step r) (bits r)
      (f g ∘ (Fintype.equivFin P.Site).symm)).p / P.N
  rw [offset,div_add' _ _ _ n.ne',div_le_div_iff_of_pos_right n]
  linarith

theorem entropy_experiment (a : 0 < η) (b : 0 < s) (r k : ℕ)
    (f : Shuffle P.color → P.Site → ℝ) :
    P.conditionalNoise l η s + offset r s ≤
    (P.experiment k (P.observations l η b r f)).perVertex := by
  let u := P.observations l η b r f
  have z := (draws P.color).mono (P.entropy_site l a b r f)
  change (draws P.color).mean (P.noiseEntropy l η s + fun _ => offset r s) ≤
    (draws P.color).mean (fun g => H (u g).p / P.N) at z
  rw [map_add,Law.avg_const,draws,Law.mean_uniform,Law.mean_uniform,← Finset.sum_div] at z
  rw [Trial.conditional_entropy]
  change P.conditionalNoise l η s + offset r s ≤
    ((∑ g, H (u g).p) / card (Shuffle P.color)) / card P.Site
  rw [P.sites,conditionalNoise,draws,Law.mean_uniform,div_right_comm]
  exact z

end Types.Parts
end GaussianWave

end

/-!
# A frequency criterion for the full-dimensional entropy comparison

The empirical hypothesis refers only to the finite label experiments,
one radius, variance, height and resolution at a time. In each row
the limiting word must be an injective encoding of the quantized
noisy coordinates. Absent rows are unconstrained apart from convergence.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open MeasureTheory

namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) (l : ℝ) {η s : ℝ}
    (P : ℕ → B.Parts) (r k : ℕ)
    (f : ∀ n, Shuffle (P n).color → (P n).Site → ℝ)

def coded (η : ℝ) (b : 0 < s) (n : ℕ) := (P n).observations l η b r (f n)

theorem empirical_bound (a : 0 < η) (b : 0 < s)
    (p : I → B.StarWord (Symbol (bits r)) k → ℝ)
    (q : I × I → B.EdgeWord (Symbol (bits r)) k → ℝ)
    (grow : Tendsto (fun n => ((P n).N : ℝ)) atTop atTop)
    (converges : Profile (trials P k (coded l P r f η b)) p q) :
    D.L E k (D.noiseH l η s) + offset r s ≤
      contrast B (fun i => H (p i)) (fun i j => H (q (i,B.dst i j))) := by
  rw [← B.discrete_eq p q]
  have u := (noise_entropy D E l P grow a b k).add_const (offset r s)
  apply Trial.Converges.lower (M := trials P k (coded l P r f η b)) _ u
    (Eventually.of_forall (fun n => (P n).entropy_experiment l a b r k (f n)))
  refine ⟨?_,?_,?_,converges.stars,converges.edges⟩
  · change Tendsto (fun n => (card (P n).Site : ℝ)) atTop atTop
    simp only [sites]
    exact grow
  · intro i
    change Tendsto (fun n => (Counting.count (P n).ty i : ℝ) / card (P n).Site) _ _
    simp only [v_ratio]
    exact tendsto_const_nhds
  · intro j
    change Tendsto (fun n => (Counting.count (P n).color j : ℝ) / card (P n).Site) _ _
    simp only [e_ratio]
    exact tendsto_const_nhds

end Types.Parts

namespace TypedTree
open Types Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) (μ : Measure (V → ℝ))
    [IsProbabilityMeasure μ] (l : ℝ) {η s : ℝ} (r k : ℕ)

def Records (η s : ℝ) (S : {S : Set V // S.Finite}) {F : Type} [Fintype F] (p : F → ℝ) :=
  letI := S.property.fintype
  let W := discrete (D.mixedLaw μ l η s S.val) (step r) (bits r) 0
  ∃ e, Function.Injective e ∧ (W.recode e).p = p

theorem records_H {S : {S : Set V // S.Finite}} {F : Type} [Fintype F] {p : F → ℝ}
    (v : D.Records μ l r η s S p) :
    H p = D.binStat μ l η s r S := by
  obtain ⟨e,h,rfl⟩ := v
  exact Law.recode_H _ _ h

def Observed (η : ℝ) (b : 0 < s) : Prop :=
  ∃ (P : ℕ → B.Parts)
    (f : ∀ n, Shuffle (P n).color → (P n).Site → ℝ)
    (p : I → B.StarWord (Symbol (bits r)) k → ℝ)
    (q : I × I → B.EdgeWord (Symbol (bits r)) k → ℝ),
    Tendsto (fun n => ((P n).N : ℝ)) atTop atTop ∧
    Profile (trials P k (coded l P r f η b)) p q ∧
    (∀ i, D.Records μ l r η s ⟨_,D.ball_finite (D.root E i) (k+1)⟩ (p i)) ∧
    (∀ i j, D.Records μ l r η s
      ⟨_,D.lens_finite (D.root E i) (D.site (D.root_type E i) (some j)) k⟩ (q (i,B.dst i j)))

theorem observed_bound (a : 0 < η) (b : 0 < s) (o : D.Observed E μ l r k η b) :
    D.L E k (D.noiseH l η s) + offset r s ≤ D.L E k (D.binStat μ l η s r) := by
  obtain ⟨P,f,p,q,g,h,w,z⟩ := o
  have c := empirical_bound D E l P r k f a b p q g h
  have v := fun i => D.records_H μ l r (w i)
  have t := fun i j => D.records_H μ l r (z i j)
  simp_rw [v,t] at c
  exact c

end TypedTree
end GaussianWave

end

/-!
# Identification from empirical noisy frequencies

No entropy inequality, limiting entropy, or moment of the finite
signals is supplied as an assumption. The remaining empirical input
is stated separately from the construction of those frequencies.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {l : ℝ}

namespace Process
variable (X Y : Process D) (E : Expanding B) (h : D.IsRegular l)

def Profiles (l : ℝ) : Prop :=
  ∀ k, ∀ η : ℝ, 0 < η → ∀ s : ℝ, ∀ b : 0 < s, ∀ᶠ r in atTop,
    D.Observed E X.μ l r k η b

theorem noise_comparison (M : ScoreL2 X.μ id) (o : X.Profiles E l)
    (k : ℕ) {η s : ℝ} (a : 0 < η) (b : 0 < s) :
    D.L E k (D.noiseH l η s) ≤ D.L E k (D.mixedH X.μ l η s) := by
  have t := ((tendsto_const_nhds (x := D.L E k (D.noiseH l η s))).sub rate_zero).sub
    (fine.mul_const s)
  rw [sub_zero,zero_mul,sub_zero] at t
  apply le_of_tendsto_of_tendsto t (D.bin_limit E X.μ M a b k)
  filter_upwards [o k η a s b] with r p
  have q := D.observed_bound E X.μ l r k a b p
  unfold Types.Parts.offset base at q
  linarith

theorem profiles_bound (M : ScoreL2 X.μ id) (o : X.Profiles E l) :
    X.NoiseBound E h := by
  intro k η a s b
  have q := X.noise_comparison E M o k a b
  rw [D.mixed_eq X.μ h M a b,map_add] at q
  linarith

theorem profiles_entropy (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
    (M : X.SolutionL2 l) (H : X.LocalFinite Y) (o : X.Profiles E l)
    (k : ℕ) {η : ℝ} (a : 0 < η) : 0 ≤ h.deltaEta E X.μ k η :=
  X.typical_entropy_of_noise Y E h N G M H (X.profiles_bound E h M.square o) k a

end Process

theorem comparison_of_profiles (D : TypedTree B V) (E : Expanding B) (h : D.IsRegular l) :
    ∃ Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧ (Y.unitWave E).rootSecond E = 1 ∧
      ∀ X : Process D, (∃ t : ℝ, 0 < t ∧ (X.warm Y t).Profiles E l) →
        (X.Eigen (D.covariance l) → X.μ = Y.μ) ∧
        (l ∉ E.excluded → X.CenteredSolution l →
          X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ) := by
  obtain ⟨Y,G,N,u,q⟩ := comparison_of_counting D E h
  refine ⟨Y,G,N,u,?_⟩
  rintro X ⟨t,ht,o⟩
  have r (M : X.SolutionL2 l) := q X ⟨t,ht,(X.warm Y t).profiles_bound E h
    (X.heat_solution Y M (N.solution E h) t).square o⟩
  exact ⟨fun m => (r (m.solution E h)).1 m,fun ne m => (r m.toL2).2 ne m⟩

end GaussianWave

end
