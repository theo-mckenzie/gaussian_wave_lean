import GaussianWave.LocalNoise

/-!
# Gaussian laws in the coordinates used by the quantizer
-/

noncomputable section
namespace GaussianWave
open MeasureTheory Matrix Fintype ProbabilityTheory
open scoped Classical
namespace Ambient
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
  {s : ℝ}

theorem ordered_pos (p : M.PosDef) (b : 0 < s) : (orderedK M s).PosDef := by
  apply PosDef.smul _ b
  rw [(p.posSemidef.submatrix _).posDef_iff_isUnit,isUnit_iff_isUnit_det,det_submatrix_equiv_self]
  exact isUnit_iff_ne_zero.mpr p.det_pos.ne'

theorem raw_gaussian (M : Matrix ι ι ℝ) (b : 0 < s) :
    IsGaussian (gaussianLaw M s) := by
  haveI := (normal_spherical (card ι) b).gaussian
  exact gaussian_matrix (raw M)

theorem rescale (M : Matrix ι ι ℝ) (b : 0 < s) :
    gaussianLaw M s = (standard _).map (Real.sqrt s • raw M).mulVec := by
  rw [gaussianLaw,← (standard_spherical _).scale b,
    Measure.map_map (continuous_applyMatrix _).measurable (by fun_prop)]
  congr 1
  funext x
  simp [Function.comp_apply,smul_mulVec,mulVec_smul]

theorem raw_centered (p : M.PosDef) (b : 0 < s) :
    CenteredCov (gaussianLaw M s) (orderedK M s) := by
  rw [rescale M b]
  have t := (standard_spherical _).matched.covariance.map (Real.sqrt s • raw M)
  rw [mul_one,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt b.le,raw_cov M p] at t
  exact t

theorem mix_conv (M : Matrix ι ι ℝ) (μ : Measure (ι → ℝ)) (b : 0 < s) :
    mixture M μ s = ordered μ ∗ gaussianLaw M s := by
  rw [mixture,hotLaw,rescale M b,Measure.map_map (by fun_prop)
    (continuous_applyMatrix _).measurable]
  congr 2
  funext x
  simp [smul_mulVec]

end Ambient
end GaussianWave

end

/-!
# From ordered samples of the signal to frequencies after Gaussian smoothing

The reading identity is deterministic for every labeling. The only
convergence hypothesis uses continuous tests of the original labels.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory ProbabilityTheory Region
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}

variable (P' : ℕ → B.Parts)
    (f : ∀ n, Shuffle (P' n).color → (P' n).Site → ℝ)
    (μ : Measure (V → ℝ)) [IsProbabilityMeasure μ] (r : ℕ)
    {W : Type} [Fintype W]

def orderOfSet (S : Set V) [Fintype S] (i : Fin (card S)) := ((equivFin S).symm i).val

abbrev Statistic (W : Type) :=
  ∀ n, Shuffle (P' n).color → ((P' n).Site → Symbol (bits r)) → W → ℝ

def Reads (D : TypedTree B V) (x : V) (S : {S : Set V // S.Finite})
    (F : Statistic P' r W) : Prop :=
  letI := S.property.fintype
  ∃ (C : ℝ) (_ : 0 ≤ C) (T : ∀ n, Rows (P' n) D x C)
    (e : (Fin (card S.val) → Symbol (bits r)) → W), Function.Injective e ∧
    (∀ n g y w, F n g y w = (T n).law.mean (fun j =>
      bit (e (y ∘ (T n).site g j ∘ orderOfSet S.val) = w))) ∧
    WeakRows (fun n => draws (P' n).color) (fun n => (T n).law)
      (fun n g j => f n g ∘ (T n).site g j ∘ orderOfSet S.val)
      (Ambient.ordered (law μ S.val))

variable {P' f μ r} {S : {S : Set V // S.Finite}} {F : Statistic P' r W}

theorem Reads.convergence (o : Reads P' f μ r D x S F)
    (grow : Tendsto (fun n => ((P' n).N : ℝ)) atTop atTop)
    (l : ℝ) {η s : ℝ} (a : 0 < η) (b : 0 < s) :
    ∃ p, D.Records μ l r η s S p ∧
      InProb (fun n => (draws (P' n).color).joint (coded l P' r f η b n))
        (fun n y => F n y.1 y.2) p := by
  letI := S.property.fintype
  obtain ⟨C,h,T,e,inj,read,weak⟩ := o
  let K := covMat (D.noiseK l η) S.val
  have p : K.PosDef := D.noise_strict l a S.val
  let M := fun n => (P' n).noiseMatrix l η
  let J := fun n => (P' n).Site
  let ν := fun n (g : Shuffle (P' n).color) => Ambient.gaussianLaw (M n g) s
  letI v (n) (g) : IsGaussian (ν n g) := Ambient.raw_gaussian _ b
  letI := Ambient.raw_gaussian K b
  let μ' := law μ S.val
  letI : IsProbabilityMeasure (Ambient.ordered μ') := Measure.isProbabilityMeasure_map
    (show Measurable (fun u : S.val → ℝ => u ∘ (equivFin S.val).symm) by fun_prop).aemeasurable
  let X (n) (g : Shuffle (P' n).color) := f n g ∘ (equivFin (J n)).symm
  let Z (n) (g : Shuffle (P' n).color) := (T n).indices (orderOfSet S.val) g
  have wh : WeakRows (fun n => draws (P' n).color) (fun n => (T n).law)
      (fun n g j => X n g ∘ Z n g j) (Ambient.ordered μ') := by
    simpa only [X,J,Z,Rows.indices,Function.comp_def,Equiv.symm_apply_apply] using weak
  let Q := (discrete (D.mixedLaw μ l η s S.val) (step r) (bits r) 0).recode e
  refine ⟨Q.p,⟨e,inj,rfl⟩,?_⟩
  have c := word_convergence (fun n => (T n).law) ν (step r) e
    (Y := fun n => (J n → Symbol (bits r))) (fun n z => z ∘ equivFin (J n))
    X Z (fun n g y j => e (y ∘ (T n).site g j ∘ orderOfSet S.val))
    (fun _ _ _ _ => rfl)
    (Ambient.raw_centered p b) (Ambient.ordered_pos p b) (Ambient.gaussian_entropy p b).1.1
    (fun n g => Ambient.raw_centered (finiteNoise_positive ((P' n).hermitian ((P' n).draw g)) l a) b)
    (Rows.pair_limit P' T grow h l a s (orderOfSet S.val)) wh
  simp only [← Ambient.mix_conv K μ' b] at c
  have ee := funext fun n => funext fun g => funext fun y => funext (read n g y)
  rw [ee]
  exact c

end Types.Parts
end GaussianWave

end

/-!
# Type-indexed frequencies and repeated destinations
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory ProbabilityTheory Region
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}

variable (P' : ℕ → B.Parts)
    (f : ∀ n, Shuffle (P' n).color → (P' n).Site → ℝ)
    (μ : Measure (V → ℝ)) [IsProbabilityMeasure μ] (r : ℕ)
    {W : Type} [Fintype W]
variable (k : ℕ)

def starStat (i : I) : Statistic P' r (B.StarWord (Symbol (bits r)) k) :=
  fun n g y => freq (P' n).ty ((P' n).numbering.walk ((P' n).draw g) y (k+1)) i

def edgeStat (i : I × I) : Statistic P' r (B.EdgeWord (Symbol (bits r)) k) :=
  fun n g y => freq (P' n).color ((P' n).numbering.both k
    ((P' n).numbering.walk ((P' n).draw g) y (k+1))) i

variable (u : ∀ n, Shuffle (P' n).color → Law ((P' n).Site → Symbol (bits r)))

def HasFrequency (F : Statistic P' r W) (p : W → ℝ) :=
  InProb (fun n => (draws (P' n).color).joint (u n)) (fun n z => F n z.1 z.2) p

theorem draw_joint (n : ℕ) :
    (trials P' k u n).sample = (draws (P' n).color).joint (u n) := by
  have h : (trials P' k u n).sample.p = ((draws (P' n).color).joint (u n)).p := by
    funext z
    exact div_eq_inv_mul _ _
  exact congrArg_of_eq h
  where
  congrArg_of_eq {A : Type} [Fintype A] {p q : Law A} (e : p.p = q.p) : p = q := by
    cases p; cases q; congr

theorem profile_of_rows
    (p : I → B.StarWord (Symbol (bits r)) k → ℝ)
    (q : I × I → B.EdgeWord (Symbol (bits r)) k → ℝ)
    (v : ∀ i, HasFrequency P' r u (starStat P' r k i) (p i))
    (w : ∀ z, HasFrequency P' r u (edgeStat P' r k z) (q z)) :
    Types.Profile (trials P' k u) p q := by
  constructor
  · intro i
    simp_rw [draw_joint P' r k u]
    exact v i
  · intro z
    simp_rw [draw_joint P' r k u]
    exact w z

omit [Fintype W] in
theorem freq_unique {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {U : ∀ n, Law (Ω n)}
    {Z : ∀ n, Ω n → W → ℝ} {p q : W → ℝ}
    (v : InProb U Z p) (w : InProb U Z q) (h : ∀ n i, Z n i ∈ Set.Icc 0 1) : p = q := by
  funext i
  have c : Continuous (fun y : W → ℝ => y i) := continuous_apply i
  exact tendsto_nhds_unique
    (v.average _ c.continuousAt isCompact_Icc c.continuousOn h)
    (w.average _ c.continuousAt isCompact_Icc c.continuousOn h)

theorem same_edge (z : I × I) {p q : B.EdgeWord (Symbol (bits r)) k → ℝ}
    (v : HasFrequency P' r u (edgeStat P' r k z) p)
    (w : HasFrequency P' r u (edgeStat P' r k z) q) : p = q :=
  freq_unique v w (fun _ _ => freq_bounded _ _ _)

theorem missing_edge (i j : I) (h : ¬ ∃ a, B.dst i a = j) :
    HasFrequency P' r u (edgeStat P' r k (i,j)) 0 := by
  have d : B.degTo i j = 0 := by
    rw [Types.degTo,Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem (fun a t => h ⟨a,(B.mem_slots _ _ _).mp t⟩)
  have e (n g y) : edgeStat P' r k (i,j) n g y = 0 := by
    funext w
    simp [edgeStat,freq,block_count,d]
  intro A m
  have a := mem_of_mem_nhds m
  simp only [e,Law.prob,if_neg (not_not.mpr a),Law.avg_const]
  exact tendsto_const_nhds

theorem assemble_edges {R : ∀ i, Fin (B.deg i) → (B.EdgeWord (Symbol (bits r)) k → ℝ) → Prop}
    (h : ∀ i j, ∃ p, R i j p ∧ HasFrequency P' r u (edgeStat P' r k (i,B.dst i j)) p) :
    ∃ q : I × I → B.EdgeWord (Symbol (bits r)) k → ℝ, (∀ z, HasFrequency P' r u (edgeStat P' r k z) (q z)) ∧
          ∀ i j, R i j (q (i,B.dst i j)) := by
  have ex : ∀ z, ∃ p, HasFrequency P' r u (edgeStat P' r k z) p := by
    rintro ⟨i,j⟩
    by_cases t : ∃ a, B.dst i a = j
    · obtain ⟨a,rfl⟩ := t
      obtain ⟨p,_,f⟩ := h i a
      exact ⟨p,f⟩
    exact ⟨0,missing_edge P' r k u i j t⟩
  choose q e using ex
  refine ⟨q,e,?_⟩
  intro i j
  obtain ⟨p,r,f⟩ := h i j
  rw [same_edge P' _ k u _ (e _) f]
  exact r

end Types.Parts
end GaussianWave

end

/-!
# Identification from ordered continuous tests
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

open Types.Parts

def Ordered : Prop :=
  ∀ k, ∀ᶠ r in atTop,
  ∃ (P : ℕ → B.Parts) (f : ∀ n, Shuffle (P n).color → (P n).Site → ℝ),
    Tendsto (fun n => ((P n).N : ℝ)) atTop atTop ∧
    (∀ i, Reads P f X.μ r D (D.root E i)
      ⟨_,D.ball_finite (D.root E i) (k+1)⟩ (starStat P r k i)) ∧
    (∀ i j, Reads P f X.μ r D (D.root E i)
      ⟨_,D.lens_finite (D.root E i) (D.site (D.root_type E i) (some j)) k⟩
      (edgeStat P r k (i,B.dst i j)))

theorem ordered_profiles (l : ℝ) (o : X.Ordered E) : X.Profiles E l := by
  intro k η a s b
  filter_upwards [o k] with r z
  obtain ⟨P,f,grow,stars,edges⟩ := z
  choose p ps vs using fun i => (stars i).convergence grow l a b
  let u := coded l P r f η b
  obtain ⟨q,ve,pe⟩ := assemble_edges P r k u
    (R := fun i j => D.Records X.μ l r η s
      ⟨_,D.lens_finite (D.root E i) (D.site (D.root_type E i) (some j)) k⟩)
    (fun i j => (edges i j).convergence grow l a b)
  exact ⟨P,f,p,q,grow,profile_of_rows P r k u p q vs ve,ps,pe⟩

end Process

theorem comparison_of_ordered (D : TypedTree B V) (E : Expanding B) (h : D.IsRegular l) :
    ∃ Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧ (Y.unitWave E).rootSecond E = 1 ∧
      ∀ X : Process D, (∃ t : ℝ, 0 < t ∧ (X.warm Y t).Ordered E) →
        (X.Eigen (D.covariance l) → X.μ = Y.μ) ∧
        (l ∉ E.excluded → X.CenteredSolution l →
          X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ) := by
  obtain ⟨Y,G,N,u,q⟩ := comparison_of_profiles D E h
  refine ⟨Y,G,N,u,?_⟩
  rintro X ⟨t,ht,o⟩
  exact q X ⟨t,ht,(X.warm Y t).ordered_profiles E l o⟩

end GaussianWave

end

/-!
# A simultaneous choice of graph sizes for decreasing heights

A threshold is a function of the desired accuracy. A finite family
of requirements is met by taking the maximum at each accuracy.
-/

noncomputable section
namespace GaussianWave
open Filter Topology Counting Quant
open scoped Classical

def Late (p : (ℕ → ℕ) → Prop) : Prop :=
  ∃ b : ℕ → ℕ, ∀ φ, b ≤ φ → p φ

namespace Late

theorem mono {p q : (ℕ → ℕ) → Prop} (h : Late p) (f : ∀ φ, p φ → q φ) : Late q := by
  obtain ⟨b,w⟩ := h
  exact ⟨b,fun φ e => f φ (w φ e)⟩

theorem and {p q : (ℕ → ℕ) → Prop} (h : Late p) (g : Late q) :
    Late (fun φ => p φ ∧ q φ) := by
  obtain ⟨a,u⟩ := h
  obtain ⟨b,v⟩ := g
  exact ⟨a ⊔ b,fun φ e => ⟨u φ (le_sup_left.trans e),v φ (le_sup_right.trans e)⟩⟩

theorem all {J : Type} [Fintype J] {p : (ℕ → ℕ) → J → Prop}
    (h : ∀ j, Late (fun φ => p φ j)) : Late (fun φ => ∀ j, p φ j) := by
  unfold Late at h
  choose b w using h
  refine ⟨fun n => Finset.univ.sup (fun j => b j n),?_⟩
  exact fun φ e j => w j φ (fun n => (Finset.le_sup (f := fun j => b j n)
    (Finset.mem_univ j)).trans (e n))

theorem pick {p : (ℕ → ℕ) → Prop} (h : Late p) :
    ∃ φ, Tendsto φ atTop atTop ∧ p φ := by
  obtain ⟨b,w⟩ := h
  refine ⟨fun n => max n (b n),tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_id,
    w _ (fun _ => le_max_right _ _)⟩

theorem along {E : Type} [PseudoMetricSpace E] {x : E} {y : ℕ → E} {f : ℕ → ℕ → E}
    (u : ∀ m, Tendsto (f m) atTop (𝓝 (y m))) (v : Tendsto y atTop (𝓝 x)) :
    Late (fun φ => Tendsto (fun m => f m (φ m)) atTop (𝓝 x)) := by
  have h (m : ℕ) := eventually_atTop.1
    (Metric.tendsto_nhds.mp (u m) _ (inv_pos.mpr (step_pos m)))
  choose b w using h
  refine ⟨b,fun φ g => Metric.tendsto_nhds.mpr ?_⟩
  intro ε a
  filter_upwards [fine.eventually (gt_mem_nhds (half_pos a)),
    Metric.tendsto_nhds.mp v _ (half_pos a)] with m e t
  exact lt_of_le_of_lt (dist_triangle _ (y m) _)
    (by simpa using add_lt_add ((w m _ (g m)).trans e) t)

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {P : ∀ n, Law (Ω n)}
    {E : Type} [PseudoMetricSpace E] {x : E} {y : ℕ → E} {f : ℕ → ∀ n, Ω n → E}

theorem inProb (u : ∀ m, InProb P (f m) (y m)) (v : Tendsto y atTop (𝓝 x)) :
    Late (fun φ => InProb (fun m => P (φ m)) (fun m => f m (φ m)) x) := by
  have h (m : ℕ) := eventually_atTop.1
    ((u m _ (Metric.ball_mem_nhds _ (inv_pos.mpr (step_pos m)))).eventually
      (gt_mem_nhds (inv_pos.mpr (step_pos m))))
  choose b w using h
  refine ⟨b,fun φ g A e => ?_⟩
  obtain ⟨ε,a,z⟩ := Metric.mem_nhds_iff.mp e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds fine
  · exact Eventually.of_forall (fun m => Law.prob_nonneg _ _)
  filter_upwards [fine.eventually (gt_mem_nhds (half_pos a)),
    Metric.tendsto_nhds.mp v _ (half_pos a)] with m d t
  apply le_trans _ (w m _ (g m)).le
  apply Law.prob_mono
  intro i r j
  exact r (z (lt_of_le_of_lt (dist_triangle _ (y m) _)
    (by simpa using add_lt_add ((Metric.mem_ball.mp j).trans d) t)))

end Late
end GaussianWave

end

/-!
# A single finite Gaussian with two spectral scales

After multiplying by s, the fixed-height covariance contributes s Mη.
The other covariance contributes Im Gδ / 2 and realizes the independent
wave part of warming with t = 1 as δ goes to zero.
-/

noncomputable section
namespace GaussianWave
open Filter Topology Counting Quant
open scoped Classical

namespace Warming
def height (m : ℕ) := (step m)⁻¹
def factor (s : ℝ) (m : ℕ) := (2*s*height m)⁻¹

theorem pos (m : ℕ) : 0 < height m := inv_pos.mpr (step_pos m)
theorem positive {s : ℝ} (b : 0 < s) (m : ℕ) : 0 < factor s m := by
  unfold factor
  have := pos m
  positivity

theorem down : Tendsto height atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨fine,Eventually.of_forall pos⟩

theorem cancel {s : ℝ} (b : 0 < s) (m : ℕ) (x : ℝ) :
    s * (factor s m * (height m * x)) = (1/2) * x := by
  have := pos m
  unfold factor
  field_simp

end Warming

open Fintype Config Config.Numbering Warming
attribute [local instance 2000] Types.Parts.shFinite
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (P : B.Parts) (l : ℝ) {η s : ℝ}

def combined (η s : ℝ) (m : ℕ) (g : Shuffle P.color) :=
  P.noiseMatrix l η g + factor s m • P.noiseMatrix l (height m) g

theorem combined_pos (a : 0 < η) (b : 0 < s) (m : ℕ) (g : Shuffle P.color) :
    (P.combined l η s m g).PosDef :=
  (finiteNoise_positive (P.hermitian (P.draw g)) l a).add
    ((finiteNoise_positive (P.hermitian (P.draw g)) l (pos m)).smul (Warming.positive b m))

theorem combined_det (a : 0 < η) (b : 0 < s) (m : ℕ) (g : Shuffle P.color) :
    (P.noiseMatrix l η g).det ≤ (P.combined l η s m g).det := by
  have h := P.hermitian (P.draw g)
  simp only [combined,noiseMatrix,finiteNoise_eq h l a,finiteNoise_eq h l (pos m),
    Eigenbasis.scale,Eigenbasis.plus,Eigenbasis.det]
  exact Finset.prod_le_prod (fun _ _ => (window_pos _ a _).le)
    (fun _ _ => le_add_of_nonneg_right (mul_nonneg (Warming.positive b m).le (window_pos _ (pos m) _).le))

theorem combined_entropy (a : 0 < η) (b : 0 < s) (m : ℕ) (g : Shuffle P.color) :
    entropy (Ambient.gaussianLaw (P.noiseMatrix l η g) s) ≤
      entropy (Ambient.gaussianLaw (P.combined l η s m g) s) := by
  have p : (P.noiseMatrix l η g).PosDef := finiteNoise_positive (P.hermitian (P.draw g)) l a
  rw [(Ambient.gaussian_entropy p b).2,(Ambient.gaussian_entropy (P.combined_pos l a b m g) b).2]
  have t := Real.log_le_log p.det_pos (P.combined_det l a b m g)
  linarith

end Types.Parts
end GaussianWave

end
