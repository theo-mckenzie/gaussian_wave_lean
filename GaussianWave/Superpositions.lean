import GaussianWave.WindowAverages
import GaussianWave.WindowPerturbations

/-! # Haar normalization of a real spectral projection
The law is carried by the unit sphere in the projected space and invariant
under every orthogonal transformation preserving that space.
-/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Superposition
open Eigenbasis

variable {J : Type} [Fintype J] [DecidableEq J] {M : Matrix J J ℝ}

def length₂ (x : J → ℝ) := Real.sqrt (energy x)
def unitDir (x : J → ℝ) := (length₂ x)⁻¹ • x
def direction (P : Matrix J J ℝ) (ξ : J → ℝ) := unitDir (P *ᵥ ξ)
def raw (P : Matrix J J ℝ) (ξ : J → ℝ) := (Real.sqrt P.rank)⁻¹ • (P *ᵥ ξ)

omit [DecidableEq J] in
theorem length_square (x : J → ℝ) : length₂ x ^ 2 = energy x :=
  Real.sq_sqrt (energy_nonneg _)

omit [DecidableEq J] in
theorem unit_length {x : J → ℝ} (h : 0 < energy x) : length₂ (unitDir x) = 1 := by
  have e : energy (unitDir x) = 1 := by
    rw [unitDir,energy_smul,inv_pow,length_square,inv_mul_cancel₀ h.ne']
  rw [length₂,e,Real.sqrt_one]

omit [DecidableEq J] in
theorem measurable_direction (P : Matrix J J ℝ) : Measurable (direction P) := by
  have c : Continuous (fun x => length₂ (P *ᵥ x)) := by
    exact (show Continuous energy by unfold energy; fun_prop).sqrt.comp (continuous_applyMatrix P)
  exact c.measurable.inv.smul (continuous_applyMatrix P).measurable

variable (h : M.IsHermitian) (a b : ℝ)

theorem live_sphere (p : 0 < (band h a b).rank) :
    ∀ᵐ ξ ∂iid J, length₂ (direction (band h a b) ξ) = 1 ∧
      band h a b *ᵥ direction (band h a b) ξ = direction (band h a b) ξ := by
  filter_upwards [energy_positive h a b p] with ξ q
  refine ⟨unit_length q,?_⟩
  rw [direction,unitDir,mulVec_smul,mulVec_mulVec,band_idem]

theorem projected_invariant (U : unitaryGroup J ℝ)
    (m : U.val * band h a b * U.valᵀ = band h a b) :
    ((iid J).map (band h a b).mulVec).map U.val.mulVec = (iid J).map (band h a b).mulVec := by
  let P := band h a b
  haveI := gaussian_matrix (μ := iid J) P
  haveI := gaussian_matrix (μ := (iid J).map P.mulVec) U.val
  have u : CenteredCov ((iid J).map P.mulVec) P := by
    have v := (iid_cov J).map (band h a b)
    rw [mul_one,band_symm,band_idem] at v
    exact v
  have v := u.map U.val
  rw [show U.val * P * U.valᵀ = P from m] at v
  exact gaussian_unique v u

theorem direction_invariant (U : unitaryGroup J ℝ)
    (m : U.val * band h a b * U.valᵀ = band h a b) :
    ((iid J).map (direction (band h a b))).map U.val.mulVec =
      (iid J).map (direction (band h a b)) := by
  have w : Measurable (unitDir (J := J)) := by
    have c : Continuous (length₂ (J := J)) := by unfold length₂ energy; fun_prop
    exact c.measurable.inv.smul measurable_id'
  have v : U.val.mulVec ∘ unitDir = unitDir ∘ U.val.mulVec := by
    funext x
    simp only [Function.comp_apply,unitDir,length₂,mulVec_smul,energy_of_isometry _ (ortho U)]
  have t : direction (band h a b) = unitDir ∘ (band h a b).mulVec := rfl
  rw [t,← Measure.map_map w (continuous_applyMatrix _).measurable,
    Measure.map_map (continuous_applyMatrix _).measurable w,v,← Measure.map_map w
      (continuous_applyMatrix _).measurable,projected_invariant h a b U m]

/-- Characterization by the sphere and its orthogonal invariance. -/
def HaarOn (P : Matrix J J ℝ) (μ : Measure (J → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ y ∂μ, length₂ y = 1 ∧ P *ᵥ y = y) ∧
  ∀ U : unitaryGroup J ℝ, U.val * P * U.valᵀ = P → μ.map U.val.mulVec = μ

theorem haar_window (p : 0 < (band h a b).rank) :
    HaarOn (band h a b) ((iid J).map (direction (band h a b))) := by
  refine ⟨Measure.isProbabilityMeasure_map (measurable_direction _).aemeasurable,?_,
    direction_invariant h a b⟩
  have c : Continuous (length₂ (J := J)) := by unfold length₂ energy; fun_prop
  exact (ae_map_iff (measurable_direction _).aemeasurable
    ((measurableSet_eq_fun c.measurable measurable_const).inter
      (measurableSet_eq_fun (continuous_applyMatrix _).measurable measurable_id'))).mpr
        (live_sphere h a b p)

omit [DecidableEq J] in
theorem labels_exact (P : Matrix J J ℝ) (ξ : J → ℝ) :
    labels P ((card J : ℝ)/P.rank) ξ = Real.sqrt (card J) • raw P ξ := by
  rw [labels,smul_mulVec,raw,smul_smul,Real.sqrt_div (by positivity),div_eq_mul_inv]

end Superposition
end GaussianWave

end

/-! # Both normalizations in a moving interval -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace Superposition
inductive Scaling where
  | gaussian
  | haar
  deriving DecidableEq, Fintype
end Superposition

namespace Types.Parts
open Superposition
variable (P : B.Parts) (g : Shuffle P.color) (ξ : P.Site → ℝ) (a b : ℝ)

def vector (s : Scaling) := match s with
  | .gaussian => Superposition.raw (P.proj g a b) ξ
  | .haar => Superposition.direction (P.proj g a b) ξ

def weightFor (s : Scaling) := match s with
  | .gaussian => P.fraction g a b
  | .haar => P.powerShare g a b ξ

def amplify (x : P.Site → ℝ) := Real.sqrt P.N • x

theorem amplify_gaussian :
    P.amplify (P.vector g ξ a b .gaussian) = P.sampleGaussian g a b ξ := by
  unfold amplify sampleGaussian
  rw [← P.sites,labels_exact]
  rfl

theorem amplify_formula (s : Scaling) :
    P.amplify (P.vector g ξ a b s) =
      (Real.sqrt (P.weightFor g ξ a b s))⁻¹ • (P.proj g a b *ᵥ ξ) := by
  cases s
  · rw [amplify_gaussian,sampleGaussian,Superposition.labels,smul_mulVec,
      weightFor,fraction_eq_rank,← Real.sqrt_inv,inv_div]
  rw [amplify,vector,Superposition.direction,unitDir,length₂,smul_smul,weightFor,powerShare,
    Real.sqrt_div (Superposition.energy_nonneg _),inv_div,div_eq_mul_inv]

theorem squareMean_amplify (x : P.Site → ℝ) :
    P.squareMean (P.amplify x) = Superposition.energy x := by
  rw [squareMean_eq,amplify,Superposition.energy_smul,Real.sq_sqrt (Nat.cast_nonneg _),
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr P.size).ne']

theorem amplified_gap (x y : P.Site → ℝ) {δ : ℝ} (p : 0 < δ)
    (D : TypedTree B V) (E : Expanding B) (k : ℕ)
    (m : perturbCost D E k * Superposition.energy (x-y) ≤ δ^3) :
    ballDist D E k (P.empirical D E g (P.amplify x))
      (P.empirical D E g (P.amplify y)) ≤ δ := by
  apply perturb_lp _ _ _ _ _ _ _ p
  rw [show P.amplify x - P.amplify y = P.amplify (x-y) from (smul_sub _ _ _).symm,
    squareMean_amplify]
  exact m

theorem scalar_gap (f u : P.Site → ℝ) (p q : ℝ) :
    P.squareMean (p • f - q • u) ≤
      2*(p-q)^2*P.squareMean f + 2*q^2*P.squareMean (f-u) := by
  unfold squareMean
  rw [← Law.mean_const_mul,← Law.mean_const_mul,← Law.mean_add]
  apply Law.mono
  intro i
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  linarith [sq_nonneg ((p-q)*f i - q*(f i-u i))]

end Types.Parts
end GaussianWave

end

/-! # A shared graph and Gaussian draw, with centers varying near one window -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Superposition

variable {D : TypedTree B V} {E : Expanding B} (W : WindowSpec D E)
    (ll : D.IsRegular W.lo) (rr : D.IsRegular W.hi)
    (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    {l h : ℝ} (L : W.lo = l-h) (R : W.hi = l+h)

def Trial.scaled (z : Trial Z) (s : Scaling) (a b : ℝ) :=
  (Z z.n).amplify ((Z z.n).vector z.graph z.coeff a b s)

def Trial.base (z : Trial Z) (s : Scaling) (a b : ℝ) :=
  (Z z.n).weightFor z.graph z.coeff a b s

theorem Trial.base_sq (z : Trial Z) (a b : ℝ) :
    (Z z.n).squareMean (z.unscaled Z a b) = z.power Z a b := by
  rw [squareMean_eq]
  rfl

theorem Trial.scaled_eq (z : Trial Z) (s : Scaling) (a b : ℝ) :
    z.scaled Z s a b = (Real.sqrt (z.base Z s a b))⁻¹ • z.unscaled Z a b :=
  amplify_formula _ _ _ _ _ _

theorem Trial.gauss_eq (z : Trial Z) (a b : ℝ) :
    z.gauss Z a b = (Real.sqrt (z.frac Z a b))⁻¹ • z.unscaled Z a b :=
  (amplify_gaussian _ _ _ _ _).symm.trans (z.scaled_eq Z .gaussian _ _)

include grow ll rr L R

theorem moving_weight (s : Scaling) :
    Tendsto (fun t : Trial Z × ℝ => t.1.base Z s (t.2-h) (t.2+h))
      (high Z ×ˢ 𝓝 l) (𝓝 W.weight) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [nearby_control W ll rr Z grow L R e] with t q
  rw [Real.dist_eq]
  cases s
  · exact q.1
  exact q.2.1

theorem moving_difference :
    Tendsto (fun t : Trial Z × ℝ => (Z t.1.n).squareMean
      (t.1.unscaled Z (t.2-h) (t.2+h) - t.1.unscaled Z W.lo W.hi))
      (high Z ×ˢ 𝓝 l) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [nearby_control W ll rr Z grow L R e] with t q
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (squareMean_nonneg _ _)]
  exact q.2.2

theorem scaled_difference (s : Scaling) :
    Tendsto (fun t : Trial Z × ℝ => (Z t.1.n).squareMean
      (t.1.scaled Z s (t.2-h) (t.2+h) - t.1.gauss Z W.lo W.hi))
      (high Z ×ˢ 𝓝 l) (𝓝 0) := by
  have z := moving_weight W ll rr Z grow L R
  have p := (Real.sqrt_pos.mpr W.mass).ne'
  have m := (z s).sqrt.inv₀ p
  have n : Tendsto (fun t : Trial Z × ℝ => (Real.sqrt (t.1.frac Z W.lo W.hi))⁻¹)
      (high Z ×ˢ 𝓝 l) (𝓝 (Real.sqrt W.weight)⁻¹) :=
    ((fixed_fraction W Z grow).sqrt.inv₀ p).comp tendsto_fst
  have t := ((((m.sub n).pow 2).const_mul 2).mul (z .haar)).add
    (((n.pow 2).const_mul 2).mul (moving_difference W ll rr Z grow L R))
  simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,zero_mul,add_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => squareMean_nonneg _ _)
  intro u
  dsimp only
  rw [Trial.scaled_eq,Trial.gauss_eq]
  have q := (Z u.1.n).scalar_gap (u.1.unscaled Z (u.2-h) (u.2+h))
    (u.1.unscaled Z W.lo W.hi) (Real.sqrt (u.1.base Z s (u.2-h) (u.2+h)))⁻¹
      (Real.sqrt (u.1.frac Z W.lo W.hi))⁻¹
  rw [Trial.base_sq] at q
  exact q

theorem moving_lp (s : Scaling) (k : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t : Trial Z × ℝ in high Z ×ˢ 𝓝 l,
      ballDist D E k (t.1.observations Z D E (t.1.scaled Z s (t.2-h) (t.2+h)))
        (t.1.observations Z D E (t.1.gauss Z W.lo W.hi)) ≤ ε := by
  have q := (scaled_difference W ll rr Z grow L R s).const_mul (perturbCost D E k)
  rw [mul_zero] at q
  filter_upwards [q.eventually (ge_mem_nhds (pow_pos p 3))] with t a
  exact perturb_lp _ _ _ _ _ _ _ p a

end Types.Parts
end GaussianWave

end

/-! # Simultaneous projections on an arbitrary compact regular set
The compactness argument applies to a single draw of the entire vector.
-/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Superposition

theorem compact_selection {A : Type} {F : Filter A} {Λ : Set ℝ} (c : IsCompact Λ)
    (p : A → ℝ → Prop)
    (q : ∀ l ∈ Λ, ∀ᶠ z : A × ℝ in F ×ˢ 𝓝[Λ] l, p z.1 z.2) :
    ∀ᶠ z in F, ∀ l ∈ Λ, p z l := by
  have r (x : Λ) : ∃ S : Set ℝ, S ∈ 𝓝 (x:ℝ) ∧
      ∀ᶠ z in F, ∀ l ∈ S, l ∈ Λ → p z l := by
    obtain ⟨u,hu,v,hv,e⟩ := eventually_prod_iff.mp (q x x.property)
    refine ⟨{l | l ∈ Λ → v l},eventually_nhdsWithin_iff.mp hv,?_⟩
    filter_upwards [hu] with z b
    exact fun _ t hl => e b (t hl)
  choose S a b using r
  obtain ⟨t,u⟩ := c.elim_nhds_subcover' (fun x h => S ⟨x,h⟩) (fun x h => a ⟨x,h⟩)
  have z : ∀ᶠ w in F, ∀ x ∈ t, ∀ l ∈ S x, l ∈ Λ → p w l :=
    (t.finite_toSet.eventually_all).mpr (fun x _ => b x)
  filter_upwards [z] with w m
  intro l hl
  obtain ⟨x,hx,y⟩ := mem_iUnion₂.mp (u hl)
  exact m x hx l y hl

end Superposition

namespace Types.Parts
open Superposition
variable (D : TypedTree B V) (E : Expanding B) (k : ℕ)
    (Λ : Set ℝ) (c : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (P : B.Parts) (g : Shuffle P.color) (ξ : P.Site → ℝ)

def stable (l h ε : ℝ) :=
  0 < (P.proj g (l-h) (l+h)).rank ∧ 0 < P.powerShare g (l-h) (l+h) ξ ∧
  ∀ s : Scaling, ballDist D E k
    (P.empirical D E g (P.amplify (P.vector g ξ (l-h) (l+h) s))) (waveProfile D E l 1) ≤ ε

include r grow in
theorem local_stable {l h ε : ℝ} (hl : l ∈ Λ) (e : 0 < ε)
    (W : WindowSpec D E) (a : W.lo = l-h) (b : W.hi = l+h)
    (u : D.IsRegular W.lo) (v : D.IsRegular W.hi)
    (w : ballDist D E k W.reference (waveProfile D E l 1) < ε/4) :
    ∀ᶠ t : Trial Z × ℝ in high Z ×ˢ 𝓝[Λ] l,
      (Z t.1.n).stable D E k t.1.graph t.1.coeff t.2 h ε := by
  have d : 0 < ε/4 := by positivity
  have f := fixed_gaussian W Z grow
  have q := ((ballDist_continuous D E k).tendsto (W.reference,W.reference)).comp
    (f.prodMk_nhds (tendsto_const_nhds (x := W.reference)))
  have x := ((wave_continuous D E Λ r (D.covariance_continuous E Λ r) 1
    ⟨zero_le_one,le_rfl⟩ l hl).tendsto)
  have y := ((ballDist_continuous D E k).tendsto _).comp
    ((tendsto_const_nhds (x := waveProfile D E l 1)).prodMk_nhds x)
  have m := (q.eventually (gt_mem_nhds ((ballDist_self D E k W.reference).trans_lt d))).prod_mk
    (y.eventually (gt_mem_nhds ((ballDist_self D E k (waveProfile D E l 1)).trans_lt d)))
  have n := moving_weight W u v Z grow a b
  have j := ((n .gaussian).eventually (lt_mem_nhds W.mass)).and
    ((n .haar).eventually (lt_mem_nhds W.mass))
  have z := eventually_all.mpr fun s => moving_lp W u v Z grow a b s k d
  filter_upwards [m,(j.and z).filter_mono (Filter.prod_mono le_rfl nhdsWithin_le_nhds)]
    with t q t'
  obtain ⟨⟨f₁,f₂⟩,g₁⟩ := t'
  change 0 < (Z t.1.n).fraction t.1.graph (t.2-h) (t.2+h) at f₁
  rw [fraction_eq_rank,lt_div_iff₀ (Nat.cast_pos.mpr (Z t.1.n).size),zero_mul] at f₁
  refine ⟨Nat.cast_pos.mp f₁,f₂,fun s => ?_⟩
  have p := (ballDist_triangle D E k _ _ _).trans
    (add_le_add (g₁ s) (show ballDist D E k
      (t.1.observations Z D E (t.1.gauss Z W.lo W.hi)) W.reference ≤ ε/4 from le_of_lt q.1))
  have t₁ := (ballDist_triangle D E k _ _ _).trans (add_le_add p w.le)
  have t₂ := (ballDist_triangle D E k _ _ _).trans (add_le_add t₁
    (show ballDist D E k (waveProfile D E l 1) (waveProfile D E t.2 1) ≤ ε/4 from le_of_lt q.2))
  exact t₂.trans (by linarith)

include c r grow in
theorem compact_stable {ε : ℝ} (e : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ᶠ z : Trial Z in high Z, ∀ l ∈ Λ,
        (Z z.n).stable D E k z.graph z.coeff l h ε := by
  obtain ⟨h₀,p,t⟩ := reference_uniform D E Λ c r k (show 0 < ε/4 by positivity)
  refine ⟨h₀,p,fun h a b => compact_selection c _ ?_⟩
  intro l hl
  obtain ⟨W,u,v,w,x,y⟩ := t h a b l hl
  exact local_stable D E k Λ r Z grow hl e W u v w x y

end Types.Parts
end GaussianWave

end

/-! # Simultaneous superpositions and adversarial perturbations -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Superposition Warming

variable (D : TypedTree B V) (E : Expanding B) (k : ℕ)
    (Λ : Set ℝ) (c : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (P : B.Parts)

/-- An existential threshold test for the supremum. Both normalizations and
all perturbations of the unamplified vector within the tolerance are tested
on the same Gaussian vector. No measurable selection of a bad center is needed. -/
def superFailure (h ε τ : ℝ) (g : Shuffle P.color) (ξ : P.Site → ℝ) :=
  ∃ l ∈ Λ, (P.proj g (l-h) (l+h)).rank = 0 ∨
    ∃ (s : Scaling) (v : P.Site → ℝ), length₂ v ≤ τ ∧ ε <
      ballDist D E k (P.empirical D E g (P.amplify (P.vector g ξ (l-h) (l+h) s + v)))
        (waveProfile D E l 1)

def tolerance (ε : ℝ) := Real.sqrt ((ε/2)^3 / perturbCost D E k)

theorem tolerance_pos {ε : ℝ} (e : 0 < ε) : 0 < tolerance D E k ε :=
  Real.sqrt_pos.mpr (div_pos (pow_pos (half_pos e) _) (perturb_positive _ _ _))

theorem stable_accepts {h ε τ : ℝ} (e : 0 < ε) (p : τ ≤ tolerance D E k ε)
    (g : Shuffle P.color) (ξ : P.Site → ℝ)
    (t : ∀ l ∈ Λ, P.stable D E k g ξ l h (ε/2)) :
    ¬P.superFailure D E k Λ h ε τ g ξ := by
  rintro ⟨l,hl,w⟩
  obtain ⟨m,_,q⟩ := t l hl
  rcases w with z|⟨s,v,u,f⟩
  · exact m.ne' z
  have a := (Real.sqrt_le_sqrt_iff (div_nonneg (pow_nonneg (half_pos e).le 3)
    (perturb_positive D E k).le)).mp (u.trans p)
  rw [le_div_iff₀ (perturb_positive D E k),mul_comm] at a
  let x := P.vector g ξ (l-h) (l+h) s
  have b := P.amplified_gap g (x+v) x (half_pos e) D E k (by rw [add_sub_cancel_left]; exact a)
  exact f.not_ge ((ballDist_triangle D E k _ _ _).trans
    ((add_le_add b (q s)).trans_eq (add_halves _)))

include c r grow in
theorem simultaneous_superpositions {ε : ℝ} (e : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      Tendsto (fun n => (Z n).chance
        ((Z n).superFailure D E k Λ h ε (tolerance D E k ε))) atTop (𝓝 0) := by
  obtain ⟨h₀,p,t⟩ := compact_stable D E k Λ c r Z grow (half_pos e)
  refine ⟨h₀,p,fun h a b => ?_⟩
  have u := (high_iff Z _).mp (t h a b)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun _ => chance_nonneg _ _)
  intro n
  exact chance_mono _ fun g ξ w q => (Z n).stable_accepts D E k Λ e le_rfl g ξ q w

include c r grow in
theorem diagonal_superpositions :
    ∃ h ε : ℕ → ℝ, Antitone h ∧ Antitone ε ∧ Tendsto h atTop (𝓝 0) ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 < h n ∧ 0 < ε n) ∧
      Tendsto (fun n => (Z n).chance ((Z n).superFailure D E k Λ
        (h n) (ε n) (tolerance D E k (ε n)))) atTop (𝓝 0) := by
  choose d p t using fun j => simultaneous_superpositions D E k Λ c r Z grow (pos j)
  obtain ⟨w,b,q,m⟩ := width_selection d p
  let A (j n : ℕ) := (Z n).chance ((Z n).superFailure D E k Λ
    (w j) (height j) (tolerance D E k (height j))) ≤ height j
  have a (j) : ∀ᶠ n in atTop, A j n :=
    (t j (w j) (m j).1 (m j).2).eventually (ge_mem_nhds (pos j))
  obtain ⟨u,v,f,y⟩ := select_late A a
  have z := (down.mono_right nhdsWithin_le_nhds).comp f
  have l : Antitone height := by
    intro i j h
    unfold height Quant.step
    gcongr
  refine ⟨w ∘ u,height ∘ u,b.comp_monotone v,l.comp_monotone v,q.comp f,z,
    fun n => ⟨(m _).1,pos _⟩,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (.of_forall fun _ => chance_nonneg _ _) y

end Types.Parts
end GaussianWave

end

/-! # Measurability of the simultaneous event, even for uncountably many centers -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Superposition Sampling
variable (D : TypedTree B V) (E : Expanding B) (k : ℕ) (Λ : Set ℝ)
    (P : B.Parts) (g : Shuffle P.color) (h ε τ : ℝ)

theorem empirical_continuous : Continuous (P.empirical D E g) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [empirical,freshObserved,uniform_integral,Law.mean_uniform]
  refine (tendsto_finset_sum _ fun w _ => ?_).div_const _
  have c : Continuous (fun y => P.freshBall D E j i g y w) := by
    apply continuous_pi
    intro r
    exact continuous_apply _
  exact (f.continuous.comp c).tendsto x

def excursion (A : Matrix P.Site P.Site ℝ) :=
  {x : P.Site → ℝ | ∃ l ∈ Λ, P.proj g (l-h) (l+h) = A ∧
    ∃ v, length₂ v ≤ τ ∧ ε < ballDist D E k
      (P.empirical D E g (P.amplify (x+v))) (waveProfile D E l 1)}

theorem excursion_open (A : Matrix P.Site P.Site ℝ) :
    IsOpen (P.excursion D E k Λ g h ε τ A) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨l,a,b,v,u,e⟩
  have c : Continuous (fun y => P.amplify (y+v)) := by unfold amplify; fun_prop
  have q := (ballDist_continuous D E k).comp
    (((P.empirical_continuous D E g).comp c).prodMk (continuous_const (y := waveProfile D E l 1)))
  filter_upwards [(q.tendsto x).eventually (lt_mem_nhds e)] with y p
  exact ⟨l,a,b,v,u,p⟩

def fromMatrix (A : Matrix P.Site P.Site ℝ) (s : Scaling) : (P.Site → ℝ) → (P.Site → ℝ) :=
  match s with
  | .gaussian => Superposition.raw A
  | .haar => Superposition.direction A

theorem fromMatrix_measurable (A : Matrix P.Site P.Site ℝ) (s : Scaling) :
    Measurable (P.fromMatrix A s) := by
  cases s
  · exact (continuous_const.smul (continuous_applyMatrix A)).measurable
  exact measurable_direction A

def selectMatrix (T : Set P.Site) :=
  let U := (P.hermitian (P.draw g)).eigenvectorUnitary.val
  U * diagonal (fun i => if i ∈ T then (1:ℝ) else 0) * star U

theorem projection_select (a b : ℝ) :
    ∃ T : Set P.Site, P.proj g a b = P.selectMatrix g T := by
  refine ⟨{i | (P.hermitian (P.draw g)).eigenvalues i ∈ Icc a b},?_⟩
  simp [proj,Eigenbasis.band,Eigenbasis.apply,IntervalApprox.mask,selectMatrix]

theorem superFailure_measurable :
    MeasurableSet {ξ | P.superFailure D E k Λ h ε τ g ξ} := by
  let U := { _ξ : P.Site → ℝ | ∃ l ∈ Λ, (P.proj g (l-h) (l+h)).rank = 0 }
  let Y (T : Set P.Site) (s : Scaling) := (P.fromMatrix (P.selectMatrix g T) s) ⁻¹'
    P.excursion D E k Λ g h ε τ (P.selectMatrix g T)
  have m : MeasurableSet U := by
    by_cases e : ∃ l ∈ Λ, (P.proj g (l-h) (l+h)).rank = 0 <;> simp [U,e]
  suffices {ξ | P.superFailure D E k Λ h ε τ g ξ} = U ∪ ⋃ T, ⋃ s, Y T s by
    rw [this]
    exact m.union (MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun s =>
      (P.fromMatrix_measurable _ _) (P.excursion_open D E k Λ g h ε τ _).measurableSet)
  ext ξ
  rw [mem_union,mem_iUnion₂]
  have e (s : Scaling) (a b : ℝ) :
      P.vector g ξ a b s = P.fromMatrix (P.proj g a b) s ξ := by cases s <;> rfl
  constructor
  · rintro ⟨l,t,z|⟨s,v,w,r⟩⟩
    · exact Or.inl ⟨l,t,z⟩
    obtain ⟨T,b⟩ := P.projection_select g (l-h) (l+h)
    rw [e,b] at r
    exact Or.inr ⟨T,s,l,t,b,v,w,r⟩
  rintro (⟨l,t,z⟩|⟨T,s,l,t,b,v,w,r⟩)
  · exact ⟨l,t,Or.inl z⟩
  refine ⟨l,t,Or.inr ⟨s,v,w,?_⟩⟩
  rw [e,b]
  exact r

end Types.Parts
end GaussianWave

end

/-! # One schedule of widths for both normalizations and arbitrary vanishing errors -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Superposition
variable (D : TypedTree B V) (E : Expanding B) (k : ℕ)
    (Λ : Set ℝ) (c : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)
    (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
    (P : B.Parts)

theorem enlarge_error {h ε δ τ σ : ℝ} (e : 0 < ε) (d : δ ≤ ε/2)
    (p : τ ≤ tolerance D E k ε) (u : 0 ≤ σ) (g : Shuffle P.color) (ξ : P.Site → ℝ) :
    P.superFailure D E k Λ h ε τ g ξ → P.superFailure D E k Λ h δ σ g ξ := by
  rintro ⟨l,a,b|⟨s,v,m,t⟩⟩
  · exact ⟨l,a,Or.inl b⟩
  refine ⟨l,a,Or.inr ⟨s,0,?_,?_⟩⟩
  · simpa [length₂,Superposition.energy] using u
  rw [add_zero]
  have w := (Real.sqrt_le_sqrt_iff (div_nonneg (pow_nonneg (half_pos e).le 3)
    (perturb_positive D E k).le)).mp (m.trans p)
  rw [le_div_iff₀ (perturb_positive D E k),mul_comm] at w
  let f := P.vector g ξ (l-h) (l+h) s
  have b := P.amplified_gap g (f+v) f (half_pos e) D E k (by rw [add_sub_cancel_left]; exact w)
  have q := t.trans_le (ballDist_triangle D E k _ (P.empirical D E g (P.amplify f)) _)
  dsimp only [f] at *
  linarith

include c r grow in
theorem shrinking_superpositions :
    ∃ h : ℕ → ℝ, Antitone h ∧ Tendsto h atTop (𝓝 0) ∧ (∀ n, 0 < h n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) →
      Tendsto (fun n => (Z n).chance
        ((Z n).superFailure D E k Λ (h n) ε (τ n))) atTop (𝓝 0) := by
  obtain ⟨h,t,a,_,b,q,g,u⟩ := diagonal_superpositions D E k Λ c r Z grow
  refine ⟨h,a,b,fun n => (g n).1,fun ε e τ s => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (.of_forall fun _ => chance_nonneg _ _)
  filter_upwards [q.eventually (ge_mem_nhds (half_pos e)),
    s.eventually (ge_mem_nhds (tolerance_pos D E k e))] with n y z
  exact (Z n).chance_mono ((Z n).enlarge_error D E k Λ e y z
    (tolerance_pos D E k (g n).2).le)

include c r grow in
theorem iterated_superpositions {ε : ℝ} (e : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) → Tendsto (fun n => (Z n).chance
        ((Z n).superFailure D E k Λ h ε (τ n))) atTop (𝓝 0) := by
  obtain ⟨h₀,p,t⟩ := simultaneous_superpositions D E k Λ c r Z grow e
  refine ⟨h₀,p,fun h a b τ s => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (t h a b)
    (.of_forall fun _ => chance_nonneg _ _)
  filter_upwards [s.eventually (ge_mem_nhds (tolerance_pos D E k e))] with n y
  apply chance_mono
  rintro g ξ ⟨l,u,q|⟨m,v,w,x⟩⟩
  · exact ⟨l,u,Or.inl q⟩
  exact ⟨l,u,Or.inr ⟨m,v,w.trans y,x⟩⟩

end Types.Parts
end GaussianWave

end

/-! # Arbitrary eigenbasis, coefficient law and exact random-index moments -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Superposition IntervalApprox
variable (P : B.Parts) (g : Shuffle P.color) (b : P.Modes g) (l h : ℝ)

theorem eigen_coefficients :
    MeasurePreserving b.U.valᵀ.mulVec (iid P.Site) (iid P.Site) :=
  ⟨(continuous_applyMatrix _).measurable,
    iid_orthogonal _ (by rw [transpose_transpose]; exact ortho b.U)⟩

theorem basis_projection (u v : ℝ) : P.proj g u v = b.apply (mask u v) :=
  (RealBasis.canonical (P.hermitian (P.draw g))).independent b _

theorem mask_eq (i : P.Site) :
    mask (l-h) (l+h) (b.energy i) = if P.inWindow g b l h i then 1 else 0 := by
  have e : b.energy i ∈ Icc (l-h) (l+h) ↔ P.inWindow g b l h i := by
    rw [inWindow,Real.dist_eq,abs_le,mem_Icc]
    constructor <;> intro r <;> constructor <;> linarith
  simp [mask,e]

theorem eigen_expansion (ξ : P.Site → ℝ) :
    P.proj g (l-h) (l+h) *ᵥ ξ =
      ∑ i ∈ Finset.univ.filter (P.inWindow g b l h), (b.U.valᵀ *ᵥ ξ) i • b.vec i := by
  rw [basis_projection _ _ b,RealBasis.apply,star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial,← mulVec_mulVec,← mulVec_mulVec]
  funext j
  rw [Finset.sum_apply,mulVec,dotProduct,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal,mask_eq,Pi.smul_apply,smul_eq_mul,RealBasis.vec]
  split <;> ring

theorem vector_expansion (ξ : P.Site → ℝ) :
    P.vector g ξ (l-h) (l+h) .gaussian =
      (Real.sqrt (P.proj g (l-h) (l+h)).rank)⁻¹ •
        ∑ i ∈ Finset.univ.filter (P.inWindow g b l h), (b.U.valᵀ *ᵥ ξ) i • b.vec i := by
  rw [← eigen_expansion]
  rfl

theorem window_second (p : 0 < P.rankShare g b l h) (i j : P.Site) :
    (P.windowWeight g b l h p).mean
      (fun a => P.rescale g b a i * P.rescale g b a j) =
        P.proj g (l-h) (l+h) i j / P.fraction g (l-h) (l+h) := by
  rw [basis_projection _ _ b,RealBasis.apply,mul_apply,fraction_rank _ _ b]
  simp only [Law.mean,LinearMap.coe_mk,AddHom.coe_mk,windowWeight,roots,Law.uniform,
    P.sites,Finset.sum_div,mul_diagonal,star_eq_conjTranspose,conjTranspose_apply,star_trivial,
    rescale,Pi.smul_apply,smul_eq_mul,RealBasis.vec,mask_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have r : 0 < (P.N : ℝ) := Nat.cast_pos.mpr P.size
  have z := Real.sq_sqrt r.le
  field_simp
  linear_combination (b.U.val i a * (if P.inWindow g b l h a then 1 else 0) * b.U.val j a) * z

variable {D : TypedTree B V} {x : V} {C : ℝ} (T : P.Rows D x C) (y z : V)

/-- Uniform index held fixed throughout each cover. The value on empty
windows is set to zero, and positive rank has a separate probability bound. -/
def indexMoment :=
  if p : 0 < P.rankShare g b l h then
    (P.windowWeight g b l h p).mean (fun i => T.law.mean (fun j =>
      P.rescale g b i (T.site g j y) * P.rescale g b i (T.site g j z)))
  else 0

theorem moment_projection :
    P.indexMoment g b l h T y z =
      T.law.mean (fun j => P.proj g (l-h) (l+h) (T.site g j y) (T.site g j z)) /
        P.fraction g (l-h) (l+h) := by
  unfold indexMoment
  split
  next p =>
    rw [Law.swap]
    simp_rw [window_second]
    simp only [div_eq_mul_inv,Law.mean_mul_const]
  next p =>
    rw [fraction_rank _ _ b,le_antisymm (not_lt.mp p)
      (show 0 ≤ P.rankShare g b l h from Law.prob_nonneg _ _),div_zero]

theorem indexMoment_limit (E : Expanding B) (Z : ℕ → B.Parts)
    (T' : ∀ n, Rows (Z n) D x C)
    (basis : ∀ n g, (Z n).Modes g)
    (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop) (c : 0 ≤ C)
    (ha : D.traceMass E {l-h} = 0) (hb : D.traceMass E {l+h} = 0)
    (p : 0 < D.traceMass E (Icc (l-h) (l+h))) :
    InProb (lawOfGraphs Z) (fun n g => (Z n).indexMoment g (basis n g) l h (T' n) y z)
      (D.projection (l-h) (l+h) y z / D.traceMass E (Icc (l-h) (l+h))) := by
  simp_rw [moment_projection]
  exact Rows.projection_ratio E Z T' grow c ha hb y z p

end Types.Parts
end GaussianWave

end
