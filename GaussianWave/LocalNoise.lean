import GaussianWave.GaussianSampling

/-!
# Quantized convergence for two-root Gaussian sampling
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical
open Counting
namespace Sampling
open Quant
variable {W Y R : Type} [Fintype W] [Fintype Y] {d N : ℕ} {a : ℝ} {L : ℕ}

def wordCell (a : ℝ) {L : ℕ} (e : (Fin d → Symbol L) → W) (w : W) :=
  {x | e (code a L 0 x) = w}

omit [Fintype W] in
theorem word_meas (a : ℝ) (e : (Fin d → Symbol L) → W) (w : W) :
    MeasurableSet (wordCell a e w) :=
  (measurable_code a L 0) (Set.toFinite {z | e z = w}).measurableSet

variable {ν : Measure (Vec N)} [IsProbabilityMeasure ν]
    {μ : Measure (Vec d)} [IsProbabilityMeasure μ]

theorem word_mass (a : ℝ) (e : (Fin d → Symbol L) → W) (w : W) :
    ((discrete μ a L 0).recode e).p w = μ.real (wordCell a e w) := by
  have z := Law.observed_probability (P := μ) (measurable_code a L 0) e (fun z => z = w)
  rw [Law.prob,Law.mean] at z
  simp only [LinearMap.coe_mk,AddHom.coe_mk,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at z
  exact z

omit [Fintype W] in
theorem realized_words (a : ℝ) (e : (Fin d → Symbol L) → W) (w : W)
    (u : (Fin N → Symbol L) → Y) (X : Vec N) (v : R → Fin d → Fin N)
    (t : Y → R → W) (b : ∀ z j, t (u z) j = e (z ∘ v j)) :
    Realizes ((discrete ν a L X).recode u) (fun j y => t y j = w) v
      (fun j => shifted (wordCell a e w) (X ∘ v j)) ν := by
  have r (j : R) (x : Vec N) :
      t (u (code a L X x)) j = w ↔
      restrictLabels (v j) x ∈ shifted (wordCell a e w) (X ∘ v j) := by
    rw [b]
    change _ ↔ e (code a L 0 (X ∘ v j + restrictLabels (v j) x)) = w
    have h : code a L 0 (X ∘ v j + restrictLabels (v j) x) = code a L X x ∘ v j := by
      funext i
      simp [code,restrictLabels]
    rw [h]
  refine ⟨fun _ => shifted_meas (word_meas _ _ _) _,fun i => ?_,fun i j => ?_⟩
  · rw [discrete,Law.observed_probability]
    exact congrArg ν.real (Set.ext (r i))
  · rw [discrete,Law.observed_probability]
    exact congrArg ν.real (Set.ext (fun x => and_congr (r i x) (r j x)))

end Sampling
end GaussianWave

end

/-!
# Frequency convergence for spatial samples of a single labeled graph

Convergence of empirical bounded continuous tests of the unsmoothed
rows, and two-row covariance convergence, imply convergence for every
word. The tree noise is independent of the limiting signal.
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical
open Counting
namespace Sampling
open Quant
variable {W : Type} [Fintype W] {d : ℕ}
  {Ω R Y : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, Fintype (R n)] [∀ n, Fintype (Y n)]
  {N : ℕ → ℕ} {P : ∀ n, Law (Ω n)} (U : ∀ n, Law (R n))
  {μ γ : Measure (Vec d)} [IsProbabilityMeasure μ] [IsGaussian γ]
  {K : Cov d}
  (ν : ∀ n, Ω n → Measure (Vec (N n))) [∀ n i, IsGaussian (ν n i)]
  {M : ∀ n, Ω n → Cov (N n)}

theorem word_convergence {L : ℕ} (a : ℝ) (e : (Fin d → Symbol L) → W)
    (u : ∀ n, (Fin (N n) → Symbol L) → Y n)
    (X : ∀ n, Ω n → Vec (N n))
    (v : ∀ n, Ω n → R n → Fin d → Fin (N n))
    (t : ∀ n, Ω n → Y n → R n → W)
    (b : ∀ n i z j, t n i (u n z) j = e (z ∘ v n i j))
    (g : CenteredCov γ K) (p : K.PosDef) (ac : γ ≪ volume)
    (m : ∀ n i, CenteredCov (ν n i) (M n i))
    (pairs : InProb (fun n => (P n).joint (fun _ => (U n).two))
      (fun n z => twoCov (M n z.1) (v n z.1) z.2) (fromBlocks K 0 0 K))
    (signal : WeakRows P U (fun n i j => X n i ∘ v n i j) μ) :
    InProb (fun n => (P n).joint
      (fun i => (discrete (ν n i) a L (X n i)).recode (u n)))
      (fun n y w => (U n).mean (fun j => bit (t n y.1 y.2 j = w)))
      ((discrete (μ ∗ γ) a L 0).recode e).p := by
  apply InProb.of_finite
  intro w
  rw [word_mass]
  exact gaussian_samples U ν (fun n i j y => t n i y j = w) v
    (fun n i j => shifted (wordCell a e w) (X n i ∘ v n i j)) g p m
    (fun n i => realized_words a e w (u n) (X n i) (v n i) (t n i) (b n i))
    pairs (signal.event (word_meas a e w) ac)

end Sampling
end GaussianWave

end

/-!
# Off-diagonal entries of the tree functional calculus
-/

noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (l : ℝ) {η : ℝ} {x y u v : V}
open Polynomial

def entry (f : ℝ → ℝ) (x y : V) := (cfc f D.A (unitVector y)) x

theorem entry_bound (x y : V) {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g)
    {ε : ℝ} (u : 0 ≤ ε) (p : ∀ x ∈ D.interval, |f x - g x| ≤ ε) :
    ‖D.entry f x y - D.entry g x y‖ ≤ ε := by
  have w : ‖cfc f D.A - cfc g D.A‖ ≤ ε := by
    rw [← cfc_sub _ _ _ a.continuousOn b.continuousOn]
    exact norm_cfc_le u (fun x h => by rw [Real.norm_eq_abs]; exact p _ (D.contains h))
  let T := cfc f D.A - cfc g D.A
  change ‖(T (unitVector y)) x‖ ≤ ε
  apply (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ _).trans
  have r := T.le_opNorm (unitVector y)
  rw [unitVector,lp.norm_single (by norm_num),norm_one,mul_one] at r
  exact r.trans w

theorem entry_sum {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) (x y : V) :
    D.entry (fun z => f z + g z) x y = D.entry f x y + D.entry g x y := by
  unfold entry
  rw [cfc_add _ _ _ a.continuousOn b.continuousOn]
  rfl

theorem entry_mono (n : ℕ) (c : ℝ) (x y : V) :
    D.entry (fun z => c * z^n) x y = (c:ℂ) * D.powerEntry n x y := by
  unfold entry
  rw [cfc_const_mul _ _ _ (by fun_prop),cfc_pow_id D.A n (D.self_adjoint _)]
  rfl

theorem power_real (n : ℕ) (x y : V) : (D.powerEntry n x y).im = 0 := by
  induction n generalizing x with
  | zero => rw [D.power_zero]; split <;> simp
  | succ n ih => simp [D.power_step,Complex.im_sum,ih]

theorem poly_real (p : ℝ[X]) (x y : V) : (D.entry (fun t => p.eval t) x y).im = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp only [eval_add,D.entry_sum p.continuous q.continuous,Complex.add_im,a,b,add_zero]
  | monomial n c => simp [eval_monomial,D.entry_mono,D.power_real]

theorem entry_real {f : ℝ → ℝ} (h : Continuous f) (x y : V) :
    (D.entry f x y).im = 0 := by
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨q,b⟩ := exists_polynomial_near_of_continuousOn _ _ f
    (h.continuousOn (s := D.interval)) ε e
  have r := (Complex.abs_im_le_norm _).trans
    (D.entry_bound x y q.continuous h e.le fun z p => (b z p).le)
  simpa only [Complex.sub_im,D.poly_real,zero_sub,abs_neg,zero_add] using r

theorem window_full (a : 0 < η) (x y : V) :
    (D.entry (window l η) x y).re = D.noiseK l η x y := by
  have q : D.column univ (spectralPoint l η) y x =
      D.entry (disp l η) x y + ((η:ℂ)*Complex.I) * D.entry (rad l η) x y := by
    exact congrArg (fun T : Waves V →L[ℂ] Waves V => T (unitVector y) x)
      (D.resolvent_expansion l a)
  have r : window l η = fun x => η^2 * rad l η x := funext (fun _ => div_eq_mul_inv _ _)
  rw [noiseK,D.im_symm l a x y,imEntry,q,r]
  have s : D.entry (fun t => η^2 * rad l η t) x y = η^2 • D.entry (rad l η) x y := by
    unfold entry
    rw [cfc_const_mul _ _ _ (rad_cont l a).continuousOn]
    rfl
  rw [s,Complex.smul_re,smul_eq_mul,Complex.add_im,D.entry_real (disp_cont l a),
    Complex.mul_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

end GaussianWave.TypedTree

end

/-!
# Uniform bounds on the entries of the finite spectral calculus
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical

namespace Eigenbasis
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (h : M.IsHermitian)

theorem power (n : ℕ) : apply h (fun t => t^n) = M^n := by
  induction n with
  | zero => simpa only [pow_zero] using one h
  | succ n ih => simp_rw [pow_succ,← times,variable_eq,ih]

theorem row_squares (i : ι) :
    ∑ k, ((h.eigenvectorUnitary : Matrix ι ι ℝ) i k)^2 = 1 := by
  have e := congrArg (fun N : Matrix ι ι ℝ => N i i)
    (unitary.coe_mul_star_self h.eigenvectorUnitary)
  simpa only [mul_apply,star_eq_conjTranspose,conjTranspose_apply,star_trivial,
    one_apply_eq,sq] using e

theorem entry_eq (f : ℝ → ℝ) (i j : ι) :
    apply h f i j =
    ∑ k, (h.eigenvectorUnitary : Matrix ι ι ℝ) i k * f (h.eigenvalues k) *
      (h.eigenvectorUnitary : Matrix ι ι ℝ) j k := by
  rw [apply,mul_apply]
  simp only [mul_diagonal,star_eq_conjTranspose,conjTranspose_apply,star_trivial]

theorem entry_bound (f : ℝ → ℝ) {ε : ℝ} (u : 0 ≤ ε) (a : ∀ i, |f (h.eigenvalues i)| ≤ ε)
    (i j : ι) : |apply h f i j| ≤ ε := by
  have r (x y z : ℝ) (p : |z| ≤ ε) : |x*z*y| ≤ ε/2 * (x^2+y^2) := by
    rw [abs_mul,abs_mul,mul_right_comm]
    apply (mul_le_mul_of_nonneg_left p (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
    have b := sq_nonneg (|x|-|y|)
    rw [sub_sq,sq_abs,sq_abs] at b
    nlinarith [mul_le_mul_of_nonneg_right b u]
  rw [entry_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun k _ => r _ _ _ (a k))).trans ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,row_squares,row_squares]
  linarith

theorem entry_near (f g : ℝ → ℝ) {ε : ℝ} (u : 0 ≤ ε)
    (a : ∀ i, |f (h.eigenvalues i) - g (h.eigenvalues i)| ≤ ε) (i j : ι) :
    |apply h f i j - apply h g i j| ≤ ε := by
  rw [← sub_apply,minus]
  exact entry_bound h _ u a _ _

theorem sum_square (f : ℝ → ℝ) (a : ∀ i, |f (h.eigenvalues i)| ≤ 1) (i : ι) :
    (∑ j, (apply h f i j)^2) ≤ 1 := by
  have e : apply h f * apply h f = apply h (fun x => f x * f x) := times h _ _
  have b := entry_bound h (fun x => f x * f x) zero_le_one (fun k => by
    rw [abs_mul]; exact mul_le_one₀ (a k) (abs_nonneg _) (a k)) i i
  rw [← e,mul_apply] at b
  have v (j : ι) : apply h f j i = apply h f i j := by
    rw [entry_eq,entry_eq]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [v] at b
  simpa only [sq] using (le_abs_self _).trans b

end Eigenbasis
end GaussianWave

end

/-!
# Off-diagonal local comparison for the actual finite and infinite matrices
-/

noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology Real
open scoped Classical
open Config Polynomial
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

theorem TypedTree.depth_tri (D : TypedTree B V) (x y z : V) :
    D.depth x z ≤ D.depth x y + D.depth y z := by
  suffices h : ∀ n : ℕ, ∀ u : V, D.depth u y = n → D.depth u z ≤ n + D.depth y z from
    h _ x rfl
  intro n
  induction n with
  | zero =>
    intro u e
    rw [D.depth_zero.mp e,zero_add]
  | succ n ih =>
    intro u e
    obtain ⟨i,b⟩ := D.depth_first (x := u) (z := y) (by
      intro a
      rw [a,D.depth_self] at e
      omega)
    have q := ih (D.nbr u i) (by omega)
    have l := D.depth_move (D.nbr_adj u i) z
    omega

namespace Types.Parts
variable (D : TypedTree B V) (x y : V)

theorem local_power (n : ℕ) (P : B.Parts) (Q : Pairing P.Port) (L : P.Cover D Q)
    (u : ¬P.numbering.Bad Q (L.map y) (D.depth y x + n)) :
    ((P.matrix Q ^ n) (L.map x) (L.map y) : ℂ) = D.powerEntry n x y := by
  apply L.pull
  intro z p e
  exact L.no_return u ((D.depth_tri y x z).trans (Nat.add_le_add_left p _)) e

theorem bad_mono (P : B.Parts) (Q : Pairing P.Port) (v : P.Site) {m n : ℕ} (e : m ≤ n)
    (p : P.numbering.Bad Q v m) : P.numbering.Bad Q v n := by
  obtain ⟨⟨k,r⟩,b⟩ := p
  exact ⟨⟨⟨k,Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ e)⟩,r⟩,b⟩

theorem local_poly (p : ℝ[X]) :
    ∃ m : ℕ, ∀ (P : B.Parts) (Q : Pairing P.Port) (L : P.Cover D Q),
      ¬P.numbering.Bad Q (L.map y) m →
      Eigenbasis.apply (P.hermitian Q) (fun t => p.eval t) (L.map x) (L.map y) =
      (D.entry (fun t => p.eval t) x y).re := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    obtain ⟨i,r⟩ := a
    obtain ⟨j,s⟩ := b
    refine ⟨max i j,fun P Q L v => ?_⟩
    have u := r P Q L (fun e => v (P.bad_mono _ _ (le_max_left _ _) e))
    have w := s P Q L (fun e => v (P.bad_mono _ _ (le_max_right _ _) e))
    simp only [eval_add,← Eigenbasis.plus,Matrix.add_apply,u,w,
      D.entry_sum p.continuous q.continuous,Complex.add_re]
  | monomial n c =>
    refine ⟨D.depth y x + n,fun P Q L v => ?_⟩
    simp only [eval_monomial,← Eigenbasis.scale,Eigenbasis.power,Matrix.smul_apply,smul_eq_mul,
      D.entry_mono,← local_power D x y n P Q L v,← Complex.ofReal_mul,Complex.ofReal_re]

theorem local_continuous {f : ℝ → ℝ} (h : Continuous f) {ε : ℝ} (a : 0 < ε) :
    ∃ m : ℕ, ∀ (P : B.Parts) (Q : Pairing P.Port) (L : P.Cover D Q),
      ¬P.numbering.Bad Q (L.map y) m →
      |Eigenbasis.apply (P.hermitian Q) f (L.map x) (L.map y) - (D.entry f x y).re| < ε := by
  obtain ⟨p,u⟩ := exists_polynomial_near_of_continuousOn _ _ f
    (h.continuousOn (s := D.interval)) (ε/3) (by positivity)
  obtain ⟨m,e⟩ := local_poly D x y p
  refine ⟨m,fun P Q L v => ?_⟩
  have b := Eigenbasis.entry_near (P.hermitian Q) (fun t => p.eval t) f
    (by positivity : 0 ≤ ε/3) (fun i => (u _ (D.finite_contains P Q i)).le) (L.map x) (L.map y)
  rw [e P Q L v] at b
  have r := (Complex.abs_re_le_norm _).trans
    (D.entry_bound x y p.continuous h (show 0 ≤ ε/3 by positivity) (fun z h => (u z h).le))
  rw [Complex.sub_re] at r
  exact abs_lt.mpr (by constructor <;> linarith [(abs_le.mp b).1,(abs_le.mp b).2,
    (abs_le.mp r).1,(abs_le.mp r).2])

theorem local_noise (l : ℝ) {η : ℝ} (a : 0 < η) {ε : ℝ} (b : 0 < ε) :
    ∃ m : ℕ, ∀ (P : B.Parts) (g : Counting.Shuffle P.color) (L : P.Cover D (P.draw g)),
      ¬P.numbering.Bad (P.draw g) (L.map y) m →
      |P.noiseMatrix l η g (L.map x) (L.map y) - D.noiseK l η x y| < ε := by
  obtain ⟨m,r⟩ := local_continuous D x y (continuous_window l a) b
  refine ⟨m,fun P g L v => ?_⟩
  rw [noiseMatrix,finiteNoise_eq (P.hermitian _) l a,← D.window_full l a]
  exact r P _ L v

end Types.Parts
end GaussianWave

end

/-!
# Transporting a bound on the sampling probabilities of the root
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}

theorem avg_step (P : B.Parts) (Q : Pairing P.Port) (f : P.Site → ℝ) (h : ∀ i, 0 ≤ f i) :
    P.roots.mean ((P.matrix Q).mulVec f) ≤ B.maxDegree * P.roots.mean f := by
  rw [roots,Law.mean_uniform,Law.mean_uniform,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  have u (i : P.Site) : P.matrix Q i j = P.matrix Q j i := congrArg (fun M => M j i)
    (P.symmetric Q)
  have z : ∑ i, P.matrix Q j i = (B.deg j.1 : ℝ) := by
    have w := P.action Q (fun _ => 1) j
    simpa only [Matrix.mulVec,dotProduct,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      P.out_degree] using w
  simp_rw [u,← Finset.sum_mul,z]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree_le _)) (h _)

structure Rows (P : B.Parts) (D : TypedTree B V) (x : V) (C : ℝ) where
  R : Type
  [finite : Fintype R]
  law : Law R
  lift : ∀ g : Shuffle P.color, R → P.Cover D (P.draw g)
  root : ∀ g (f : P.Site → ℝ), (∀ j, 0 ≤ f j) →
    law.mean (fun j => f ((lift g j).map x)) ≤ C * P.roots.mean f

attribute [instance] Rows.finite

namespace Rows
variable (T : Rows P D x C)

def site (g : Shuffle P.color) (r : T.R) (y : V) := (T.lift g r).map y

theorem spread (h : 0 ≤ C) (g : Shuffle P.color) (y : V) (f : P.Site → ℝ)
    (a : ∀ i, 0 ≤ f i) :
    T.law.mean (fun j => f (T.site g j y)) ≤ (C * B.maxDegree ^ D.depth y x) * P.roots.mean f := by
  suffices q : ∀ k y, D.depth y x = k → ∀ f : P.Site → ℝ, (∀ i, 0 ≤ f i) →
      T.law.mean (fun j => f (T.site g j y)) ≤ (C * B.maxDegree ^ k) * P.roots.mean f from
    q _ y rfl f a
  intro k
  induction k with
  | zero =>
    intro y e f a
    rw [D.depth_zero.mp e,pow_zero,mul_one]
    exact T.root g f a
  | succ k ih =>
    intro y e f a
    obtain ⟨i,t⟩ := D.depth_first (x := y) (z := x) (by intro q; rw [q,D.depth_self] at e; omega)
    let u := D.nbr y i
    have b (v : P.Site) : 0 ≤ (P.matrix (P.draw g)).mulVec f v := by
      rw [P.action]
      exact Finset.sum_nonneg (fun _ _ => a _)
    have z := ih u (by unfold u; omega) _ b
    apply le_trans _ (z.trans (mul_le_mul_of_nonneg_left (P.avg_step _ f a)
      (by positivity)) |>.trans (le_of_eq (by rw [pow_succ]; ring)))
    apply T.law.mono
    intro j
    obtain ⟨m,em⟩ := D.nbr_onto (D.nbr_adj y i).symm
    let L := T.lift g j
    rw [P.action]
    apply le_trans _ (Finset.single_le_sum (f := fun a => f (P.peer (P.draw g) (T.site g j u) a))
      (fun _ _ => a _) (Finset.mem_univ (L.localSlots u m)))
    exact le_of_eq (congrArg f (by
      change L.map y = P.peer _ (L.map u) _
      rw [L.peer_at,em]))

end Rows
end Types.Parts
end GaussianWave

end

/-!
# Local covariance convergence for a randomly sampled cover
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}
namespace Rows

theorem bad_rate (T : Rows P D x C) (h : 0 ≤ C) (g : Shuffle P.color) (y : V) (m : ℕ) :
    T.law.prob (fun r => P.numbering.Bad (P.draw g) (T.site g r y) m) ≤
      (C * B.maxDegree ^ D.depth y x) * P.collisionRate m g := by
  let f (i : P.Site) := if P.numbering.Bad (P.draw g) i m then (1:ℝ) else 0
  have e : P.roots.mean f = P.collisionRate m g := by
    rw [roots,Law.mean_uniform]
    unfold f
    rw [Finset.sum_boole]
    rfl
  rw [← e]
  exact T.spread h g y f (fun _ => by unfold f; split <;> simp)

variable (P' : ℕ → B.Parts) (T : ∀ n, Rows (P' n) D x C)
    (grow : Tendsto (fun n => ((P' n).N : ℝ)) atTop atTop)
    (h : 0 ≤ C)

def singleDraw (n : ℕ) := (draws (P' n).color).joint (fun _ => (T n).law)
def pairDraw (n : ℕ) := (draws (P' n).color).joint (fun _ => (T n).law.two)

include grow h in
theorem local_entry (l : ℝ) {η : ℝ} (a : 0 < η) (y z : V) :
    InProb (singleDraw P' T) (fun n p =>
      (P' n).noiseMatrix l η p.1 ((T n).site p.1 p.2 y) ((T n).site p.1 p.2 z))
        (D.noiseK l η y z) := by
  intro W w
  obtain ⟨ε,b,u⟩ := Metric.mem_nhds_iff.mp w
  obtain ⟨m,e⟩ := local_noise D y z l a b
  have q := (mean_local P' grow m).const_mul (C * B.maxDegree ^ D.depth z x)
  rw [mul_zero] at q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q
  · exact fun n => Law.prob_nonneg _ _
  intro n
  dsimp only [singleDraw]
  rw [prob_joint,← Law.mean_const_mul]
  apply Law.mono
  intro g
  apply le_trans _ ((T n).bad_rate h g z m)
  apply Law.prob_mono
  intro r s
  by_contra p
  exact s (u (by
    rw [Metric.mem_ball,Real.dist_eq]
    exact e _ g ((T n).lift g r) p))

theorem avg_left {R : Type} [Fintype R] (U : Law R) (w : R → ℝ) :
    U.two.mean (fun z => w z.1) = U.mean w := by
  rw [Law.two_mean]
  exact congrArg U.mean (funext fun i => U.avg_const (w i))

theorem avg_right {R : Type} [Fintype R] (U : Law R) (w : R → ℝ) :
    U.two.mean (fun z => w z.2) = U.mean w := by
  rw [Law.two_mean]
  exact U.avg_const (U.mean w)

theorem left {E : Type} [TopologicalSpace E]
    {f : ∀ n, Shuffle (P' n).color × (T n).R → E} {e : E} (p : InProb (singleDraw P' T) f e) :
    InProb (pairDraw P' T) (fun n z => f n (z.1,z.2.1)) e := by
  intro A m
  have b := p A m
  simp only [pairDraw,singleDraw,Law.prob,Law.joint_mean] at b ⊢
  apply b.congr'
  filter_upwards with n
  exact congrArg (draws (P' n).color).mean (funext fun g =>
    (avg_left (T n).law (fun r => bit (f n (g,r) ∉ A))).symm)

theorem right {E : Type} [TopologicalSpace E]
    {f : ∀ n, Shuffle (P' n).color × (T n).R → E} {e : E} (p : InProb (singleDraw P' T) f e) :
    InProb (pairDraw P' T) (fun n z => f n (z.1,z.2.2)) e := by
  intro A m
  have b := p A m
  simp only [pairDraw,singleDraw,Law.prob,Law.joint_mean] at b ⊢
  apply b.congr'
  filter_upwards with n
  exact congrArg (draws (P' n).color).mean (funext fun g =>
    (avg_right (T n).law (fun r => bit (f n (g,r) ∉ A))).symm)

end Rows
end Types.Parts
end GaussianWave

end

/-!
# Vanishing covariance between two independently sampled rows

A row of the finite noise matrix has squared norm at most one.
Transport of the root probabilities makes this an O(1/N) bound
on the mean square between two independent samples.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}
namespace Rows

theorem cross_square (T : Rows P D x C) (h : 0 ≤ C)
    (l : ℝ) {η : ℝ} (a : 0 < η) (g : Shuffle P.color) (y z : V) :
    T.law.two.mean (fun w =>
      (P.noiseMatrix l η g (T.site g w.1 y) (T.site g w.2 z))^2) ≤
        (C * B.maxDegree ^ D.depth z x) / P.N := by
  rw [Law.two_mean]
  apply le_trans (T.law.mono ?_) (T.law.avg_const ((C * B.maxDegree ^ D.depth z x) / P.N)).le
  intro i
  let u := T.site g i y
  apply (T.spread h g z (fun q => (P.noiseMatrix l η g u q)^2) (fun _ => sq_nonneg _)).trans
  rw [roots,Law.mean_uniform,P.sites,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine mul_le_of_le_one_right (by positivity) ?_
  simp only [noiseMatrix,finiteNoise_eq (P.hermitian (P.draw g)) l a]
  apply Eigenbasis.sum_square
  intro j
  rw [abs_of_pos (window_pos l a _)]
  exact window_le l a _

variable (P' : ℕ → B.Parts) (T : ∀ n, Rows (P' n) D x C)
    (grow : Tendsto (fun n => ((P' n).N : ℝ)) atTop atTop)
    (h : 0 ≤ C)

include grow h in
theorem cross_entry (l : ℝ) {η : ℝ} (a : 0 < η) (y z : V) :
    InProb (pairDraw P' T) (fun n w =>
      (P' n).noiseMatrix l η w.1 ((T n).site w.1 w.2.1 y) ((T n).site w.1 w.2.2 z)) 0 := by
  have e := (tendsto_const_nhds (x := C * B.maxDegree ^ D.depth z x)).div_atTop grow
  apply inProb_of_sq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
  · exact fun _ => Law.mean_nonneg _ (fun _ => sq_nonneg _)
  intro n
  simp only [sub_zero,pairDraw,Law.joint_mean]
  exact (Law.mono _ (fun g => (T n).cross_square h l a g y z)).trans
    ((draws (P' n).color).avg_const _).le

include grow h in
theorem cross_reverse (l : ℝ) {η : ℝ} (a : 0 < η) (y z : V) :
    InProb (pairDraw P' T) (fun n w =>
      (P' n).noiseMatrix l η w.1 ((T n).site w.1 w.2.2 y) ((T n).site w.1 w.2.1 z)) 0 := by
  have r (n : ℕ) (g : Shuffle (P' n).color) (i j : (P' n).Site) :
      (P' n).noiseMatrix l η g i j = (P' n).noiseMatrix l η g j i := by
    have e := (finiteNoise_positive ((P' n).hermitian ((P' n).draw g)) l a).isHermitian.eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at e
    exact congrArg (fun A => A j i) e
  simp_rw [r _ _ ((T _).site _ _ y) ((T _).site _ _ z)]
  exact cross_entry P' T grow h l a z y

end Rows
end Types.Parts
end GaussianWave

end

/-!
# Covariance of two ordered samples of the finite noise
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling
def orderedK {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (s : ℝ) :=
  s • M.submatrix (equivFin ι).symm (equivFin ι).symm

namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}

namespace Rows
variable {d : ℕ}

def indices (T : Rows P D x C) (e : Fin d → V) (g : Shuffle P.color)
    (j : T.R) (k : Fin d) := equivFin P.Site (T.site g j (e k))

variable (P' : ℕ → B.Parts) (T : ∀ n, Rows (P' n) D x C)
    (grow : Tendsto (fun n => ((P' n).N : ℝ)) atTop atTop)
    (h : 0 ≤ C)

include grow h in
theorem pair_limit (l : ℝ) {η : ℝ} (a : 0 < η) (s : ℝ) (e : Fin d → V) :
    let K := s • Matrix.of fun i j => D.noiseK l η (e i) (e j)
    InProb (pairDraw P' T) (fun n w =>
      twoCov (orderedK ((P' n).noiseMatrix l η w.1) s) ((T n).indices e w.1) w.2)
      (Matrix.fromBlocks K 0 0 K) := by
  dsimp only
  apply InProb.matrix
  intro i j
  cases i <;> cases j <;> rename_i i j <;>
    simp only [twoCov,pick2,orderedK,indices,Matrix.smul_apply,Matrix.submatrix_apply,
      Sum.elim_inl,Sum.elim_inr, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply,Matrix.zero_apply,smul_eq_mul]
  · exact (left P' T (local_entry P' T grow h l a (e i) (e j))).comp
      (f := fun x : ℝ => s*x) (by fun_prop)
  · simpa only [mul_zero] using (cross_entry P' T grow h l a (e i) (e j)).comp
      (f := fun x : ℝ => s*x) (by fun_prop)
  · simpa only [mul_zero] using (cross_reverse P' T grow h l a (e i) (e j)).comp
      (f := fun x : ℝ => s*x) (by fun_prop)
  · exact (right P' T (local_entry P' T grow h l a (e i) (e j))).comp
      (f := fun x : ℝ => s*x) (by fun_prop)

end Rows
end Types.Parts
end GaussianWave

end
