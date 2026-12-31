import GaussianWave.HeatFlow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Branching-star geometry for Lemma 5.5

Write r_i for the component of b_i perpendicular to the root label a.
The boundary Green entries give a useful shortcut: every off-diagonal
inner product r_i · r_j is strictly negative. Three such vectors preclude
collinearity, and symmetry forces all their eigenvalues to coincide.
-/

noncomputable section
namespace GaussianWave
open Matrix

variable {d : ℕ}

def coeff (x y : Vec d) : ℝ := (x ⬝ᵥ y) / (x ⬝ᵥ x)
def perp (x y : Vec d) : Vec d := y - coeff x y • x

theorem self_pos {x : Vec d} (h : x ≠ 0) : 0 < x ⬝ᵥ x := by
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp h))

theorem orth_perp {x : Vec d} (hx : x ≠ 0) (y : Vec d) : x ⬝ᵥ perp x y = 0 := by
  rw [perp, coeff, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ (self_pos hx).ne', sub_self]

theorem perp_dot (x y z : Vec d) : perp x y ⬝ᵥ z = y ⬝ᵥ z - coeff x y * (x ⬝ᵥ z) := by
  rw [perp, sub_dotProduct, smul_dotProduct, smul_eq_mul]

theorem perp_dot_perp {x : Vec d} (hx : x ≠ 0) (y z : Vec d) :
    perp x y ⬝ᵥ perp x z = y ⬝ᵥ z - (x ⬝ᵥ y) * (x ⬝ᵥ z) / (x ⬝ᵥ x) := by
  rw [perp_dot, orth_perp hx, mul_zero, sub_zero, perp, dotProduct_sub, dotProduct_smul,
    dotProduct_comm y x, smul_eq_mul, coeff]
  ring

/-- Projection onto the intersection of two kernels tests membership in the
plane without choosing a basis of its orthogonal complement. -/
theorem in_plane {x y z : Vec d} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ⬝ᵥ y = 0)
    (h : ∀ v, x ⬝ᵥ v = 0 → y ⬝ᵥ v = 0 → z ⬝ᵥ v = 0) :
    perp x z = coeff y (perp x z) • y := by
  let v := perp y (perp x z)
  have hvx : x ⬝ᵥ v = 0 := by
    rw [show v = perp x z - coeff y (perp x z) • y from rfl, dotProduct_sub,
      dotProduct_smul, hxy, orth_perp hx, smul_zero, sub_zero]
  have hvy : y ⬝ᵥ v = 0 := orth_perp hy _
  have hz := h v hvx hvy
  have hvv : v ⬝ᵥ v = 0 := calc
    _ = perp x z ⬝ᵥ v - coeff y (perp x z) * (y ⬝ᵥ v) := perp_dot _ _ _
    _ = 0 := by rw [perp_dot, hz, hvx, hvy]; ring
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hvv)

namespace Star

variable (S : Star d)

def r (i : Fin d) := perp S.a (S.b i)

theorem root_ne (i : Fin d) : S.a ≠ 0 := by
  intro h
  have hh := (S.edge i).independent (p := 1) (q := 0) (by intro j; simp [h])
  exact one_ne_zero hh.1

theorem r_ne (i : Fin d) : S.r i ≠ 0 := by
  intro h
  have hh := (S.edge i).independent (p := -coeff S.a (S.b i)) (q := 1) (by
    intro j
    have h' := congrFun h j
    simp only [r, perp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h'
    linarith)
  exact one_ne_zero hh.2

theorem r_orth (i : Fin d) : S.a ⬝ᵥ S.r i = 0 := orth_perp (S.root_ne i) _

theorem r_inner {i j : Fin d} (hij : i ≠ j) :
    S.r i ⬝ᵥ S.r j =
      -((S.h i).im * (S.h j).im * (S.g.re ^ 2 + S.g.im ^ 2) / S.g.im) := by
  have hp : 0 < S.g.im := S.green.root ▸ self_pos (S.root_ne i)
  rw [r, r, perp_dot_perp (S.root_ne i), S.green.leaves, S.green.edge, S.green.edge,
    S.green.root, if_neg hij]
  simp only [zero_add, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im]
  field_simp
  ring

theorem r_inner_neg {i j : Fin d} (hij : i ≠ j) : S.r i ⬝ᵥ S.r j < 0 := by
  have hp : 0 < S.g.im := S.green.root ▸ self_pos (S.root_ne i)
  rw [S.r_inner hij]
  exact neg_neg_of_pos (div_pos (mul_pos (mul_pos (S.green.pos i) (S.green.pos j))
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hp))) hp)

theorem nonparallel (hd : 3 ≤ d) {i j : Fin d} (hij : i ≠ j) (c : ℝ) :
    S.r j ≠ c • S.r i := by
  have hk : ∃ k : Fin d, k ≠ i ∧ k ≠ j := by
    have hcard : ({i,j} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
      rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k, _, h⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨k, by simpa using h⟩
  obtain ⟨k, hki, hkj⟩ := hk
  intro he
  have hij' := S.r_inner_neg hij
  have hkj' := S.r_inner_neg hkj
  rw [he, dotProduct_smul, smul_eq_mul] at hij' hkj'
  have hc : c < 0 := neg_of_mul_neg_left hij' (self_pos (S.r_ne i)).le
  exact hkj'.not_ge (mul_nonneg_of_nonpos_of_nonpos hc.le (S.r_inner_neg hki).le)

/-- Completeness of the root and its transverse label vectors. -/
theorem separating {v : Vec d} (ha : S.a ⬝ᵥ v = 0) (hr : ∀ i, S.r i ⬝ᵥ v = 0) : v = 0 := by
  have hb (i : Fin d) : S.b i ⬝ᵥ v = 0 := by
    simpa only [r, perp_dot, ha, mul_zero, sub_zero] using hr i
  apply dotProduct_self_eq_zero.mp
  rw [← S.sum_energy]
  exact Finset.sum_eq_zero fun i _ =>
    (energy_weight_eq_zero_iff _ _ _ (S.green.pos i)).mpr ⟨ha, hb i⟩

theorem ker_of_orth (i : Fin d) {v : Vec d} (ha : S.a ⬝ᵥ v = 0) (hr : S.r i ⬝ᵥ v = 0) :
    S.J i *ᵥ v = 0 := by
  have hb : S.b i ⬝ᵥ v = 0 := by
    simpa only [r, perp_dot, ha, mul_zero, sub_zero] using hr
  have he : edgeL S.a (S.b i) *ᵥ v = 0 := by
    funext k
    fin_cases k
    · exact ha
    · exact hb
  rw [J, edgeJ, ← mulVec_mulVec, he, mulVec_zero]

theorem fixes_r (i : Fin d) : (S.J i)ᵀ *ᵥ (S.J i *ᵥ S.r i) = S.r i := by
  have ha : (S.J i)ᵀ *ᵥ (S.J i *ᵥ S.a) = S.a := (S.edge i).fixes_root
  have hb : (S.J i)ᵀ *ᵥ (S.J i *ᵥ S.b i) = S.b i := (S.edge i).fixes_leaf
  rw [r, perp, mulVec_sub, mulVec_smul, mulVec_sub, mulVec_smul, ha, hb]

end Star
end GaussianWave

end

noncomputable section
open Matrix MeasureTheory

/-!
# A transverse scalar Hessian from the plane factors

We use the actual second Fréchet derivative of the log density and
Schwarz symmetry. The projected-score hypothesis below is also deduced
directly from pointwise factorization.
-/

namespace GaussianWave

variable {d : ℕ}

theorem affine_line (x v : Vec d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v t := by
  simpa using (((hasDerivAt_id' t).smul_const v).const_add x)

def logHess (f : Vec d → ℝ) (z u : Vec d) : Vec d :=
  fun i => fderiv ℝ (fderiv ℝ (fun x => Real.log (f x))) z u (Pi.single i 1)

theorem logHess_apply (f : Vec d → ℝ) (z u v : Vec d) :
    logHess f z u ⬝ᵥ v = fderiv ℝ (fderiv ℝ (fun x => Real.log (f x))) z u v := by
  let D := fderiv ℝ (fderiv ℝ (fun x => Real.log (f x))) z u
  have he : ∑ i, v i • (Pi.single i (1:ℝ) : Vec d) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = ∑ i, D (v i • (Pi.single i (1:ℝ) : Vec d)) := by
      simp only [dotProduct, logHess, map_smul, smul_eq_mul, D, mul_comm]
    _ = D v := by rw [← map_sum, he]

def SmoothLog (f : Vec d → ℝ) := ContDiff ℝ 2 (fun x => Real.log (f x))

theorem SmoothLog.symm {f : Vec d → ℝ} (h : SmoothLog f) (z u v : Vec d) :
    logHess f z u ⬝ᵥ v = logHess f z v ⬝ᵥ u := by
  rw [logHess_apply, logHess_apply]
  exact h.contDiffAt.isSymmSndFDerivAt (by simp) u v

namespace PositiveDensity
variable {μ : Measure (Vec d)} {f : Vec d → ℝ} {s : Vec d → Vec d}
    (D : PositiveDensity μ f s)
include D

theorem first (h : SmoothLog f) (x v : Vec d) :
    fderiv ℝ (fun z => Real.log (f z)) x v = s x ⬝ᵥ v := by
  have hh := ((h.differentiable (by norm_num)) (x + (0:ℝ) • v)).hasFDerivAt
  have q := HasFDerivAt.comp_hasDerivAt (l := fun y => Real.log (f y))
    (f := fun r : ℝ => x + r • v) 0 hh (affine_line x v 0)
  simp only [Function.comp_def, zero_smul, add_zero] at q
  have r := D.line x v 0
  simp only [zero_smul, add_zero] at r
  exact q.unique r

theorem second (h : SmoothLog f) (x u v : Vec d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => s (x + r • v) ⬝ᵥ u) (logHess f (x + t • v) u ⬝ᵥ v) t := by
  have hh := ((h.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
    (x + t • v)).hasFDerivAt
  have q := HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ (fun z => Real.log (f z)))
    (f := fun r : ℝ => x + r • v) t hh (affine_line x v t)
  have he := q.clm_apply (hasDerivAt_const t u)
  rw [h.symm, logHess_apply]
  simp only [Function.comp_apply, dotProduct_zero, add_zero, D.first h] at he
  exact he

end PositiveDensity

/-- Components in an edge plane are unchanged by a displacement in its
orthogonal complement. -/
def PreservesPlanes (S : Star d) (s : Vec d → Vec d) : Prop :=
  ∀ i z v w, (S.J i)ᵀ *ᵥ (S.J i *ᵥ v) = v → S.J i *ᵥ w = 0 →
    s (z + w) ⬝ᵥ v = s z ⬝ᵥ v

theorem preserves_of_scores {S : Star d} {s : Vec d → Vec d}
    {e : Fin d → EdgeVec → EdgeVec} (h : ∀ i z, S.J i *ᵥ s z = e i (S.J i *ᵥ z)) :
    PreservesPlanes S s := by
  intro i z v w hv hw
  have ht (x : Vec d) : s x ⬝ᵥ v = e i (S.J i *ᵥ x) ⬝ᵥ (S.J i *ᵥ v) := by
    rw [← h, ← vecMul_transpose, ← dotProduct_mulVec, hv]
  rw [ht, ht, mulVec_add, hw, add_zero]

theorem preserves_of_factors {S : Star d} {μ : Measure (Vec d)} {f : Vec d → ℝ}
    {s : Vec d → Vec d} (D : PositiveDensity μ f s)
    (fac : ∀ i, ∃ g, Factors (S.J i) f g) : PreservesPlanes S s := by
  intro i z v w hv hw
  obtain ⟨g, p, hp⟩ := fac i
  let z₀ := z - (S.J i)ᵀ *ᵥ (S.J i *ᵥ z)
  have hz₀ : S.J i *ᵥ z₀ = 0 := by
    simp only [z₀, mulVec_sub, mulVec_mulVec (S.J i *ᵥ z), S.coisometry, one_mulVec, sub_self]
  have hw' : S.J i *ᵥ (z₀ + w) = 0 := by rw [mulVec_add, hz₀, hw, zero_add]
  have he (v' : Vec d) (hv' : S.J i *ᵥ v' = 0) (t : ℝ) :
      f (z + v' + t • v) = g (S.J i *ᵥ z + t • (S.J i *ᵥ v)) * p (z₀ + v') := by
    rw [← hp _ (by rw [mulVec_add, hz₀, hv', zero_add]), mulVec_add, mulVec_smul, hv]
    dsimp only [z₀]
    congr 1
    abel
  have eq (t : ℝ) : f (z + w + t • v) * f z = f (z + t • v) * f (z+w) := by
    have h1 := he w hw t
    have h2 := he 0 (mulVec_zero _) 0
    have h3 := he 0 (mulVec_zero _) t
    have h4 := he w hw 0
    simp only [zero_smul, add_zero] at h2 h3 h4
    rw [h1, h2, h3, h4]
    ring
  have clog : (fun t : ℝ => Real.log (f (z + w + t • v)) + Real.log (f z)) =
      (fun t : ℝ => Real.log (f (z + t • v)) + Real.log (f (z+w))) := by
    funext t
    rw [← Real.log_mul (D.positive _).ne' (D.positive _).ne',
      ← Real.log_mul (D.positive _).ne' (D.positive _).ne', eq]
  have hd := (D.line (z+w) v 0).add_const (Real.log (f z))
  rw [clog] at hd
  simpa using hd.unique ((D.line z v 0).add_const (Real.log (f (z+w))))

namespace PreservesPlanes

variable {S : Star d} {μ : Measure (Vec d)} {f : Vec d → ℝ} {s : Vec d → Vec d}
    (P : PreservesPlanes S s) (D : PositiveDensity μ f s) (h : SmoothLog f)

include P D h

theorem hess_block (z : Vec d) (i : Fin d) (u : Vec d)
    (hu : (S.J i)ᵀ *ᵥ (S.J i *ᵥ u) = u) :
    perp S.a (logHess f z u) = coeff (S.r i) (perp S.a (logHess f z u)) • S.r i := by
  apply in_plane (S.root_ne i) (S.r_ne i) (S.r_orth i)
  intro w ha hr
  have hc : (fun t : ℝ => s (z + t • w) ⬝ᵥ u) = (fun _ => s z ⬝ᵥ u) := by
    funext t
    apply P i z u _ hu
    rw [mulVec_smul, S.ker_of_orth i ha hr, smul_zero]
  have hd := D.second h z u w 0
  rw [hc] at hd
  simpa using hd.unique (hasDerivAt_const 0 _)

/-- The common intersection forces preservation of the root line. -/
theorem hess_root (hd : 3 ≤ d) (z : Vec d) :
    logHess f z S.a = coeff S.a (logHess f z S.a) • S.a := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let w := perp S.a (logHess f z S.a)
  have hw (k : Fin d) : w = coeff (S.r k) w • S.r k :=
    P.hess_block D h z k S.a (S.edge k).fixes_root
  apply sub_eq_zero.mp
  change w = 0
  by_cases hj : coeff (S.r j) w = 0
  · simpa only [hj, zero_smul] using hw j
  · exfalso
    apply S.nonparallel hd hij ((coeff (S.r j) w)⁻¹ * coeff (S.r i) w)
    rw [← smul_smul, ← hw i]
    exact (inv_smul_smul₀ hj (S.r j)).symm.trans
      (congrArg (fun v : Vec d => (coeff (S.r j) w)⁻¹ • v) (hw j).symm)

theorem hess_ray (hd : 3 ≤ d) (z : Vec d) (i : Fin d) :
    logHess f z (S.r i) = coeff (S.r i) (logHess f z (S.r i)) • S.r i := by
  have hu : S.a ⬝ᵥ logHess f z (S.r i) = 0 := by
    rw [dotProduct_comm, h.symm, P.hess_root D h hd, smul_dotProduct, S.r_orth, smul_zero]
  have hp : perp S.a (logHess f z (S.r i)) = logHess f z (S.r i) := by
    rw [perp, coeff, hu, zero_div, zero_smul, sub_zero]
  simpa only [hp] using P.hess_block D h z i _ (S.fixes_r i)

/-- Each transverse label line is an eigenline with the same eigenvalue
at a given point. -/
theorem hess_common (hd : 3 ≤ d) (z : Vec d) (i j : Fin d) :
    logHess f z (S.r j) = coeff (S.r i) (logHess f z (S.r i)) • S.r j := by
  by_cases heq : i = j
  · subst j
    exact P.hess_ray D h hd z i
  have he := h.symm z (S.r i) (S.r j)
  rw [P.hess_ray D h hd z i, P.hess_ray D h hd z j, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm (S.r j)] at he
  have hc := mul_right_cancel₀ (S.r_inner_neg heq).ne he
  rw [hc]
  exact P.hess_ray D h hd z j

end PreservesPlanes

end GaussianWave

end

/-!
# Constant transverse Hessian and the exact log-density formula

Two independent label directions suffice to prove constancy. This argument
uses second derivatives only: the directional score and hence its derivative
are constant along level hyperplanes of each transverse linear functional.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory

variable {d : ℕ}

theorem line_constant {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0

theorem same_level {g c : Vec d → ℝ} {u : Vec d}
    (h : ∀ x v : Vec d, ∀ t : ℝ, HasDerivAt (fun r : ℝ => g (x + r • v))
      (c (x + t • v) * (u ⬝ᵥ v)) t)
    {x y : Vec d} (he : u ⬝ᵥ x = u ⬝ᵥ y) : g x = g y := by
  have hh := h y (x-y)
  simp only [dotProduct_sub, he, sub_self, mul_zero] at hh
  simpa using line_constant hh 1

theorem same_slope {g c : Vec d → ℝ} {u : Vec d} (hu : u ≠ 0)
    (h : ∀ x v : Vec d, ∀ t : ℝ, HasDerivAt (fun r : ℝ => g (x + r • v))
      (c (x + t • v) * (u ⬝ᵥ v)) t)
    {x y : Vec d} (he : u ⬝ᵥ x = u ⬝ᵥ y) : c x = c y := by
  have e : (fun t : ℝ => g (x + t • u)) = fun t : ℝ => g (y + t • u) := by
    funext t
    apply same_level h
    rw [dotProduct_add, dotProduct_add, he]
  have hd := h x u 0
  rw [e] at hd
  apply mul_right_cancel₀ (self_pos hu).ne'
  simpa using hd.unique (h y u 0)

/-- The level hyperplanes of two nonparallel vectors intersect. -/
theorem across_levels {u v : Vec d} (hv : v ≠ 0) (hne : ∀ t : ℝ, u ≠ t • v)
    (x : Vec d) : ∃ y, u ⬝ᵥ x = u ⬝ᵥ y ∧ v ⬝ᵥ y = v ⬝ᵥ 0 := by
  let w := perp v u
  have hw : w ≠ 0 := fun h => hne _ (sub_eq_zero.mp h)
  have hvw : v ⬝ᵥ w = 0 := orth_perp hv _
  have hpos := self_pos hw
  have hu : u ⬝ᵥ w ≠ 0 := by
    have e : w ⬝ᵥ w = u ⬝ᵥ w := by
      calc
        _ = u ⬝ᵥ w - coeff v u * (v ⬝ᵥ w) := perp_dot _ _ _
        _ = _ := by rw [hvw, mul_zero, sub_zero]
    exact e ▸ hpos.ne'
  refine ⟨((u ⬝ᵥ x) / (u ⬝ᵥ w)) • w, ?_, ?_⟩
  · rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hu]
  · rw [dotProduct_smul, hvw, smul_zero, dotProduct_zero]

namespace PreservesPlanes

variable {S : Star d} {μ : Measure (Vec d)} {f : Vec d → ℝ} {s : Vec d → Vec d}
    (P : PreservesPlanes S s) (D : PositiveDensity μ f s) (h : SmoothLog f)
    (hd : 3 ≤ d)
include P D h hd

theorem constant_eigenvalue :
    ∃ c : ℝ, ∀ x i, logHess f x (S.r i) = c • S.r i := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  let C := fun x => coeff (S.r i) (logHess f x (S.r i))
  have hder (k : Fin d) (x v : Vec d) (t : ℝ) :
      HasDerivAt (fun r : ℝ => s (x + r • v) ⬝ᵥ S.r k)
        (C (x+t • v) * (S.r k ⬝ᵥ v)) t := by
    have ht := D.second h x (S.r k) v t
    rw [P.hess_common D h hd _ i k, smul_dotProduct, smul_eq_mul] at ht
    exact ht
  have hlevel (k : Fin d) (x y : Vec d) (he : S.r k ⬝ᵥ x = S.r k ⬝ᵥ y) : C x = C y :=
    same_slope (g := fun z => s z ⬝ᵥ S.r k) (S.r_ne k) (hder k) he
  refine ⟨C 0, fun x k => ?_⟩
  obtain ⟨y, hy, hy'⟩ := across_levels (S.r_ne j)
    (S.nonparallel hd (show j ≠ i by simp [i, j])) x
  rw [← hlevel j y 0 hy', ← hlevel i x y hy]
  exact P.hess_common D h hd x i k

theorem transverse_hessian :
    ∃ c : ℝ, ∀ x v, S.a ⬝ᵥ v = 0 → logHess f x v = c • v := by
  obtain ⟨c, hc⟩ := P.constant_eigenvalue D h hd
  refine ⟨c, fun x v hv => sub_eq_zero.mp (S.separating ?_ ?_)⟩
  · rw [dotProduct_sub, dotProduct_smul, hv, smul_zero, sub_zero, dotProduct_comm,
      h.symm, P.hess_root D h hd, smul_dotProduct, hv, smul_zero]
  · intro i
    rw [dotProduct_sub, dotProduct_smul, dotProduct_comm (S.r i) (logHess _ _ _),
      h.symm, hc, smul_dotProduct, sub_self]

theorem transverse_score :
    ∃ c : ℝ, ∀ z v, S.a ⬝ᵥ v = 0 →
      s z ⬝ᵥ v = s 0 ⬝ᵥ v + c * (v ⬝ᵥ z) := by
  obtain ⟨c, hc⟩ := P.transverse_hessian D h hd
  refine ⟨c, fun z v hv => ?_⟩
  have hd' (t : ℝ) : HasDerivAt (fun r : ℝ =>
      s (0 + r • z) ⬝ᵥ v - r * (c * (v ⬝ᵥ z))) 0 t := by
    have hh := (D.second h 0 v z t).sub ((hasDerivAt_id' t).mul_const (c * (v ⬝ᵥ z)))
    rw [hc _ v hv, smul_dotProduct, smul_eq_mul, one_mul, sub_self] at hh
    exact hh
  have he := line_constant hd' 1
  simp only [one_smul, zero_smul, zero_add, one_mul, zero_mul, sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he)

end PreservesPlanes

/-- Translation along the full transverse subspace. At x on the root line
the term proportional to v · x vanishes. -/
def TransverseQuadratic (a : Vec d) (f : Vec d → ℝ) (b : Vec d) (c : ℝ) : Prop :=
  ∀ x v : Vec d, a ⬝ᵥ v = 0 → ∀ t : ℝ,
    Real.log (f (x + t • v)) = Real.log (f x) + t * (b ⬝ᵥ v) +
      c * (t * (v ⬝ᵥ x) + t^2 * (v ⬝ᵥ v) / 2)

theorem PreservesPlanes.quadratic {S : Star d} {μ : Measure (Vec d)} {f : Vec d → ℝ}
    {s : Vec d → Vec d} (P : PreservesPlanes S s) (D : PositiveDensity μ f s)
    (h : SmoothLog f) (hd : 3 ≤ d) : ∃ c : ℝ, TransverseQuadratic S.a f (s 0) c := by
  obtain ⟨c, hc⟩ := P.transverse_score D h hd
  refine ⟨c, ?_⟩
  intro x v hv t
  let g := fun r : ℝ => r * (s 0 ⬝ᵥ v) + c * (r * (v ⬝ᵥ x) + r^2 * (v ⬝ᵥ v) / 2)
  have hg (r : ℝ) : HasDerivAt g (s (x + r • v) ⬝ᵥ v) r := by
    rw [hc _ v hv, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hr := hasDerivAt_id' r
    have hh := (hr.mul_const (s 0 ⬝ᵥ v)).add
      (((hr.mul_const (v ⬝ᵥ x)).add (((hr.pow 2).mul_const (v ⬝ᵥ v)).div_const 2)).const_mul c)
    apply hh.congr_deriv
    ring
  have hh (r : ℝ) : HasDerivAt (fun z : ℝ => Real.log (f (x + z • v)) - g z) 0 r := by
    simpa only [sub_self] using (D.line x v r).sub (hg r)
  have he := line_constant hh t
  simp only [g, zero_smul, add_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    zero_div, mul_zero, sub_zero] at he
  linarith

end GaussianWave

end
