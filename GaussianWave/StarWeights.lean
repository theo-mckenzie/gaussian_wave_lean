import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real cavity weights, Section 5

All label vectors are real. A square family has one coordinate per incident
edge. The only complex objects in the argument are the cavity data and a
temporary change of basis. We prove the Gram identities by expanding the
cut-vertex Green entries, without taking a resolution of the identity as input.
-/

noncomputable section

namespace GaussianWave

open Matrix
open scoped BigOperators ComplexConjugate

variable {n : Type*}

/-- Unnormalised complex column, with root vector `a` and neighbour vector `b`. -/
def raw (a b : n → ℝ) (h : ℂ) : n → ℂ :=
  fun r => ↑(b r) + h * ↑(a r)

/-- The normalized column of Lemma 5.1. -/
def cavityU (a b : n → ℝ) (h : ℂ) : n → ℂ :=
  fun r => raw a b h r / ↑(Real.sqrt h.im)

/-- The real weight in the lemma. The denominator is the imaginary part of h. -/
def weight (a b : n → ℝ) (h : ℂ) : Matrix n n ℝ :=
  h.im⁻¹ • vecMulVec (b + h.re • a) (b + h.re • a) +
  h.im • vecMulVec a a

theorem weight_apply (a b : n → ℝ) (h : ℂ) (r s : n) :
    weight a b h r s =
      h.im⁻¹ * ((b r + h.re * a r) * (b s + h.re * a s)) +
      h.im * (a r * a s) := by
  simp [weight, vecMulVec_apply]

theorem weight_transpose (a b : n → ℝ) (h : ℂ) :
    (weight a b h)ᵀ = weight a b h := by
  ext r s
  rw [transpose_apply, weight_apply, weight_apply]
  ring

theorem weight_eq_re (a b : n → ℝ) {h : ℂ} (hp : 0 < h.im) (r s : n) :
    weight a b h r s = (cavityU a b h r * conj (cavityU a b h s)).re := by
  have hs : (Real.sqrt h.im : ℂ) * ↑(Real.sqrt h.im) = ↑h.im := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp.le]
  rw [weight_apply, cavityU, cavityU, map_div₀, Complex.conj_ofReal, div_mul_div_comm, hs]
  simp [raw, div_eq_mul_inv]
  field_simp

variable [Fintype n]

/-- Hermitian scalar product, conjugate linear in the first argument. -/
def herm (u v : n → ℂ) : ℂ := ∑ r, conj (u r) * v r

theorem herm_swap (u v : n → ℂ) : herm v u = conj (herm u v) := by
  simp [herm, mul_comm]

theorem herm_raw (a b c d : n → ℝ) (h k : ℂ) :
    herm (raw a b h) (raw c d k) =
      ↑(b ⬝ᵥ d) + k * ↑(b ⬝ᵥ c) +
      conj h * (↑(a ⬝ᵥ d) + k * ↑(a ⬝ᵥ c)) := by
  simp only [herm, raw, map_add, map_mul, Complex.conj_ofReal, dotProduct,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem herm_normalize (a b c d : n → ℝ) (h k : ℂ) :
    herm (cavityU a b h) (cavityU c d k) =
      herm (raw a b h) (raw c d k) /
        (↑(Real.sqrt h.im) * ↑(Real.sqrt k.im)) := by
  simp only [herm, cavityU, map_div₀, Complex.conj_ofReal, div_mul_div_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem herm_self_normalize (a b : n → ℝ) {h : ℂ} (hp : 0 < h.im)
    (hn : herm (raw a b h) (raw a b h) = ↑h.im) :
    herm (cavityU a b h) (cavityU a b h) = 1 := by
  rw [herm_normalize, hn, ← Complex.ofReal_mul, Real.mul_self_sqrt hp.le,
    div_self (Complex.ofReal_ne_zero.mpr hp.ne')]

theorem trace_weight (a b : n → ℝ) {h : ℂ} (hp : 0 < h.im)
    (hn : herm (cavityU a b h) (cavityU a b h) = 1) :
    (weight a b h).trace = 1 := by
  have e := congrArg Complex.re hn
  simpa only [Matrix.trace, diag_apply, herm, Complex.re_sum, Complex.one_re,
    weight_eq_re a b hp, mul_comm] using e

/-- Taking real parts *after* the complex square-matrix inverse argument. -/
theorem real_resolution [DecidableEq n] (u : n → n → ℂ) (Q : n → Matrix n n ℝ)
    (orth : ∀ i j, herm (u i) (u j) = if i = j then 1 else 0)
    (repr : ∀ i r s, Q i r s = (u i r * conj (u i s)).re) :
    ∑ i, Q i = 1 := by
  let U : Matrix n n ℂ := Matrix.of (fun r i => u i r)
  have h : Uᴴ * U = 1 := by
    ext i j : 1
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact orth i j
  have hr : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp h
  ext r s
  have e := congrArg Complex.re (congrArg (fun M : Matrix n n ℂ => M r s) hr)
  simp only [Matrix.mul_apply, Complex.re_sum, conjTranspose_apply, U, Matrix.of_apply,
    Complex.star_def, Matrix.one_apply] at e
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp_rw [repr]
  simpa [apply_ite Complex.re] using e

/-- Green entries at an outgoing star. The diagonal term in `leaves` is
the deleted-root diagonal, and the off-diagonal deleted-root entries vanish.
These follow from cut-vertex decomposition, the edge ratio, disjoint cones
and K = Im G, evaluated at the regular boundary value. -/
structure StarGreen [DecidableEq n] (a : n → ℝ) (b : n → n → ℝ)
    (h : n → ℂ) (g : ℂ) : Prop where
  pos : ∀ i, 0 < (h i).im
  root : a ⬝ᵥ a = g.im
  edge : ∀ i, a ⬝ᵥ b i = (-g * h i).im
  leaves : ∀ i j, b i ⬝ᵥ b j =
    ((if i = j then h i else 0) + g * h i * h j).im

namespace StarGreen

variable [DecidableEq n] {a : n → ℝ} {b : n → n → ℝ} {h : n → ℂ} {g : ℂ}
    (S : StarGreen a b h g)

include S

theorem gram_raw (i j : n) :
    herm (raw a (b i) (h i)) (raw a (b j) (h j)) =
      if i = j then ↑(h i).im else 0 := by
  rw [herm_raw, S.leaves, dotProduct_comm (b i) a, S.edge, S.edge, S.root]
  by_cases e : i = j
  · subst j
    apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp [e] <;> ring

theorem gram (i j : n) :
    herm (cavityU a (b i) (h i)) (cavityU a (b j) (h j)) =
      if i = j then 1 else 0 := by
  by_cases e : i = j
  · subst j
    rw [if_pos rfl]
    exact herm_self_normalize _ _ (S.pos i) (by simpa only [if_pos rfl] using S.gram_raw i i)
  · rw [herm_normalize, S.gram_raw, if_neg e, if_neg e, zero_div]

/-- First identity of (5.1). -/
theorem sum_weights : ∑ i, weight a (b i) (h i) = 1 :=
  real_resolution (fun i => cavityU a (b i) (h i)) _ S.gram
    (fun i => weight_eq_re _ _ (S.pos i))

theorem trace_one (i : n) : (weight a (b i) (h i)).trace = 1 :=
  trace_weight _ _ (S.pos i) (by simpa using S.gram i i)

end StarGreen

end GaussianWave

end

/-!
# The two orientations and the real edge plane
`EdgeGreen` records only the two-by-two boundary Green entries and
their cut-vertex identities. Projection and strict positivity are conclusions.
-/

noncomputable section
namespace GaussianWave

open Matrix
open scoped BigOperators ComplexConjugate

abbrev EdgeVec := Fin 2 → ℝ

variable {n m : Type*} [Fintype n] [Fintype m]

/-- At endpoints o and i, x = G_oo, y = G_ii, t = G_oi, h = h_{i|o},
k = h_{o|i}. The two diagonal deletion formulas are written without division. -/
structure EdgeGreen (a b : n → ℝ) (h k x y t : ℂ) : Prop where
  pos : 0 < h.im
  rev_pos : 0 < k.im
  root : a ⬝ᵥ a = x.im
  leaf : b ⬝ᵥ b = y.im
  cross : a ⬝ᵥ b = t.im
  ratio : t + h * x = 0
  rev_ratio : t + k * y = 0
  delete : y + h * t = h
  rev_delete : x + k * t = k

namespace EdgeGreen
variable {a b : n → ℝ} {h k x y t : ℂ} (E : EdgeGreen a b h k x y t)

include E

theorem reverse : EdgeGreen b a k h y x t :=
  ⟨E.rev_pos, E.pos, E.leaf, E.root, (dotProduct_comm b a).trans E.cross,
    E.rev_ratio, E.ratio, E.rev_delete, E.delete⟩

theorem norm_raw : herm (raw a b h) (raw a b h) = ↑h.im := by
  have ht : t = -(h * x) := eq_neg_of_add_eq_zero_left E.ratio
  have hy : y = h - h * t := eq_sub_of_add_eq E.delete
  rw [herm_raw, dotProduct_comm b a, E.root, E.leaf, E.cross, hy, ht]
  apply Complex.ext <;> simp <;> ring

theorem norm_one : herm (cavityU a b h) (cavityU a b h) = 1 :=
  herm_self_normalize _ _ E.pos E.norm_raw

theorem orthogonal_raw : herm (raw a b h) (raw b a k) = 0 := by
  rw [herm_raw, dotProduct_comm b a, E.root, E.leaf, E.cross]
  have e : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  simp only [Complex.im_eq_sub_conj]
  field_simp
  rw [mul_zero]
  calc
    _ = ((t + k * y) + conj h * (x + k * t)) -
        (conj (t + h * x) + k * conj (y + h * t)) := by
          simp only [map_add, map_mul]
          ring
    _ = 0 := by rw [E.rev_ratio, E.rev_delete, E.ratio, E.delete, map_zero]; ring

theorem orthogonal : herm (cavityU a b h) (cavityU b a k) = 0 := by
  rw [herm_normalize, E.orthogonal_raw, zero_div]

theorem transport (J : Matrix m n ℝ) (ha : Jᵀ *ᵥ (J *ᵥ a) = a)
    (hb : Jᵀ *ᵥ (J *ᵥ b) = b) : EdgeGreen (J *ᵥ a) (J *ᵥ b) h k x y t := by
  refine ⟨E.pos, E.rev_pos, ?_, ?_, ?_, E.ratio, E.rev_ratio, E.delete, E.rev_delete⟩
  · rw [dotProduct_mulVec, ← mulVec_transpose, ha, E.root]
  · rw [dotProduct_mulVec, ← mulVec_transpose, hb, E.leaf]
  · rw [dotProduct_mulVec, ← mulVec_transpose, ha, E.cross]

end EdgeGreen

theorem EdgeGreen.edge_sum {a b : EdgeVec} {h k x y t : ℂ}
    (E : EdgeGreen a b h k x y t) : weight a b h + weight b a k = 1 := by
  let u := ![cavityU a b h, cavityU b a k]
  let Q := ![weight a b h, weight b a k]
  have H : ∀ i j : Fin 2, herm (u i) (u j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [u, E.norm_one, E.reverse.norm_one, E.orthogonal, E.reverse.orthogonal]
  have W : ∀ i r s, Q i r s = (u i r * conj (u i s)).re := by
    intro i
    fin_cases i
    · exact weight_eq_re _ _ E.pos
    · exact weight_eq_re _ _ E.rev_pos
  simpa [Fin.sum_univ_two, Q] using real_resolution u Q H W

omit [Fintype m] in
/-- Functoriality used both for compression to edge coordinates and lifting back. -/
theorem transport_weight (J : Matrix m n ℝ) (a b : n → ℝ) (h : ℂ) :
    J * weight a b h * Jᵀ = weight (J *ᵥ a) (J *ᵥ b) h := by
  simp only [weight, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
    Matrix.mulVec_add, Matrix.mulVec_smul]

/-- Second identity of (5.1). The two row-space conditions say that JᵀJ fixes
both label vectors. The next file constructs these conditions from whitening. -/
theorem EdgeGreen.projection {a b : n → ℝ} {h k x y t : ℂ}
    (E : EdgeGreen a b h k x y t) (J : Matrix (Fin 2) n ℝ)
    (ha : Jᵀ *ᵥ (J *ᵥ a) = a) (hb : Jᵀ *ᵥ (J *ᵥ b) = b) :
    weight a b h + weight b a k = Jᵀ * J := by
  have e := congrArg (fun M => Jᵀ * M * J) (E.transport J ha hb).edge_sum
  have lift := fun (v w : EdgeVec) (z : ℂ) => transport_weight Jᵀ v w z
  simp only [transpose_transpose] at lift
  simp only [Matrix.mul_add, Matrix.add_mul, lift, ha, hb, Matrix.mul_one] at e
  exact e

end GaussianWave

end

/-!
# Strict positivity and the kernel of an oriented real weight
-/

noncomputable section
namespace GaussianWave

open Matrix
open scoped MatrixOrder

variable {n m : Type*} [Fintype n] [Fintype m]

def energy (Q : Matrix n n ℝ) (s : n → ℝ) : ℝ := s ⬝ᵥ Q *ᵥ s

theorem rankOne_apply (a s : n → ℝ) :
    vecMulVec a a *ᵥ s = (a ⬝ᵥ s) • a := by
  ext r
  simp [mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem rankOne_energy (a s : n → ℝ) : energy (vecMulVec a a) s = (a ⬝ᵥ s)^2 := by
  rw [energy, rankOne_apply, dotProduct_smul, dotProduct_comm s a, smul_eq_mul, sq]

theorem energy_add (M N : Matrix n n ℝ) (s : n → ℝ) :
    energy (M + N) s = energy M s + energy N s := by
  rw [energy, add_mulVec, dotProduct_add]
  rfl

theorem energy_smul (M : Matrix n n ℝ) (t : ℝ) (s : n → ℝ) :
    energy (t • M) s = t * energy M s := by
  rw [energy, smul_mulVec, dotProduct_smul]
  rfl

theorem energy_transport (J : Matrix m n ℝ) (Q : Matrix m m ℝ) (s : n → ℝ) :
    energy (Jᵀ * Q * J) s = energy Q (J *ᵥ s) := by
  rw [energy, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem energy_one [DecidableEq n] (s : n → ℝ) : energy 1 s = s ⬝ᵥ s := by
  rw [energy, one_mulVec]

theorem energy_sum {ι : Type*} [Fintype ι] (Q : ι → Matrix n n ℝ) (s : n → ℝ) :
    ∑ i, energy (Q i) s = energy (∑ i, Q i) s := by
  simp only [energy, sum_mulVec, dotProduct_sum]

theorem energy_weight (a b s : n → ℝ) (h : ℂ) :
    energy (weight a b h) s =
      h.im⁻¹ * ((b ⬝ᵥ s) + h.re * (a ⬝ᵥ s))^2 + h.im * (a ⬝ᵥ s)^2 := by
  rw [weight, energy_add, energy_smul, energy_smul, rankOne_energy, rankOne_energy,
    add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem weight_nonneg (a b s : n → ℝ) {h : ℂ} (hp : 0 < h.im) :
    0 ≤ energy (weight a b h) s := by
  rw [energy_weight]
  exact add_nonneg (mul_nonneg (inv_pos.mpr hp).le (sq_nonneg _))
    (mul_nonneg hp.le (sq_nonneg _))

omit [Fintype n] in
theorem weight_hermitian (a b : n → ℝ) (h : ℂ) : (weight a b h).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, weight_transpose]

theorem weight_psd (a b : n → ℝ) {h : ℂ} (hp : 0 < h.im) :
    (weight a b h).PosSemidef := by
  refine ⟨weight_hermitian _ _ _, fun s => ?_⟩
  rw [star_trivial]
  exact weight_nonneg _ _ _ hp

theorem energy_sqrt [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosSemidef) (s : n → ℝ) :
    energy Q s = (CFC.sqrt Q *ᵥ s) ⬝ᵥ (CFC.sqrt Q *ᵥ s) := by
  have hT := (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hT
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, mulVec_mulVec,
    CFC.sqrt_mul_sqrt_self Q hQ.nonneg, dotProduct_comm]
  rfl

/-- The zero set is the orthogonal complement of *both* labels. -/
theorem energy_weight_eq_zero_iff (a b s : n → ℝ) {h : ℂ} (hp : 0 < h.im) :
    energy (weight a b h) s = 0 ↔ a ⬝ᵥ s = 0 ∧ b ⬝ᵥ s = 0 := by
  rw [energy_weight, add_eq_zero_iff_of_nonneg
    (mul_nonneg (inv_pos.mpr hp).le (sq_nonneg _)) (mul_nonneg hp.le (sq_nonneg _))]
  simp only [mul_eq_zero, (inv_pos.mpr hp).ne', hp.ne', false_or, sq_eq_zero_iff]
  constructor
  · rintro ⟨hu, ha⟩
    exact ⟨ha, by simpa [ha] using hu⟩
  · rintro ⟨ha, hb⟩
    simp [ha, hb]

theorem weight_kills {a b s : n → ℝ} (ha : a ⬝ᵥ s = 0) (hb : b ⬝ᵥ s = 0) (h : ℂ) :
    weight a b h *ᵥ s = 0 := by
  simp only [weight, add_mulVec, smul_mulVec, rankOne_apply, add_dotProduct,
    smul_dotProduct, ha, hb, smul_zero, zero_add, zero_smul]

/-- Strict positivity in standardized edge coordinates. -/
theorem EdgeGreen.posDef {a b : EdgeVec} {h k x y t : ℂ}
    (E : EdgeGreen a b h k x y t) : (weight a b h).PosDef := by
  refine ⟨weight_hermitian _ _ _, fun s hs => ?_⟩
  rw [star_trivial]
  refine (weight_nonneg a b s E.pos).lt_of_ne (fun e => hs ?_)
  obtain ⟨ha, hb⟩ := (energy_weight_eq_zero_iff a b s E.pos).mp e.symm
  calc
    s = (weight a b h + weight b a k) *ᵥ s := by rw [E.edge_sum, one_mulVec]
    _ = 0 := by rw [add_mulVec, weight_kills ha hb, weight_kills hb ha, add_zero]

/-- Strict positivity on the projected subspace of the star. -/
theorem positive_on_plane {a b s : n → ℝ} {h k : ℂ}
    (hp : 0 < h.im) (hs : (weight a b h + weight b a k) *ᵥ s = s)
    (hne : s ≠ 0) : 0 < energy (weight a b h) s := by
  refine (weight_nonneg a b s hp).lt_of_ne (fun e => hne ?_)
  obtain ⟨ha, hb⟩ := (energy_weight_eq_zero_iff a b s hp).mp e.symm
  rw [add_mulVec, weight_kills ha hb, weight_kills hb ha, add_zero] at hs
  exact hs.symm

theorem posDef_energy_zero_iff {Q : Matrix n n ℝ} (hQ : Q.PosDef) (s : n → ℝ) :
    energy Q s = 0 ↔ s = 0 := by
  constructor
  · intro he
    by_contra h
    have hp := hQ.2 s h
    rw [star_trivial] at hp
    exact hp.ne' he
  · rintro rfl
    simp [energy]

end GaussianWave

end

/-!
# Whitening the edge and compressing the weights

We derive rank two from the Green data, then construct J from the positive
square root exactly as in Section 5. No rank, frame, or projection hypothesis
is needed in `EdgeGreen.canonical_projection`.
-/

noncomputable section
namespace GaussianWave

open Matrix
open scoped MatrixOrder ComplexConjugate

variable {n : Type*} [Fintype n]

/-- The two real label functionals, in the order (root, neighbour). -/
def edgeL (a b : n → ℝ) : Matrix (Fin 2) n ℝ := Matrix.of ![a, b]

def edgeK (a b : n → ℝ) := edgeL a b * (edgeL a b)ᵀ

def edgeJ (a b : n → ℝ) := (CFC.sqrt (edgeK a b))⁻¹ * edgeL a b

theorem herm_linear (u v w : n → ℂ) (c d : ℂ) :
    herm u (c • v + d • w) = c * herm u v + d * herm u w := by
  simp only [herm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace EdgeGreen
variable {a b : n → ℝ} {h k x y t : ℂ} (E : EdgeGreen a b h k x y t)

include E

/-- Two independent real labels, deduced from just one of the orthogonality
equations and strict positivity of both cavity imaginary parts. -/
theorem independent {p q : ℝ} (hz : ∀ i, p * a i + q * b i = 0) : p = 0 ∧ q = 0 := by
  have relation :
      ((q : ℂ) - p * k) • raw a b h + ((p : ℂ) - q * h) • raw b a k = 0 := by
    funext i
    have w : (p : ℂ) * a i + q * b i = 0 := by exact_mod_cast hz i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, raw, Pi.zero_apply]
    calc
      _ = (1 - h*k) * ((p : ℂ) * a i + q * b i) := by ring
      _ = 0 := by rw [w, mul_zero]
  have e := congrArg (herm (raw a b h)) relation
  rw [herm_linear, E.norm_raw, E.orthogonal_raw, mul_zero, add_zero,
    show herm (raw a b h) 0 = 0 by simp [herm]] at e
  have u := (mul_eq_zero.mp e).resolve_right (Complex.ofReal_ne_zero.mpr E.pos.ne')
  have v := congrArg Complex.im (sub_eq_zero.mp u)
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] at v
  have hp := (mul_eq_zero.mp v.symm).resolve_right E.rev_pos.ne'
  exact ⟨hp, by simpa [hp] using u⟩

theorem edge_posDef : (edgeK a b).PosDef := by
  have hi : Function.Injective (edgeL a b).vecMul := by
    intro u v huv
    have hz : ∀ i, (u 0 - v 0) * a i + (u 1 - v 1) * b i = 0 := by
      intro i
      have hh := congrFun huv i
      simp [vecMul, dotProduct, edgeL, Fin.sum_univ_two] at hh
      linarith
    obtain ⟨h₀, h₁⟩ := E.independent hz
    funext i
    fin_cases i
    · exact sub_eq_zero.mp h₀
    · exact sub_eq_zero.mp h₁
  simpa only [edgeK, conjTranspose_eq_transpose_of_trivial] using
    PosDef.mul_conjTranspose_self _ hi

theorem sqrt_symm : (CFC.sqrt (edgeK a b))ᵀ = CFC.sqrt (edgeK a b) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    E.edge_posDef.posDef_sqrt.isHermitian.eq

theorem sqrt_unit : IsUnit (CFC.sqrt (edgeK a b)).det :=
  (isUnit_iff_isUnit_det _).mp E.edge_posDef.posDef_sqrt.isUnit

theorem whiten_labels : edgeJ a b * (edgeL a b)ᵀ = CFC.sqrt (edgeK a b) := by
  rw [edgeJ, Matrix.mul_assoc, ← edgeK]
  have hh := CFC.sqrt_mul_sqrt_self (edgeK a b) E.edge_posDef.posSemidef.nonneg
  exact (congrArg (fun M => (CFC.sqrt (edgeK a b))⁻¹ * M) hh.symm).trans
    (nonsing_inv_mul_cancel_left _ _ E.sqrt_unit)

theorem coisometry : edgeJ a b * (edgeJ a b)ᵀ = 1 := by
  conv_rhs => rw [← Matrix.mul_nonsing_inv _ E.sqrt_unit]
  conv_lhs => rhs; rw [edgeJ, transpose_mul, transpose_nonsing_inv, E.sqrt_symm]
  rw [← Matrix.mul_assoc, E.whiten_labels]

theorem fixes_labels : (edgeJ a b)ᵀ * (edgeJ a b * (edgeL a b)ᵀ) = (edgeL a b)ᵀ := by
  rw [E.whiten_labels, edgeJ, transpose_mul, transpose_nonsing_inv, E.sqrt_symm,
    Matrix.nonsing_inv_mul_cancel_right _ _ E.sqrt_unit]

theorem fixes_root : (edgeJ a b)ᵀ *ᵥ (edgeJ a b *ᵥ a) = a := by
  have ee := congrArg (fun M => M *ᵥ (Pi.single 0 (1 : ℝ))) E.fixes_labels
  simp only [mulVec_single_one] at ee
  exact ee

theorem fixes_leaf : (edgeJ a b)ᵀ *ᵥ (edgeJ a b *ᵥ b) = b := by
  have ee := congrArg (fun M => M *ᵥ (Pi.single 1 (1 : ℝ))) E.fixes_labels
  simp only [mulVec_single_one] at ee
  exact ee

theorem canonical_projection :
    weight a b h + weight b a k = (edgeJ a b)ᵀ * edgeJ a b :=
  E.projection _ E.fixes_root E.fixes_leaf

omit E in
theorem projection_symmetric :
    ((edgeJ a b)ᵀ * edgeJ a b)ᵀ = (edgeJ a b)ᵀ * edgeJ a b := by
  rw [transpose_mul, transpose_transpose]

theorem projection_idempotent :
    ((edgeJ a b)ᵀ * edgeJ a b) * ((edgeJ a b)ᵀ * edgeJ a b) =
      (edgeJ a b)ᵀ * edgeJ a b := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (edgeJ a b), E.coisometry, Matrix.one_mul]

theorem root_col : edgeJ a b *ᵥ a = (CFC.sqrt (edgeK a b)).col 0 := by
  rw [← E.whiten_labels]
  rfl

theorem leaf_col : edgeJ a b *ᵥ b = (CFC.sqrt (edgeK a b)).col 1 := by
  rw [← E.whiten_labels]
  rfl

end EdgeGreen

abbrev EdgeMat := Matrix (Fin 2) (Fin 2) ℝ

/-- q in edge coordinates. Only K and the outgoing cavity are needed. -/
def edgeWeight (K : EdgeMat) (h : ℂ) : EdgeMat :=
  weight ((CFC.sqrt K).col 0) ((CFC.sqrt K).col 1) h

namespace EdgeGreen
variable {a b : n → ℝ} {h k x y t : ℂ} (E : EdgeGreen a b h k x y t)
include E

theorem compressed :
    edgeJ a b * weight a b h * (edgeJ a b)ᵀ = edgeWeight (edgeK a b) h := by
  rw [transport_weight, E.root_col, E.leaf_col, edgeWeight]

theorem lift :
    (edgeJ a b)ᵀ * edgeWeight (edgeK a b) h * edgeJ a b = weight a b h := by
  have tr := transport_weight (edgeJ a b)ᵀ (edgeJ a b *ᵥ a) (edgeJ a b *ᵥ b) h
  rw [transpose_transpose, E.fixes_root, E.fixes_leaf, E.root_col, E.leaf_col] at tr
  exact tr

theorem q_posDef : (edgeWeight (edgeK a b) h).PosDef := by
  rw [edgeWeight, ← E.root_col, ← E.leaf_col]
  exact (E.transport _ E.fixes_root E.fixes_leaf).posDef

theorem projected_energy (s : n → ℝ) :
    energy (weight a b h) s = energy (edgeWeight (edgeK a b) h) (edgeJ a b *ᵥ s) := by
  rw [← E.lift, energy_transport]

/-- Pointwise integrand of (5.2), now as a strictly positive definite
quadratic form of the two real score components in edge coordinates. -/
theorem score_energy (s : n → ℝ) (v : EdgeVec) :
    energy (weight a b h) (s - (edgeJ a b)ᵀ *ᵥ v) =
      energy (edgeWeight (edgeK a b) h) (edgeJ a b *ᵥ s - v) := by
  rw [E.projected_energy, mulVec_sub, mulVec_mulVec v, E.coisometry, one_mulVec]

theorem score_energy_eq_zero_iff (s : n → ℝ) (v : EdgeVec) :
    energy (weight a b h) (s - (edgeJ a b)ᵀ *ᵥ v) = 0 ↔ edgeJ a b *ᵥ s = v := by
  rw [E.score_energy, posDef_energy_zero_iff E.q_posDef, sub_eq_zero]

end EdgeGreen

end GaussianWave

end

/-!
# Reversing the edge

The two incident stars can have different dimensions. Only the transported
two-dimensional covariance block, the reverse cavity and the transported
edge score law have to agree.
-/

noncomputable section
namespace GaussianWave
open Matrix
open scoped MatrixOrder

def swap : EdgeMat := !![0, 1; 1, 0]

@[simp] theorem swap_transpose : swapᵀ = swap := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem swap_sq : swap * swap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap, Matrix.mul_apply, Fin.sum_univ_two]

theorem swap_vec (v : EdgeVec) : swap *ᵥ v = ![v 1, v 0] := by
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, swap, Fin.sum_univ_two]

theorem swap_col_zero (K : EdgeMat) : (swap * K * swap).col 0 = swap *ᵥ K.col 1 := by
  ext i
  simp only [col_apply, Matrix.mul_apply, Fin.sum_univ_two, mulVec, dotProduct]
  simp [swap]

theorem swap_col_one (K : EdgeMat) : (swap * K * swap).col 1 = swap *ᵥ K.col 0 := by
  ext i
  simp only [col_apply, Matrix.mul_apply, Fin.sum_univ_two, mulVec, dotProduct]
  simp [swap]

theorem swap_psd {K : EdgeMat} (hK : K.PosSemidef) :
    (swap * K * swap).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, swap_transpose] using
    hK.mul_mul_conjTranspose_same swap

theorem sqrt_swap {K : EdgeMat} (hK : K.PosSemidef) :
    CFC.sqrt (swap * K * swap) = swap * CFC.sqrt K * swap := by
  apply (CFC.sqrt_eq_iff _ _ (swap_psd hK).nonneg
    (swap_psd (CFC.sqrt_nonneg K).posSemidef).nonneg).mpr
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc swap (swap * _), ← Matrix.mul_assoc swap swap,
    swap_sq, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt K),
    CFC.sqrt_mul_sqrt_self K hK.nonneg, Matrix.mul_assoc swap K]

theorem swap_weight {K : EdgeMat} (hK : K.PosSemidef) (k : ℂ) :
    swap * edgeWeight (swap * K * swap) k * swap =
      weight ((CFC.sqrt K).col 1) ((CFC.sqrt K).col 0) k := by
  rw [edgeWeight, sqrt_swap hK, swap_col_zero, swap_col_one]
  have tr := transport_weight swap (swap *ᵥ (CFC.sqrt K).col 1)
    (swap *ᵥ (CFC.sqrt K).col 0) k
  rwa [swap_transpose, mulVec_mulVec, mulVec_mulVec, swap_sq, one_mulVec, one_mulVec] at tr

variable {n : Type*} [Fintype n]

theorem swap_covariance (a b : n → ℝ) : edgeK b a = swap * edgeK a b * swap := by
  have hh : edgeL b a = swap * edgeL a b := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, swap, edgeL, Fin.sum_univ_two]
  rw [edgeK, edgeK, hh, transpose_mul, swap_transpose]
  simp only [Matrix.mul_assoc]

namespace EdgeGreen
variable {a b : n → ℝ} {h k x y t : ℂ} (E : EdgeGreen a b h k x y t)
include E

theorem complementary {K' : EdgeMat} (rev : K' = swap * edgeK a b * swap) :
    edgeWeight (edgeK a b) h + swap * edgeWeight K' k * swap = 1 := by
  rw [rev, swap_weight E.edge_posDef.posSemidef, edgeWeight, ← E.root_col, ← E.leaf_col]
  exact (E.transport _ E.fixes_root E.fixes_leaf).edge_sum

theorem pair_energy {K' : EdgeMat} (rev : K' = swap * edgeK a b * swap) (s : EdgeVec) :
    energy (edgeWeight (edgeK a b) h) s + energy (edgeWeight K' k) (swap *ᵥ s) =
      s ⬝ᵥ s := by
  rw [← energy_transport, swap_transpose, ← energy_add, E.complementary rev, energy_one]

end EdgeGreen
end GaussianWave

end

/-!
# Nondegenerate example and negative controls
-/

noncomputable section
namespace GaussianWave.Controls
open Matrix Complex

def a : EdgeVec := ![Real.sqrt (1/2), 0]
def b : EdgeVec := ![0, Real.sqrt (1/2)]

/-- Zero energy on the degree-two line. Used only to exercise the local
matrix identities, which do not require global expansion. -/
theorem line_edge : EdgeGreen a b I I (I/2) (I/2) (1/2) := by
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2), one_div]
  constructor <;> norm_num [a, b, dotProduct, Fin.sum_univ_two, hs, div_eq_mul_inv,
    ← mul_assoc, I_mul_I] <;> ring

theorem line_star : StarGreen a ![b,-b] ![I,I] (I/2) := by
  have H := line_edge
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2), one_div]
  refine ⟨?_, H.root, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num [a, b, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, b, dotProduct, Fin.sum_univ_two, hs, div_eq_mul_inv]

theorem line_resolution : weight a b I + weight a (-b) I = 1 := by
  simpa only [Fin.sum_univ_two] using line_star.sum_weights

/-- If Im h = 0, Lean's total inverse sends the formal weight to zero.
Thus an unguarded zero-residual implication would be false. -/
theorem zero_imaginary_failure :
    ∃ s : EdgeVec, energy (weight a b 0) s = 0 ∧ a ⬝ᵥ s ≠ 0 := by
  refine ⟨a, ?_, ?_⟩
  · simp [energy_weight]
  · rw [line_edge.root]
    norm_num [div_eq_mul_inv]

/-- One orientation has a genuine kernel off its two-dimensional plane. -/
theorem not_positive_on_whole_star :
    ¬ (weight ![1,0,0] ![0,1,0] I).PosDef := by
  intro h
  have e := (posDef_energy_zero_iff h ![0,0,1]).mp
    (by norm_num [energy_weight, dotProduct, Fin.sum_univ_succ])
  have hh : (1 : ℝ) = 0 := congrFun e 2
  exact one_ne_zero hh

/-- A rank-one weight would not recover the full two-coordinate score. -/
theorem rank_one_failure :
    ∃ M : EdgeMat, M.PosSemidef ∧ ∃ s : EdgeVec, energy M s = 0 ∧ s ≠ 0 := by
  refine ⟨weight ![1,0] 0 I, weight_psd _ _ (by simp), ![0,1], ?_, ?_⟩
  · norm_num [energy_weight, dotProduct, Fin.sum_univ_two]
  · intro e
    have := congrFun e 1
    norm_num at this
end GaussianWave.Controls

end
