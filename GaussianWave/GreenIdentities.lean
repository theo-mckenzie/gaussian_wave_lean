import GaussianWave.RegularEnergy

/-! The coordinate compressions for the two general Green identities.
Every operator acts on the full space, with zero extension of blocks. -/
noncomputable section
namespace GaussianWave.Green
open Set TypedTree Filter
open scoped Classical ComplexConjugate InnerProductSpace
variable {V : Type*} (H : Waves V →L[ℂ] Waves V) (S : Set V)
    {z : ℂ} {x y : V}

def mask (S : Set V) : Waves V →ₗ[ℂ] Waves V where
  toFun u := ⟨S.indicator u,square_iff.mp ((square_waves u).indicator S)⟩
  map_add' u v := by
    apply lp.ext
    funext i
    change S.indicator (fun j => u j + v j) i = S.indicator u i + S.indicator v i
    by_cases h : i ∈ S <;> simp [h]
  map_smul' c u := by
    apply lp.ext
    funext i
    change S.indicator (fun j => c * u j) i = c * S.indicator u i
    by_cases h : i ∈ S <;> simp [h]

theorem mask_apply (u : Waves V) (i : V) : mask S u i = if i ∈ S then u i else 0 := rfl

theorem mask_twice (u : Waves V) : mask S (mask S u) = mask S u := by
  apply lp.ext
  funext i
  by_cases h : i ∈ S <;> simp [mask_apply,h]

theorem complementary (u : Waves V) : mask Sᶜ u = u - mask S u := by
  apply lp.ext
  funext i
  change mask Sᶜ u i = u i - mask S u i
  by_cases h : i ∈ S <;> simp [mask_apply,h]

theorem mask_compl (u : Waves V) : mask S (mask Sᶜ u) = 0 := by
  rw [complementary,map_sub,mask_twice,sub_self]

theorem compl_mask (u : Waves V) : mask Sᶜ (mask S u) = 0 := by
  rw [complementary,mask_twice,sub_self]

theorem mask_symmetric : (mask S).IsSymmetric := by
  intro u v
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  by_cases h : i ∈ S <;> simp [mask_apply,h]

def compress : Waves V →L[ℂ] Waves V :=
  let P : Waves V →L[ℂ] Waves V := ⟨mask S,(mask_symmetric S).continuous⟩
  P.comp (H.comp P)

theorem compress_apply (u : Waves V) : compress H S u = mask S (H (mask S u)) := rfl

variable (A : IsSelfAdjoint H)
include A in
theorem compressed : IsSelfAdjoint (compress H S) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪mask S (H (mask S u)),v⟫_ℂ = ⟪u,mask S (H (mask S v))⟫_ℂ
  rw [mask_symmetric S,← mask_symmetric S u]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A) _ _

def shift (z : ℂ) := H.toLinearMap - z • (LinearMap.id : Waves V →ₗ[ℂ] Waves V)
def green (z : ℂ) : Waves V →L[ℂ] Waves V := -resolvent H z
def entry (z : ℂ) (x y : V) : ℂ := green H z (unitVector y) x

theorem shift_apply (z : ℂ) (u : Waves V) : shift H z u = H u - z • u := rfl

include A in
theorem outside (b : z.im ≠ 0) : z ∉ spectrum ℂ H :=
  fun h => b (A.im_eq_zero_of_mem_spectrum h)

include A in
theorem solve (b : z.im ≠ 0) (u : Waves V) : shift H z (green H z u) = u := by
  have h := Ring.mul_inverse_cancel _ (spectrum.notMem_iff.mp (outside H A b))
  have e := congrArg (fun L : Waves V →L[ℂ] Waves V => L u) h
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.algebraMap_apply,ContinuousLinearMap.one_apply] at e
  rw [shift_apply,green,ContinuousLinearMap.neg_apply,map_neg,smul_neg,neg_sub_neg]
  exact e

include A in
theorem inverse_solve (b : z.im ≠ 0) (u : Waves V) : green H z (shift H z u) = u := by
  have h := Ring.inverse_mul_cancel _ (spectrum.notMem_iff.mp (outside H A b))
  have e := congrArg (fun L : Waves V →L[ℂ] Waves V => L u) h
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.algebraMap_apply,ContinuousLinearMap.one_apply] at e
  rw [shift_apply,green,ContinuousLinearMap.neg_apply,← map_neg,neg_sub]
  exact e

end GaussianWave.Green

end

/-! Compressed inversion and elimination of the complementary block
on arbitrary ℓ² index sets. -/
noncomputable section
namespace GaussianWave.Green
open Set TypedTree Filter
open scoped Classical ComplexConjugate InnerProductSpace
variable {V : Type*} (H : Waves V →L[ℂ] Waves V) (S : Set V)
    {z : ℂ} {x y : V}

def restricted (z : ℂ) : Waves V →ₗ[ℂ] Waves V :=
  (mask S).comp ((green (compress H S) z).toLinearMap.comp (mask S))

theorem restricted_apply (z : ℂ) (u : Waves V) :
    restricted H S z u = mask S (green (compress H S) z (mask S u)) := rfl

theorem supported (z : ℂ) (u : Waves V) :
    mask S (restricted H S z u) = restricted H S z u := by
  rw [restricted_apply,mask_twice]

theorem ignores (z : ℂ) (u : Waves V) :
    restricted H S z (mask S u) = restricted H S z u := by
  rw [restricted_apply,mask_twice,← restricted_apply]

theorem shift_mask (z : ℂ) (u : Waves V) :
    mask S (shift H z (mask S u)) = shift (compress H S) z (mask S u) := by
  rw [shift_apply,shift_apply,map_sub,map_smul,compress_apply,mask_twice]

variable (A : IsSelfAdjoint H) (b : z.im ≠ 0)
include A b

theorem restricted_left (u : Waves V) :
    restricted H S z (shift H z (mask S u)) = mask S u := by
  rw [restricted_apply,shift_mask,inverse_solve _ (compressed H S A) b,mask_twice]

theorem restricted_right (u : Waves V) :
    mask S (shift H z (restricted H S z u)) = mask S u := by
  have e := congrArg (mask S) (solve _ (compressed H S A) b (mask S u))
  rw [shift_apply,map_sub,map_smul,compress_apply,mask_twice,mask_twice] at e
  rw [restricted_apply,shift_apply,map_sub,map_smul,mask_twice]
  exact e

theorem unique_restricted (u v : Waves V) (p : mask S v = v)
    (q : mask S (shift H z v) = mask S u) : restricted H S z u = v := by
  rw [← ignores H S z u,← q,ignores]
  have t := restricted_left H S A b v
  rwa [p] at t

omit A b in
theorem crosses (z : ℂ) (u : Waves V) :
    mask Sᶜ (shift H z (mask S u)) = mask Sᶜ (H (mask S u)) := by
  rw [shift_apply,map_sub,map_smul,compl_mask,smul_zero,sub_zero]

/-- Extend the prescribed coordinates by solving the homogeneous
equation on the complement of S. -/
def extend (z : ℂ) (u : Waves V) :=
  mask S u - restricted H Sᶜ z (H (mask S u))

omit A b in
theorem extend_mask (z : ℂ) (u : Waves V) : mask S (extend H S z u) = mask S u := by
  rw [extend,map_sub,mask_twice,restricted_apply,mask_compl,sub_zero]

theorem homogeneous (u : Waves V) : mask Sᶜ (shift H z (extend H S z u)) = 0 := by
  rw [extend,map_sub,map_sub,crosses,restricted_right H Sᶜ A b,sub_self]

theorem recovery (u : Waves V) (p : mask Sᶜ (shift H z u) = 0) :
    extend H S z u = u := by
  have e : restricted H Sᶜ z (H (mask S u)) = mask S u - u := by
    apply unique_restricted H Sᶜ A b
    · rw [map_sub,compl_mask,complementary]
      abel
    rw [map_sub,map_sub,crosses,p,sub_zero]
  rw [extend,e,sub_sub_cancel]

end GaussianWave.Green

end

/-! The appendix Schur complement as an exact operator identity.
Both orders of multiplication act as the identity on the chosen
coordinate subspace and vanish off it. -/
noncomputable section
namespace GaussianWave.Green
open Set TypedTree Filter
open scoped Classical ComplexConjugate InnerProductSpace
variable {V : Type*} (H : Waves V →L[ℂ] Waves V) (S : Set V)
    {z : ℂ} {x y : V}

def schur (z : ℂ) (u : Waves V) :=
  mask S (H (mask S u)) - z • mask S u -
    mask S (H (restricted H Sᶜ z (H (mask S u))))

def block (z : ℂ) (u : Waves V) := mask S (green H z (mask S u))

theorem schur_eq (z : ℂ) (u : Waves V) :
    schur H S z u = mask S (shift H z (extend H S z u)) := by
  rw [shift_apply,map_sub,map_smul,extend_mask,extend,map_sub,map_sub,schur]
  abel

variable (A : IsSelfAdjoint H) (b : z.im ≠ 0)
include A b

theorem schur_extension (u : Waves V) :
    schur H S z u = shift H z (extend H S z u) := by
  have e := homogeneous H S A b u
  rw [complementary,sub_eq_zero] at e
  rw [schur_eq,e.symm]

theorem schur_complement :
    (∀ u : Waves V, block H S z (schur H S z u) = mask S u) ∧
    (∀ u : Waves V, schur H S z (block H S z u) = mask S u) := by
  constructor
  · intro u
    have t : mask S (schur H S z u) = schur H S z u := by
      rw [schur_eq,mask_twice]
    rw [block,t,schur_extension H S A b,inverse_solve H A b,extend_mask]
  intro u
  have q : mask Sᶜ (shift H z (green H z (mask S u))) = 0 := by
    rw [solve H A b,compl_mask]
  have w (v : Waves V) : extend H S z (mask S v) = extend H S z v := by
    rw [extend,mask_twice,← extend]
  rw [schur_extension H S A b,block,w,recovery H S A b _ q,solve H A b]

end GaussianWave.Green

end

/-! Row form of Ward's identity for any bounded self-adjoint operator.
No symmetry under un-conjugated transposition is used. -/
noncomputable section
namespace GaussianWave.Green
open Set TypedTree Filter
open scoped Classical ComplexConjugate InnerProductSpace
variable {V : Type*} (H : Waves V →L[ℂ] Waves V) (S : Set V)
    {z : ℂ} {x y : V}

variable (A : IsSelfAdjoint H)

theorem inner_basis (u : Waves V) (i : V) : ⟪unitVector i,u⟫_ℂ = u i := by
  rw [unitVector,lp.inner_single_left]
  change u i * conj 1 = _
  simp

theorem basis_inner (u : Waves V) (i : V) : ⟪u,unitVector i⟫_ℂ = conj (u i) := by
  rw [← inner_conj_symm,inner_basis]

include A in
theorem shift_adjoint (u v : Waves V) (z : ℂ) :
    ⟪u,shift H z v⟫_ℂ = ⟪shift H (conj z) u,v⟫_ℂ := by
  rw [shift_apply,shift_apply,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right]
  have t : ⟪H u,v⟫_ℂ = ⟪u,H v⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A) u v
  rw [t,starRingEnd_self_apply]

include A in
theorem adjoint_entries (b : z.im ≠ 0) (i j : V) :
    entry H z i j = conj (entry H (conj z) j i) := by
  have c : (conj z).im ≠ 0 := by simpa using b
  have t := shift_adjoint H A (green H (conj z) (unitVector i)) (green H z (unitVector j)) z
  rw [solve H A b,solve H A c,basis_inner,inner_basis] at t
  exact t.symm

include A in
theorem diagonal_im (b : z.im ≠ 0) (i : V) :
    (entry H z i i).im = z.im * ‖green H z (unitVector i)‖^2 := by
  let u := green H z (unitVector i)
  have e := congrArg (fun v => ⟪u,v⟫_ℂ) (solve H A b (unitVector i))
  change ⟪u,shift H z u⟫_ℂ = ⟪u,unitVector i⟫_ℂ at e
  rw [shift_apply,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,basis_inner] at e
  have q : (⟪u,H u⟫_ℂ).im = 0 :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A).im_inner_self_apply u
  change ⟪u,H u⟫_ℂ - z * ((‖u‖:ℂ)^2) = conj (u i) at e
  have h := congrArg Complex.im e
  simp only [Complex.sub_im,q,zero_sub,Complex.conj_im,neg_inj,← Complex.ofReal_pow,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add] at h
  exact h.symm

include A in
theorem positive (b : 0 < z.im) (i : V) : 0 < (entry H z i i).im := by
  have n : green H z (unitVector i) ≠ 0 := by
    intro q
    have j := solve H A b.ne' (unitVector i)
    rw [q,map_zero] at j
    have r := congrArg (fun f : Waves V => f i) j
    change (0:ℂ) = unitVector i i at r
    simp [unitVector_apply] at r
  rw [diagonal_im H A b.ne']
  exact mul_pos b (pow_pos (norm_pos_iff.mpr n) _)

theorem norm_sq (u : Waves V) : ‖u‖^2 = ∑' i, ‖u i‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (2:ENNReal).toReal > 0) u

include A in
theorem ward (b : 0 < z.im) (i : V) :
    (∑' j, ‖entry H z i j‖^2) = (entry H z i i).im / z.im := by
  have c : (conj z).im ≠ 0 := by simpa using b.ne'
  have t := diagonal_im H A c i
  rw [Complex.conj_im,norm_sq] at t
  rw [adjoint_entries H A b.ne' i i,Complex.conj_im,t]
  simp_rw [fun j => adjoint_entries H A b.ne' i j,Complex.norm_conj]
  change _ = -(-z.im * (∑' j, ‖entry H (conj z) j i‖^2)) / z.im
  rw [neg_mul,neg_neg,mul_div_cancel_left₀ _ b.ne']

end GaussianWave.Green

end

/-! Deletion of a single coordinate and expansion of an off-diagonal
entry by its first step, including the countable-sum formulation. -/
noncomputable section
namespace GaussianWave.Green
open Set TypedTree Filter
open scoped Classical ComplexConjugate InnerProductSpace
variable {V : Type*} (H : Waves V →L[ℂ] Waves V) (S : Set V)
    {z : ℂ} {x y : V}

def deleted (z : ℂ) (x y w : V) :=
  restricted H {x}ᶜ z (unitVector w) y

theorem erase_iff (x : V) (u : Waves V) :
    mask {x}ᶜ u = u ↔ u x = 0 := by
  constructor
  · intro t
    have h := congrArg (fun w : Waves V => w x) t
    change mask {x}ᶜ u x = u x at h
    simpa [mask_apply] using h.symm
  intro h
  apply lp.ext
  funext w
  by_cases t : w = x <;> simp [mask_apply,t,h]

theorem erase_column (x : V) (u : Waves V) :
    mask {x}ᶜ u = u - (u x) • unitVector x := by
  rw [complementary]
  congr 1
  apply lp.ext
  funext w
  change mask {x} u w = u x * unitVector x w
  by_cases t : w = x <;> simp [mask_apply,unitVector_apply,t]

theorem erase_self (x : V) : mask {x}ᶜ (unitVector x) = 0 := by
  rw [erase_column,unitVector_apply,if_pos rfl,one_smul,sub_self]

variable (A : IsSelfAdjoint H) (b : 0 < z.im)
include A b

theorem delete_column (x w : V) :
    restricted H {x}ᶜ z (unitVector w) =
    green H z (unitVector w) - (entry H z x w / entry H z x x) • green H z (unitVector x) := by
  have n : entry H z x x ≠ 0 := by
    intro q
    have v := positive H A b x
    rw [q,Complex.zero_im] at v
    exact lt_irrefl _ v
  apply unique_restricted H {x}ᶜ A b.ne'
  · rw [erase_iff]
    change entry H z x w - (entry H z x w / entry H z x x) * entry H z x x = 0
    rw [div_mul_cancel₀ _ n,sub_self]
  rw [map_sub,map_smul,solve H A b.ne',solve H A b.ne',map_sub,map_smul,erase_self,
    smul_zero,sub_zero]

theorem walk_decomposition (x y w : V) :
    deleted H z x y w = entry H z y w - entry H z y x * entry H z x w / entry H z x x := by
  rw [deleted,delete_column H A b]
  change entry H z y w - (entry H z x w / entry H z x x) * entry H z y x = _
  rw [mul_comm (entry H z x w / _),mul_div_assoc]

omit b in
theorem row_action (x : V) (u : Waves V) :
    H u x = ∑' j, H (unitVector j) x * u j := by
  have w (v : Waves V) : H v x = ⟪H (unitVector x), v⟫_ℂ := by
    rw [← inner_basis (H v) x]
    exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A) _ _).symm
  rw [w,lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  rw [w,basis_inner]
  change u j * conj (H (unitVector x) j) = _
  exact mul_comm _ _

theorem removed_source (h : y ≠ x) :
    let u := restricted H {x}ᶜ z (unitVector y)
    shift H z u = unitVector y + (H u x) • unitVector x := by
  intro u
  have v : u x = 0 := (erase_iff _ _).mp (supported H _ _ _)
  have e : mask {x}ᶜ (shift H z u) = mask {x}ᶜ (unitVector y) :=
    restricted_right H _ A b.ne' _
  rw [erase_column,(erase_iff x (unitVector y)).mpr (by simp [unitVector_apply,h.symm])] at e
  have f : shift H z u x = H u x := by
    change H u x - z * u x = _
    rw [v,mul_zero,sub_zero]
  rw [f] at e
  exact sub_eq_iff_eq_add.mp e

theorem first_step (h : y ≠ x) :
    entry H z x y = -entry H z x x * (∑' j : {w : V // w ≠ x},
      H (unitVector j.val) x * deleted H z x j.val y) := by
  let u := restricted H {x}ᶜ z (unitVector y)
  have v : u x = 0 := (erase_iff _ _).mp (supported H _ _ _)
  have w := congrArg (green H z) (removed_source H A b h)
  dsimp only at w
  rw [inverse_solve H A b.ne',map_add,map_smul] at w
  have e := congrArg (fun t : Waves V => t x) w
  change u x = entry H z x y + H u x * entry H z x x at e
  have q : (∑' j : {w : V // w ≠ x}, H (unitVector j.val) x * deleted H z x j.val y) =
      H u x := by
    rw [row_action H A]
    change (∑' j : ({x}ᶜ : Set V), H (unitVector j.val) x * u j.val) = _
    rw [tsum_subtype (s := ({x}ᶜ : Set V)) (f := fun j => H (unitVector j) x * u j)]
    apply tsum_congr
    intro i
    by_cases h : i = x <;> simp [h,v]
  rw [q,neg_mul,mul_comm]
  rw [v] at e
  exact eq_neg_of_add_eq_zero_left e.symm

end GaussianWave.Green

end

/-! Summability of the row identities, and both adjoint products. -/
noncomputable section
namespace GaussianWave.Green
open Set TypedTree Filter
open scoped Classical ComplexConjugate InnerProductSpace
variable {V : Type*} (H : Waves V →L[ℂ] Waves V) (S : Set V)
    {z : ℂ} {x y : V}

variable (A : IsSelfAdjoint H)
include A

theorem row_summable (x : V) (u : Waves V) :
    Summable fun j => H (unitVector j) x * u j := by
  refine (lp.summable_inner (𝕜 := ℂ) (H (unitVector x)) u).congr ?_
  intro j
  have w : H (unitVector j) x = conj (H (unitVector x) j) := by
    rw [← inner_basis (H (unitVector j)) x, ← basis_inner]
    exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A) _ _).symm
  rw [w]
  change u j * conj (H (unitVector x) j) = _
  exact mul_comm _ _

theorem first_step_hasSum (b : 0 < z.im) (h : y ≠ x) :
    HasSum (fun j : {w : V // w ≠ x} =>
      -entry H z x x * (H (unitVector j.val) x * deleted H z x j.val y))
      (entry H z x y) := by
  rw [first_step H A b h]
  exact ((row_summable H A x (restricted H {x}ᶜ z (unitVector y))).subtype
    ({x}ᶜ : Set V)).hasSum.mul_left _

theorem ward_hasSum (b : 0 < z.im) (i : V) :
    HasSum (fun j => ‖entry H z i j‖^2) ((entry H z i i).im / z.im) := by
  rw [← ward H A b]
  apply Summable.hasSum
  simp_rw [fun j => adjoint_entries H A b.ne' i j,Complex.norm_conj]
  simpa [entry] using (lp.hasSum_norm (by norm_num : (2:ENNReal).toReal > 0)
    (green H (conj z) (unitVector i))).summable

theorem green_adjoint (b : z.im ≠ 0) : (green H z).adjoint = green H (conj z) := by
  have c : (conj z).im ≠ 0 := by simpa using b
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h := shift_adjoint H A (green H (conj z) v) (green H z u) z
  rw [solve H A b,solve H A c] at h
  exact h.symm

theorem green_difference {w : ℂ} (b : z.im ≠ 0) (c : w.im ≠ 0) :
    green H z - green H w = (z - w) • (green H z * green H w) := by
  apply ContinuousLinearMap.ext
  intro v
  have j : v - shift H z (green H w v) = (z - w) • green H w v := by
    conv_lhs => lhs; rw [← solve H A c v]
    rw [shift_apply,shift_apply,sub_smul]
    abel
  have e := congrArg (green H z) j
  rw [map_sub,inverse_solve H A b,map_smul] at e
  exact e

theorem ward_operator (b : z.im ≠ 0) :
    let G := green H z
    G - G.adjoint = (2 * Complex.I * z.im) • (G.adjoint * G) ∧
    G - G.adjoint = (2 * Complex.I * z.im) • (G * G.adjoint) := by
  dsimp only
  have c : (conj z).im ≠ 0 := by simpa using b
  have t : z - conj z = 2 * Complex.I * z.im := by
    rw [Complex.sub_conj]
    push_cast
    ring
  rw [green_adjoint H A b,← t]
  refine ⟨?_,green_difference H A b c⟩
  rw [← neg_sub (conj z) z,neg_smul,← green_difference H A c b,neg_sub]

end GaussianWave.Green

end
