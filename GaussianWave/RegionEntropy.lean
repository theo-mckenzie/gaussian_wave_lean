import GaussianWave.Scaling

/-!
# Complete interior equations for the two families of regions
-/

noncomputable section
namespace GaussianWave.TypedTree
open Matrix Region Set
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l : ℝ} {S I : Set V}

theorem fits_edge (E : Expanding B) (C : Boundary B l) {x y : V} (h : D.graph.Adj x y) (z : V → ℝ) :
    Fits (D.kernel C) (D.lens x y 0) z := by
  obtain ⟨i,rfl⟩ := D.nbr_onto h
  let u := ![x,D.nbr x i]
  have sub : ∀ j, u j ∈ D.lens x (D.nbr x i) 0 := by
    intro j
    fin_cases j <;> simp [u,lens]
  have onto : ∀ b ∈ D.lens x (D.nbr x i) 0, ∃ j, u j = b := by
    intro b hb
    simp only [lens,ball_zero,Set.mem_union,Set.mem_singleton_iff] at hb
    rcases hb with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  let F := C.data (D.ty x)
  let W := E.frames l (D.ty x)
  let R := F.star W
  have d := D.kernel_star C (x := x) rfl
  have pd : (Matrix.of fun j k => D.kernel C (u j) (u k)).PosDef := by
    let f := ![none,some i]
    have t : (Matrix.of fun j k => D.kernel C (u j) (u k)) =
        F.K.submatrix f f := by
      ext j k
      have v : ∀ j, u j = D.site (x := x) rfl (f j) := by intro m; fin_cases m <;> rfl
      simpa only [of_apply,submatrix_apply,v] using d (f j) (f k)
    rw [t]
    have e : F.K.submatrix f f = R.K i := by
      ext j k
      have a := (F.gram_rows W (f j) (f k)).symm
      fin_cases j <;> fin_cases k <;> exact a
    rw [e]
    exact (R.edge i).edge_posDef
  intro n f g
  let L : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun j => f (u j)
  let M := Matrix.of fun j k => D.kernel C (u j) (u k)
  have e : L * Lᵀ = M := by
    ext j k
    exact g (u j) (sub j) (u k) (sub k)
  have p : IsUnit M.det := (isUnit_iff_isUnit_det _).mp pd.isUnit
  let v := Lᵀ *ᵥ (M⁻¹ *ᵥ (z ∘ u))
  have a : L *ᵥ v = z ∘ u := by
    unfold v
    rw [mulVec_mulVec,e,mulVec_mulVec,mul_nonsing_inv _ p,one_mulVec]
  refine ⟨v,fun b hb => ?_⟩
  obtain ⟨j,rfl⟩ := onto b hb
  exact congrFun a j

structure Patch (D : TypedTree B V) (S I : Set V) : Prop where
  sub : I ⊆ S
  neighbors : ∀ x ∈ I, ∀ i, D.nbr x i ∈ S
  extend : ∀ {l} (C : Boundary B l) (z : V → ℝ), D.Equations l z I → Fits (D.kernel C) S z

variable (D) (E : Expanding B)
include E in
theorem ball_patch (x : V) (k : ℕ) : Patch D (D.ball x (k+1)) (D.ball x k) :=
  ⟨D.ball_mono x (Nat.le_succ k),D.ball_neighbors x k,fun C _ => D.fits_ball E C k x⟩

include E in
theorem lens_patch {x y : V} (h : D.graph.Adj x y) (k : ℕ) :
    Patch D (D.lens x y (k+1)) (D.lens x y k) := by
  refine ⟨Set.union_subset_union (D.ball_mono _ (Nat.le_succ k)) (D.ball_mono _ (Nat.le_succ k)),
    ?_,fun C z => (D.lens_image E C (z := z) h k).mpr⟩
  intro w q i
  exact q.imp (fun p => D.ball_neighbors x k w p i) (fun p => D.ball_neighbors y k w p i)

include E in
theorem edge_patch {x y : V} (h : D.graph.Adj x y) : Patch D (D.lens x y 0) ∅ :=
  ⟨empty_subset _,fun _ p => False.elim p,fun C z _ => fits_edge E C h z⟩

namespace Patch
variable {D} (P : D.Patch S I) (l : ℝ)
def core (x : I) : S := ⟨x,P.sub x.property⟩
def around (x : I) (i : Fin (B.deg (D.ty x))) : S := ⟨D.nbr x i,P.neighbors x x.property i⟩

def equations : Matrix I S ℝ := by
  classical
  exact Matrix.of fun x =>
    (∑ i, (Pi.single (P.around x i) 1 : S → ℝ)) - l • (Pi.single (P.core x) 1 : S → ℝ)

theorem evaluate [Fintype S] (z : S → ℝ) (x : I) :
    (P.equations l *ᵥ z) x = (∑ i, z (P.around x i)) - l*z (P.core x) := by
  classical
  change ((∑ i, (Pi.single (P.around x i) 1 : S → ℝ)) -
    l • (Pi.single (P.core x) 1 : S → ℝ)) ⬝ᵥ z = _
  rw [sub_dotProduct,sum_dotProduct,smul_dotProduct]
  simp [single_dotProduct]

end Patch
end GaussianWave.TypedTree

end

/-!
# Boundary rank from the real point source

The real part of the boundary resolvent supplies an explicit right
inverse of the interior equations. Thus their independence and the rank
of the covariance follow without a nonsingularity assumption.
-/

noncomputable section
namespace GaussianWave.TypedTree.Patch
open Matrix Region Set

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
    {D : TypedTree B V} {l : ℝ} {S I : Set V} (P : D.Patch S I)
    (C : Boundary B l) [Fintype S]

theorem multiply {J : Type*} (M : Matrix S J ℝ) (i : I) (j : J) :
    (P.equations l * M) i j = (∑ k, M (P.around i k) j) - l * M (P.core i) j :=
  P.evaluate l (M.col j) i

theorem annihilate : P.equations l * covMat (D.kernel C) S = 0 := by
  ext i j
  rw [P.multiply]
  change (∑ k, D.kernel C (D.nbr i k) j) - l * D.kernel C i j = 0
  simp_rw [fun x => D.kernel_symm C x j]
  rw [D.kernel_solution,sub_self]

def realInverse (D : TypedTree B V) (C : Boundary B l) (S I : Set V) : Matrix S I ℝ :=
  Matrix.of fun x y => (D.green C x y).re

theorem right_inverse [DecidableEq I] : P.equations l * realInverse D C S I = 1 := by
  classical
  ext i j
  rw [P.multiply,one_apply]
  have a := congrArg Complex.re (D.green_source C i j)
  simp only [Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,apply_ite Complex.re,Complex.one_re,Complex.zero_re] at a
  simpa [realInverse,around,core,Subtype.val_inj] using a

theorem range_eq :
    LinearMap.range (covMat (D.kernel C) S).mulVecLin = LinearMap.ker (P.equations l).mulVecLin := by
  classical
  ext y
  constructor
  · rintro ⟨w,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,P.annihilate,zero_mulVec]
  · intro hy
    let z (x : V) := if hx : x ∈ S then y ⟨x,hx⟩ else 0
    have r (x : S) : z x = y x := by simp [z]
    have q : D.Equations l z I := by
      intro x hx
      let i : I := ⟨x,hx⟩
      change (∑ j, z (P.around i j)) = l * z (P.core i)
      have a := congrFun (LinearMap.mem_ker.mp hy) i
      rw [mulVecLin_apply,P.evaluate,Pi.zero_apply,sub_eq_zero] at a
      simpa only [r] using a
    have ps : (covMat (D.kernel C) S).PosSemidef := D.kernel_psd C (fun i : S => i.val)
    obtain ⟨w,h⟩ := (fits_iff ps).mp (P.extend C z q)
    exact ⟨w,h.trans (funext r)⟩

include P in
theorem rank [Fintype I] :
    (covMat (D.kernel C) S).rank + Fintype.card I = Fintype.card S := by
  classical
  have s : Function.Surjective (P.equations l).mulVecLin := by
    intro y
    refine ⟨realInverse D C S I *ᵥ y,?_⟩
    rw [mulVecLin_apply,mulVec_mulVec,P.right_inverse,one_mulVec]
  rw [Matrix.rank,P.range_eq,add_comm]
  have t : LinearMap.range (P.equations l).mulVecLin = ⊤ := LinearMap.range_eq_top.mpr s
  have u := (P.equations l).mulVecLin.finrank_range_add_finrank_ker
  rwa [t,finrank_top,Module.finrank_pi,Module.finrank_pi] at u

end GaussianWave.TypedTree.Patch

end

/-!
# The compressed inverse near a singular covariance

Write T for the interior equation operator, with rows indexed by the
interior. Normalize the finite-height covariance by dividing M by η.
For that normalized matrix J one has J Tᵀ = η U. Replace J by J + U T.
This replacement leaves the inverse compression on ker T unchanged and
has an invertible limit. This avoids inversion at a singular matrix.
-/

noncomputable section
namespace GaussianWave
open Matrix Filter Topology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {r : ℕ} {K : Matrix ι ι ℝ} {T : Matrix κ ι ℝ} {U : Matrix ι κ ℝ}

structure Compression (R : Reduced K r) (T : Matrix κ ι ℝ) (U : Matrix ι κ ℝ) : Prop where
  zero : T * K = 0
  image : LinearMap.range K.mulVecLin = LinearMap.ker T.mulVecLin
  right : T * U = 1

namespace Compression
variable {R : Reduced K r} (H : Compression R T U)
include H

omit [DecidableEq ι] [Fintype κ] in
theorem left : T * R.A = 0 := by
  have a := H.zero
  simp only [← R.gram] at a
  have b := congrArg (fun m => m * R.Pᵀ) a
  dsimp only at b
  rwa [Matrix.zero_mul,← Matrix.mul_assoc T,Matrix.mul_assoc (T * R.A),← transpose_mul,R.left,transpose_one,Matrix.mul_one] at b

omit [DecidableEq ι] in
theorem test : T * (K + U*T) = T := by
  rw [Matrix.mul_add,H.zero,zero_add,← Matrix.mul_assoc,H.right,Matrix.one_mul]

theorem unit : IsUnit (K + U*T).det := by
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  suffices a : ∀ x, (K + U*T) *ᵥ x = 0 → x = 0 by
    intro x y e
    exact sub_eq_zero.mp (a _ (by rw [mulVec_sub,e,sub_self]))
  intro x e
  have v : T *ᵥ x = 0 := by
    have a := congrArg T.mulVec e
    rwa [mulVec_mulVec,H.test,mulVec_zero] at a
  rw [add_mulVec,← mulVec_mulVec,v,mulVec_zero,add_zero] at e
  have w : x ∈ LinearMap.range K.mulVecLin := by
    rw [H.image,LinearMap.mem_ker,mulVecLin_apply,v]
  obtain ⟨y,h⟩ := w
  change K *ᵥ y = x at h
  have b : Kᵀ = K := by simp only [← R.gram,transpose_mul,transpose_transpose]
  apply dotProduct_self_eq_zero.mp
  calc
    x ⬝ᵥ x = x ⬝ᵥ (K *ᵥ y) := by rw [h]
    _ = 0 := by rw [dotProduct_mulVec,← mulVec_transpose,b,e,zero_dotProduct]

theorem limit_identity : R.Aᵀ * (K + U*T)⁻¹ * R.A = 1 := by
  let Z := K + U*T
  have a : T * Z⁻¹ = T := calc
    _ = T * Z * Z⁻¹ := by rw [show T * Z = T from H.test]
    _ = _ := mul_nonsing_inv_cancel_right _ _ H.unit
  have b : K * Z⁻¹ * R.A = R.A := by
    have w : (K + U*T) * Z⁻¹ * R.A = R.A := by
      rw [Matrix.mul_assoc];exact mul_nonsing_inv_cancel_left _ _ H.unit
    rwa [Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc U,a,Matrix.mul_assoc U,
      H.left,Matrix.mul_zero,add_zero] at w
  have d := congrArg (fun m => R.P * m) b
  dsimp only at d
  have w : R.P * K = R.Aᵀ := by
    simp only [← R.gram]
    rw [← Matrix.mul_assoc,R.left,Matrix.one_mul]
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,w,R.left] at d

theorem replace {J : Matrix ι ι ℝ} {W : Matrix ι κ ℝ} {t : ℝ}
    (ht : t ≠ 0) (e : J * Tᵀ = t • W) (v : IsUnit (J + W*T).det) :
    IsUnit J.det ∧ R.Aᵀ * J⁻¹ = R.Aᵀ * (J + W*T)⁻¹ := by
  let D := 1 + t⁻¹ • (Tᵀ * T)
  have f : J * D = J + W*T := by
    unfold D
    rw [Matrix.mul_add,Matrix.mul_one, Matrix.mul_smul,← Matrix.mul_assoc,
      e,Matrix.smul_mul,inv_smul_smul₀ ht]
  have u := v
  rw [← f,det_mul] at u
  have p := isUnit_of_mul_isUnit_left u
  have b : R.Aᵀ * J⁻¹ * (J + W*T) = R.Aᵀ := by
    rw [← f,← Matrix.mul_assoc,nonsing_inv_mul_cancel_right J _ p]
    unfold D
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,← transpose_mul,
      H.left,transpose_zero,Matrix.zero_mul,smul_zero,add_zero]
  refine ⟨p,?_⟩
  have a := congrArg (fun m => m * (J + W*T)⁻¹) b
  dsimp only at a
  rwa [mul_nonsing_inv_cancel_right _ _ v] at a

theorem converge (J : ℝ → Matrix ι ι ℝ) (W : ℝ → Matrix ι κ ℝ)
    (hJ : Tendsto J (𝓝[>] 0) (𝓝 K)) (hW : Tendsto W (𝓝[>] 0) (𝓝 U))
    (h : ∀ t, 0 < t → J t * Tᵀ = t • W t) :
    (∀ᶠ t in 𝓝[>] 0, IsUnit (J t).det) ∧
    Tendsto (fun t => R.Aᵀ * (J t)⁻¹ * R.A) (𝓝[>] 0) (𝓝 1) := by
  let F := fun t => J t + W t * T
  have a : Tendsto F (𝓝[>] 0) (𝓝 (K+U*T)) := by
    have m : Continuous (fun X : Matrix ι κ ℝ => X * T) :=
      continuous_id.matrix_mul continuous_const
    exact hJ.add ((m.tendsto _).comp hW)
  have b := ((continuous_id.matrix_det.tendsto (K+U*T)).comp a).eventually
    (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds H.unit.ne_zero)
  have w : ∀ᶠ t in 𝓝[>] 0, IsUnit (J t).det ∧
      R.Aᵀ * (J t)⁻¹ = R.Aᵀ * (F t)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin,b] with t ht hv
    exact H.replace (show 0 < t from ht).ne' (h t ht) (isUnit_iff_ne_zero.mpr hv)
  refine ⟨w.mono (fun _ h => h.1),?_⟩
  have c : ContinuousAt Ring.inverse (K+U*T).det := by
    simp only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ H.unit.ne_zero
  have d := (continuousAt_matrix_inv _ c).tendsto.comp a
  have e : Continuous (fun X : Matrix ι ι ℝ => R.Aᵀ * X * R.A) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have q := (e.tendsto _).comp d
  change Tendsto (fun t => R.Aᵀ * (F t)⁻¹ * R.A) _ (𝓝 (R.Aᵀ * (K+U*T)⁻¹ * R.A)) at q
  rw [H.limit_identity] at q
  apply q.congr'
  filter_upwards [w] with t ht
  exact congrArg (fun m => m * R.A) ht.2.symm

end Compression
end GaussianWave

end

/-!
# Compression at an actual regular energy

For a covariance factor A of full column rank, the target is
η Aᵀ Mη⁻¹ A → 1. These are whitened coordinates on the solution space.
-/

noncomputable section
namespace GaussianWave
open Matrix Region Filter Topology Set
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l : ℝ} {S I : Set V}

namespace RegularEnergy
variable (Z : RegularEnergy D l)

def imaginary (S : Set V) (t : ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y => (Z.G t x y).im

def realBlock (S I : Set V) (t : ℝ) : Matrix S I ℝ :=
  Matrix.of fun x i => (Z.G t x i).re

def noise (S : Set V) (t : ℝ) := t • Z.imaginary S t

theorem im_equation {t : ℝ} (ht : 0 < t) (x y : V) :
    (∑ i, (Z.G t x (D.nbr y i)).im) - l * (Z.G t x y).im = t * (Z.G t x y).re := by
  have q := congrArg Complex.im (((Z.columns t ht).full x).point y)
  simp only [TypedTree.op,Complex.sub_im,Complex.im_sum,Complex.mul_im,spectralPoint,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
    Complex.I_re,Complex.I_im,apply_ite Complex.im,Complex.one_im,Complex.zero_im,
    zero_add,mul_one,mul_zero,sub_zero,add_zero,ite_self] at q
  linarith

theorem on_constraints (P : D.Patch S I) [Fintype S] {t : ℝ} (ht : 0 < t) :
    Z.imaginary S t * (P.equations l)ᵀ = t • Z.realBlock S I t := by
  ext x i
  change Z.imaginary S t x ⬝ᵥ (P.equations l) i = _
  rw [dotProduct_comm]
  exact (P.evaluate l (Z.imaginary S t x) i).trans (Z.im_equation ht x i)

variable (E : Expanding B)
include E in
theorem im_limit (S : Set V) :
    Tendsto (Z.imaginary S) (𝓝[>] 0) (𝓝 (covMat Z.K S)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => Z.covariance_limit E i j

theorem real_limit (S I : Set V) :
    Tendsto (Z.realBlock S I) (𝓝[>] 0)
      (𝓝 (TypedTree.Patch.realInverse D (Z.boundary E) S I)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    Complex.continuous_re.continuousAt.tendsto.comp (Z.green_limit E i j)

variable [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  (P : D.Patch S I) {r : ℕ} (R : Reduced (covMat Z.K S) r)

omit [DecidableEq S] [Fintype I] in
theorem compression : Compression R (P.equations l)
    (TypedTree.Patch.realInverse D (Z.boundary E) S I) where
  zero := by rw [Z.kernel_eq E];exact P.annihilate _
  image := by rw [Z.kernel_eq E];exact P.range_eq _
  right := P.right_inverse _

omit [DecidableEq S] [DecidableEq I] in
include P E R in
theorem chart_rank : r + Fintype.card I = Fintype.card S := by
  have u := R.rank
  rw [Z.kernel_eq E] at u
  rw [← u]
  exact P.rank _

include P E in
theorem inverse_limit :
    (∀ᶠ t in 𝓝[>] 0, IsUnit (Z.imaginary S t).det) ∧
    Tendsto (fun t => R.Aᵀ * (Z.imaginary S t)⁻¹ * R.A) (𝓝[>] 0) (𝓝 1) :=
  (Z.compression E P R).converge _ _ (Z.im_limit E S) (Z.real_limit E S I)
    (fun _ ht => Z.on_constraints P ht)

include P E in
theorem compressed_limit :
    Tendsto (fun t => t • (R.Aᵀ * (Z.noise S t)⁻¹ * R.A)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨u,h⟩ := Z.inverse_limit E P R
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,u] with t ht hu
  have ht' : t ≠ 0 := (show 0 < t from ht).ne'
  have g : (Z.noise S t)⁻¹ = t⁻¹ • (Z.imaginary S t)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [noise,Matrix.smul_mul,Matrix.mul_smul,nonsing_inv_mul _ hu,inv_smul_smul₀ ht']
  rw [g,Matrix.mul_smul,Matrix.smul_mul,smul_inv_smul₀ ht']

include P E in
theorem logdet_limit : Tendsto
    (fun t => Real.log (R.Aᵀ * (Z.noise S t)⁻¹ * R.A).det + r * Real.log t)
    (𝓝[>] 0) (𝓝 0) := by
  have a := (continuous_id.matrix_det.tendsto _).comp (Z.compressed_limit E P R)
  change Tendsto (fun t => (t • (R.Aᵀ * (Z.noise S t)⁻¹ * R.A)).det) _ (𝓝 (1 : Cov r).det) at a
  rw [det_one] at a
  have b := (Real.continuousAt_log one_ne_zero).tendsto.comp a
  rw [Real.log_one] at b
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin,a.eventually_ne one_ne_zero] with t ht hu
  have ht' := (show 0 < t from ht).ne'
  dsimp only [Function.comp_apply]
  rw [det_smul,Fintype.card_fin] at hu ⊢
  rw [Real.log_mul (pow_ne_zero _ ht') (right_ne_zero_of_mul hu),Real.log_pow,add_comm]

end RegularEnergy
end GaussianWave

end

/-!
# The finite linear functional on statistics of actual regions
-/

noncomputable section
namespace GaussianWave
open Matrix Region MeasureTheory ProbabilityTheory Filter Topology Set

abbrev Statistic (V : Type*) := {S : Set V // S.Finite} → ℝ

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
    {D : TypedTree B V} {l : ℝ}

namespace TypedTree
variable (D) (E : Expanding B)

def L (k : ℕ) : Statistic V →ₗ[ℝ] ℝ where
  toFun f := contrast B (fun a => f ⟨_,D.ball_finite (D.root E a) (k+1)⟩)
    (fun a i => f ⟨_,D.lens_finite (D.root E a) (D.site (D.root_type E a) (some i)) k⟩)
  map_add' := by
    intro f g
    unfold contrast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c f
    unfold contrast
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum]
    ring

theorem L_tendsto {α : Type*} {f : α → Statistic V} {g : Statistic V} {p : Filter α}
    (k : ℕ) (v : ∀ x, Tendsto (fun t => f t ⟨_,D.ball_finite x (k+1)⟩) p
        (𝓝 (g ⟨_,D.ball_finite x (k+1)⟩)))
    (e : ∀ x y, D.graph.Adj x y → Tendsto (fun t => f t ⟨_,D.lens_finite x y k⟩) p
        (𝓝 (g ⟨_,D.lens_finite x y k⟩))) :
    Tendsto (fun t => D.L E k (f t)) p (𝓝 (D.L E k g)) := by
  unfold L
  simp only [LinearMap.coe_mk,AddHom.coe_mk,contrast]
  apply tendsto_finset_sum
  intro a _
  apply Tendsto.const_mul
  apply (v _).sub
  apply Tendsto.div_const
  apply tendsto_finset_sum
  intro i _
  exact e _ _ (D.slots (D.root_type E a) i).property

end TypedTree

namespace Region

def costField (μ ν : Measure (V → ℝ)) : Statistic V := fun S => F μ ν S.val

theorem cost_refl (μ : Measure (V → ℝ)) [IsProbabilityMeasure μ] (S : Set V) :
    Finite μ μ S :=
  ⟨Measure.AbsolutelyContinuous.rfl,(integrable_zero _ _ _).congr (llr_self _).symm⟩

end Region

namespace Process
variable (X Y : Process D) (E : Expanding B)

theorem contrast_cost (k : ℕ) : D.L E k (costField X.μ Y.μ) = (X.levels Y E).value k := rfl

theorem local_refl : X.LocalFinite X := fun _ _ => cost_refl X.μ _

end Process

namespace TypedTree.IsRegular
variable (h : D.IsRegular l) (E : Expanding B)

include h E in
theorem choose_chart (S : Set V) [Fintype S] :
    ∃ r, Nonempty (Reduced (covMat (D.covariance l) S) r) := by
  apply Reduced.exists_chart
  have e : D.covariance l = D.kernel (h.2.data.boundary E) := h.2.data.kernel_eq E
  rw [e]
  exact D.kernel_psd _ (fun i : S => i.val)

def dim (S : Set V) (f : S.Finite) : ℕ := by
  letI := f.fintype
  exact (h.choose_chart E S).choose

def chart (S : Set V) (f : S.Finite) :
    letI := f.fintype
    Reduced (covMat (D.covariance l) S) (h.dim E S f) := by
  letI := f.fintype
  exact (h.choose_chart E S).choose_spec.some

def ranks : Statistic V := fun S => h.dim E S.val S.property

def readLaw (μ : Measure (V → ℝ)) (S : Set V) (f : S.Finite) : Measure (Vec (h.dim E S f)) := by
  letI := f.fintype
  exact (law μ S).map (h.chart E S f).P.mulVec

instance read_prob (μ : Measure (V → ℝ)) [IsProbabilityMeasure μ] (S : Set V) (f : S.Finite) :
    IsProbabilityMeasure (h.readLaw E μ S f) := by
  letI := f.fintype
  exact Measure.isProbabilityMeasure_map (continuous_applyMatrix _).measurable.aemeasurable

def quadratic (μ : Measure (V → ℝ)) : Statistic V :=
  fun S => moment (h.readLaw E μ S.val S.property)

def entropies (μ : Measure (V → ℝ)) : Statistic V :=
  fun S => entropy (h.readLaw E μ S.val S.property)

end TypedTree.IsRegular
end GaussianWave

end

/-!
# Rank cancellation, quadratic cancellation and the signed entropy gap

First apply the scale identity to the wave itself, whose whitened moment
is the rank. Then apply it to a general finite-cost solution. Finally
heat once and remove the added second moment. This last step removes
the entropy hypothesis entirely from quadratic cancellation.
-/

noncomputable section
namespace GaussianWave.Process
open Region MeasureTheory
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l c : ℝ} {C : Boundary B l} (X Y : Process D) (E : Expanding B)

open ProbabilityTheory Matrix
variable (h : D.IsRegular l) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)

include N G in
theorem read_wave (S : Set V) (f : S.Finite) : Spherical (h.readLaw E Y.μ S f) 1 := by
  letI := f.fintype
  haveI : IsGaussian (law Y.μ S) := Y.gaussian_restriction G _
  exact (h.chart E S f).spherical (Y.region_moments E h N S)

include N G in
theorem wave_trace : h.quadratic E Y.μ = h.ranks E := by
  funext S
  change moment (h.readLaw E Y.μ _ _) = _
  simpa only [moment,mul_one,NNReal.coe_one] using (Y.read_wave E h N G _ S.property).matched.trace

include N G in
theorem scale_relation (M : X.SolutionL2 l) (H : X.LocalFinite Y) (f : X.FiniteStars (E.frames l))
    (k : ℕ) :
    (3/2 : ℝ) * D.L E k (h.quadratic E X.μ) = Real.log 2 * D.L E k (h.ranks E) := by
  have v : costField (X.dilate 2).μ Y.μ - costField X.μ Y.μ =
      (3/2 : ℝ) • h.quadratic E X.μ - Real.log 2 • h.ranks E := by
    funext S
    letI := S.property.fintype
    have g : GaussianRef Y.μ (D.covariance l) :=
      Y.gaussian_ref N G (Y.square E (h.star_kernel E) N)
    have a := (shift_eq (h.chart E S.val S.property) M.square g
      (X.finite_restriction Y H S.property) (c := 2) (by norm_num)).2
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2),show (2^2-1:ℝ)=3 by norm_num] at a
    rw [mul_comm _ (Real.log 2)] at a
    exact a
  have e := congrArg (D.L E k) v
  rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    contrast_cost,contrast_cost,X.level_scale Y E h N G M H f (by norm_num),
    sub_self,eq_comm,sub_eq_zero] at e
  exact e

include N G in
theorem rank_balance (k : ℕ) : D.L E k (h.ranks E) = 0 := by
  have a := Y.scale_relation Y E h N G (N.solution E h) Y.local_refl
    (Y.wave_finite E (E.frames l) (h.star_kernel E) N G) k
  rw [Y.wave_trace E h N G,← sub_eq_zero,← sub_mul] at a
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  exact (mul_eq_zero.mp a).resolve_left (by linarith)

include N G in
theorem quadratic_finite (M : X.SolutionL2 l) (H : X.LocalFinite Y)
    (f : X.FiniteStars (E.frames l)) (k : ℕ) :
    D.L E k (h.quadratic E X.μ) = 0 := by
  have a := X.scale_relation Y E h N G M H f k
  rw [Y.rank_balance E h N G,mul_zero] at a
  exact (mul_eq_zero.mp a).resolve_left (by norm_num)

include N G in
theorem warm_trace (M : X.SolutionL2 l) :
    h.quadratic E (X.warm Y 1).μ =
      (1/2 : ℝ) • (h.quadratic E X.μ + h.ranks E) := by
  funext S
  letI := S.property.fintype
  let R := h.chart E S.val S.property
  let μ := law X.μ S.val
  let ν := law Y.μ S.val
  have m := (continuous_applyMatrix R.P).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) m.aemeasurable
  have n : Spherical (ν.map R.P.mulVec) 1 := Y.read_wave E h N G _ _
  have x : SecondMoment (μ.map R.P.mulVec) := R.projected_second (region_second M.square S.val)
  have e : law (X.warm Y 1).μ S.val = (μ.prod ν).map (mixFields 1) := X.restrict_mix Y _ _
  change moment ((law (X.warm Y 1).μ S.val).map R.P.mulVec) =
    1/2 * (moment (μ.map R.P.mulVec) + h.dim E S.val S.property)
  rw [e,R.mix_map,moment_scale,x.heat_moment n zero_lt_one,inv_pow,Real.sq_sqrt (by norm_num)]
  ring

include N G in
theorem quadratic_balance (M : X.SolutionL2 l) (k : ℕ) :
    D.L E k (h.quadratic E X.μ) = 0 := by
  have m := X.heat_solution Y M (N.solution E h) 1
  have f := ((lemma_5_3 E h (E.frames l) M N G).2.2.1 1 zero_lt_one).1
  have a := (X.warm Y 1).quadratic_finite Y E h N G m
    (X.warm_finite_solution Y E h N G M zero_lt_one) f k
  rw [X.warm_trace Y E h N G M,map_smul,map_add,smul_eq_mul,Y.rank_balance E h N G] at a
  linarith

include N G in
theorem signed_entropy (M : X.SolutionL2 l) (H : X.LocalFinite Y) (k : ℕ) :
    (X.levels Y E).value k = D.L E k (h.entropies E Y.μ) - D.L E k (h.entropies E X.μ) := by
  have a : costField X.μ Y.μ = h.entropies E Y.μ - h.entropies E X.μ +
      (2:ℝ)⁻¹ • (h.quadratic E X.μ - h.ranks E) := by
    funext S
    letI := S.property.fintype
    haveI : IsGaussian (law Y.μ S.val) := Y.gaussian_restriction G _
    have e := (h.chart E S.val S.property).cross_entropy (region_second M.square S.val)
      (Y.region_moments E h N S.val) (X.finite_restriction Y H S.property)
    rw [div_eq_inv_mul] at e
    exact e
  rw [← contrast_cost,a,map_add,map_sub,map_smul,map_sub,X.quadratic_balance Y E h N G M,
    Y.rank_balance E h N G,sub_self,smul_zero,add_zero]

end GaussianWave.Process

end

/-!
# Ward identity and strict positivity at every height

The noise covariance is the actual finite restriction of η Im G.
All operators here use the resolvent on the infinite cover.
-/

noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set
open scoped ComplexConjugate Classical InnerProductSpace
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} (D : TypedTree B V)
  {w : ℂ} {l t : ℝ}

theorem ward_pair (hw : 0 < w.im) (x y : V) :
    (D.column univ w x y).im = w.im * (⟪D.column univ w x, D.column univ w y⟫_ℂ).re := by
  let u := D.column univ w x
  let v := D.column univ w y
  have a := D.outside_spectrum univ hw
  have e := congrArg (fun z => ⟪u,z⟫_ℂ) (D.solve univ a y)
  have f := congrArg (fun z => ⟪z,v⟫_ℂ) (D.solve univ a x)
  change ⟪u, D.adjacency univ v - w • v⟫_ℂ = ⟪u, lp.single 2 y 1⟫_ℂ at e
  change ⟪D.adjacency univ u - w • u,v⟫_ℂ = ⟪lp.single 2 x 1,v⟫_ℂ at f
  rw [inner_sub_right,inner_smul_right,lp.inner_single_right] at e
  rw [inner_sub_left,inner_smul_left,lp.inner_single_left] at f
  have p : ⟪D.adjacency univ u,v⟫_ℂ = ⟪u,D.adjacency univ v⟫_ℂ := D.symmetric univ u v
  have q : v x = u y := ((D.columns hw).full y).symmetric ((D.columns hw).full x)
  change _ = 1 * conj (u y) at e
  change _ = v x * conj (1:ℂ) at f
  rw [p,q,map_one,mul_one] at f
  rw [one_mul] at e
  have r := congrArg Complex.im e
  have s := congrArg Complex.im f
  simp only [Complex.sub_im,Complex.mul_im,Complex.conj_re,Complex.conj_im] at r s
  change (u y).im = w.im * (⟪u,v⟫_ℂ).re
  linarith

theorem columns_independent (hw : 0 < w.im) (S : Set V) [Fintype S]
    (c : S → ℝ) (h : (∑ i : S, (c i:ℂ) • D.column univ w i) = 0) : c = 0 := by
  have a := D.outside_spectrum univ hw
  have p : (∑ i : S, (c i:ℂ) • unitVector i.val) = 0 := by
    simp_rw [← D.solve univ a,smul_sub,← map_smul,smul_comm _ w]
    rw [Finset.sum_sub_distrib,← map_sum,← Finset.smul_sum,h,map_zero,smul_zero,sub_zero]
  funext j
  have u := congrArg (fun z : Waves V => z j) p
  simpa [lp.coeFn_sum,Finset.sum_apply,unitVector_apply,Subtype.val_inj] using u

namespace IsRegular
variable {D} (h : D.IsRegular l)

theorem imaginary_positive (ht : 0 < t) (S : Set V) [Fintype S] :
    (h.2.data.imaginary S t).PosDef := by
  let w := spectralPoint l t
  have hw : 0 < w.im := by simpa [w] using ht
  let u := fun i : S => D.column univ w i
  constructor
  · ext i j
    change (u j i).im = (u i j).im
    exact congrArg Complex.im (((D.columns hw).full j).symmetric ((D.columns hw).full i))
  · intro c hc
    let v := ∑ i : S, (c i:ℂ) • u i
    have hv : v ≠ 0 := fun e => hc (D.columns_independent hw S c e)
    have p : 0 < w.im * (⟪v,v⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change 0 < w.im * ((‖v‖:ℂ)^2).re
      simpa only [← Complex.ofReal_pow,Complex.ofReal_re] using mul_pos hw (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
    have r : ∀ i j : S, (h.2.data.imaginary S t) i j =
        w.im * (⟪u i,u j⟫_ℂ).re := fun i j => D.ward_pair hw i j
    rw [star_trivial]
    simp only [v,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at p
    simp only [dotProduct,mulVec,r]
    simp only [Finset.mul_sum] at p ⊢
    rw [Finset.sum_comm] at p
    convert p using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem noise_positive (ht : 0 < t) (S : Set V) [Fintype S] :
    (h.2.data.noise S t).PosDef := (h.imaginary_positive ht S).smul ht

end IsRegular
end GaussianWave.TypedTree

end

/-!
# Euclidean entropy in the coordinates of the regularized resolvent

Choose a full-column covariance factor A and a left inverse P. The
positive square root of H = Aᵀ M⁻¹ A gives a square change of variables
on P-labels. We exhibit the orthonormal frame that identifies these
coordinates with M⁻¹ᐟ² times the original labels.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Region
open scoped MatrixOrder

namespace Reduced
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} {K : Matrix ι ι ℝ}
    (R : Reduced K r) (M : Matrix ι ι ℝ)

def compressed := R.Aᵀ * M⁻¹ * R.A
def chartRoot := CFC.sqrt (R.compressed M)
def orthogonal := (CFC.sqrt M)⁻¹ * R.A * (R.chartRoot M)⁻¹

theorem compress_pos (m : M.PosDef) : (R.compressed M).PosDef := by
  have s : Function.Injective R.A.mulVec := by
    intro x y e
    have w := congrArg R.P.mulVec e
    rwa [mulVec_mulVec,mulVec_mulVec,R.left,one_mulVec,one_mulVec] at w
  simpa only [conjTranspose_eq_transpose_of_trivial] using m.inv.conjTranspose_mul_mul_same s

theorem root_unit (m : M.PosDef) : IsUnit (R.chartRoot M).det :=
  (isUnit_iff_isUnit_det _).mp (R.compress_pos M m).posDef_sqrt.isUnit

theorem orthonormal (m : M.PosDef) : (R.orthogonal M)ᵀ * R.orthogonal M = 1 := by
  have a : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using m.posDef_sqrt.isHermitian.eq
  have b : (R.chartRoot M)ᵀ = R.chartRoot M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (R.compress_pos M m).posDef_sqrt.isHermitian.eq
  have z : R.chartRoot M * R.chartRoot M = R.compressed M :=
    CFC.sqrt_mul_sqrt_self _ (R.compress_pos M m).posSemidef.nonneg
  have e : ((CFC.sqrt M)⁻¹ * R.A)ᵀ * ((CFC.sqrt M)⁻¹ * R.A) = R.compressed M := by
    rw [transpose_mul,transpose_nonsing_inv,a,← Matrix.mul_assoc,Matrix.mul_assoc R.Aᵀ,
      ← Matrix.mul_inv_rev,CFC.sqrt_mul_sqrt_self _ m.posSemidef.nonneg]
    rfl
  rw [orthogonal,transpose_mul,transpose_nonsing_inv,b,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (R.chartRoot M)⁻¹,e,← z,mul_nonsing_inv_cancel_right _ _ (R.root_unit M m),
    nonsing_inv_mul _ (R.root_unit M m)]

theorem decode (m : M.PosDef) {x : ι → ℝ} (sx : R.A *ᵥ R.P *ᵥ x = x) :
    R.orthogonal M *ᵥ (R.chartRoot M *ᵥ R.P *ᵥ x) = (CFC.sqrt M)⁻¹ *ᵥ x := by
  rw [orthogonal,mulVec_mulVec,nonsing_inv_mul_cancel_right _ _ (R.root_unit M m),
    ← mulVec_mulVec,sx]

theorem euclidean_coordinates (m : M.PosDef) {μ : Measure (ι → ℝ)} (s : R.Supported μ) :
    (μ.map R.P.mulVec).map (R.chartRoot M).mulVec =
      (μ.map ((CFC.sqrt M)⁻¹).mulVec).map (R.orthogonal M)ᵀ.mulVec := by
  rw [Measure.map_map (continuous_applyMatrix _).measurable (continuous_applyMatrix _).measurable,
    Measure.map_map (continuous_applyMatrix _).measurable (continuous_applyMatrix _).measurable]
  apply Measure.map_congr
  filter_upwards [s] with x hx
  simp only [Function.comp_apply]
  rw [← R.decode M m hx,mulVec_mulVec _ _ (R.orthogonal M),R.orthonormal M m,one_mulVec]

theorem volume_change (m : M.PosDef) {μ : Measure (Vec r)} [IsProbabilityMeasure μ]
    (f : FiniteEntropy μ) :
    FiniteEntropy (μ.map (R.chartRoot M).mulVec) ∧
      entropy (μ.map (R.chartRoot M).mulVec) =
      entropy μ + Real.log (R.compressed M).det / 2 := by
  simpa only [chartRoot,sqrt_det_log (R.compress_pos M m)] using f.matrix (R.root_unit M m)

end Reduced

namespace TypedTree.IsRegular
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
    {D : TypedTree B V} {l t : ℝ} (h : D.IsRegular l) (E : Expanding B)
    (μ : Measure (V → ℝ))

def compressionTerm (t : ℝ) : Statistic V := by
  classical
  intro S
  letI := S.property.fintype
  exact Real.log ((h.chart E S.val S.property).compressed (h.2.data.noise S.val t)).det

def etaLaw (t : ℝ) (S : Set V) (f : S.Finite) : Measure (Vec (h.dim E S f)) := by
  classical
  letI := f.fintype
  exact (h.readLaw E μ S f).map ((h.chart E S f).chartRoot (h.2.data.noise S t)).mulVec

def etaEntropy (t : ℝ) : Statistic V :=
  fun S => entropy (h.etaLaw E μ t S.val S.property)

def deltaEta (k : ℕ) (t : ℝ) := D.L E k (h.etaEntropy E μ t)

variable [IsProbabilityMeasure μ]

def FiniteOnRegions : Prop := ∀ (S : Set V) (f : S.Finite), FiniteEntropy (h.readLaw E μ S f)

theorem change_volume (f : h.FiniteOnRegions E μ) (ht : 0 < t) :
    h.etaEntropy E μ t = h.entropies E μ + (2:ℝ)⁻¹ • h.compressionTerm E t := by
  classical
  funext S
  letI := S.property.fintype
  have a := ((h.chart E S.val S.property).volume_change _ (h.noise_positive ht S.val)
    (f S.val S.property)).2
  rw [div_eq_inv_mul] at a
  exact a

end TypedTree.IsRegular
end GaussianWave

end

/-!
# Limit of the actual finite-height wave contrast

This uses compressed resolvent determinants at positive heights, with
the singular power removed before the limit. The result also gives a
comparison for competitors with no moment matching.
-/

noncomputable section
namespace GaussianWave.Process
open Matrix MeasureTheory ProbabilityTheory Region Filter Topology
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l : ℝ} (X Y : Process D) (E : Expanding B)
  (h : D.IsRegular l) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)

include N G in
theorem finite_regions (M : X.SolutionL2 l) (H : X.LocalFinite Y) :
    h.FiniteOnRegions E X.μ := by
  intro S f
  letI := f.fintype
  haveI : IsGaussian (law Y.μ S) := Y.gaussian_restriction G _
  let R := h.chart E S f
  have a := Y.region_moments E h N S
  have b : FiniteCost (law X.μ S) (law Y.μ S) := X.finite_restriction Y H f
  exact (R.finite_iff (region_second M.square S) a (b.ac.ae_le (R.supported a))).mp b

include N G in
theorem wave_entropy_zero (k : ℕ) : D.L E k (h.entropies E Y.μ) = 0 := by
  have a : h.entropies E Y.μ = (normalH 1 1) • h.ranks E := by
    funext S
    change entropy (h.readLaw E Y.μ S.val S.property) = normalH 1 1 * (h.dim E S.val S.property : ℝ)
    rw [(Y.read_wave E h N G _ _).entropy_eq zero_lt_one,NNReal.coe_one]
    simp only [normalH,Nat.cast_one]
    ring
  rw [a,map_smul,Y.rank_balance E h N G,smul_zero]

include N G in
theorem compression_contrast (k : ℕ) :
    Tendsto (fun t => D.L E k (h.compressionTerm E t)) (𝓝[>] 0) (𝓝 0) := by
  classical
  let F := fun t => h.compressionTerm E t + Real.log t • h.ranks E
  have a (S I : Set V) (f : S.Finite) (g : I.Finite) (P : D.Patch S I) :
      Tendsto (fun t => F t ⟨S,f⟩) (𝓝[>] 0) (𝓝 ((0 : Statistic V) ⟨S,f⟩)) := by
    letI := f.fintype
    letI := g.fintype
    change Tendsto (fun t => h.compressionTerm E t ⟨S,f⟩ + Real.log t * (h.dim E S f : ℝ)) _ (𝓝 0)
    simp_rw [mul_comm (Real.log _)]
    exact h.2.data.logdet_limit E P (h.chart E S f)
  have e := D.L_tendsto E (f := F) (g := 0) (p := 𝓝[>] 0) k
    (fun x => a _ _ _ (D.ball_finite x k) (D.ball_patch E x k))
    (fun x y u => by
      cases k with
      | zero => exact a _ _ _ Set.finite_empty (D.edge_patch E u)
      | succ j => exact a _ _ _ (D.lens_finite x y j) (D.lens_patch E u j))
  simpa only [F,map_add,map_smul,Y.rank_balance E h N G,smul_zero,add_zero,map_zero] using e

include N G in
theorem wave_entropy_limit (k : ℕ) :
    Tendsto (h.deltaEta E Y.μ k) (𝓝[>] 0) (𝓝 0) := by
  have e := (Y.compression_contrast E h N G k).const_mul (2:ℝ)⁻¹
  rw [mul_zero] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [TypedTree.IsRegular.deltaEta,h.change_volume E _ (fun S f =>
    (Y.read_wave E h N G S f).finite_entropy) ht,map_add,map_smul,Y.wave_entropy_zero E h N G,
    zero_add,smul_eq_mul]

include N G in
theorem entropy_at_height (M : X.SolutionL2 l) (H : X.LocalFinite Y)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (X.levels Y E).value k = h.deltaEta E Y.μ k t - h.deltaEta E X.μ k t := by
  rw [X.signed_entropy Y E h N G M H,TypedTree.IsRegular.deltaEta,TypedTree.IsRegular.deltaEta,
    h.change_volume E _ (fun S f => (Y.read_wave E h N G S f).finite_entropy) ht,
    h.change_volume E _ (X.finite_regions Y E h N G M H) ht,map_add,map_add,add_sub_add_right_eq_sub]

include N G in
theorem solution_entropy_limit (M : X.SolutionL2 l) (H : X.LocalFinite Y) (k : ℕ) :
    Tendsto (h.deltaEta E X.μ k) (𝓝[>] 0) (𝓝 (-(X.levels Y E).value k)) := by
  have a := (Y.wave_entropy_limit E h N G k).sub_const ((X.levels Y E).value k)
  rw [zero_sub] at a
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [X.entropy_at_height Y E h N G M H k ht,sub_sub_cancel]

/-- The lower bound need only hold to vanishing accuracy along a sequence of heights. -/
def LowerAt (Y : Process D) (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ -ε ≤ h.deltaEta E Y.μ k t

include N G in
theorem level_nonpos (M : X.SolutionL2 l) (H : X.LocalFinite Y)
    (k : ℕ) (a : X.LowerAt E h k) : (X.levels Y E).value k ≤ 0 := by
  by_contra! q
  have b := (X.solution_entropy_limit Y E h N G M H k).eventually
    (gt_mem_nhds (show -(X.levels Y E).value k < -((X.levels Y E).value k / 2) by linarith))
  obtain ⟨δ,d,p⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp b
  change 0 < δ at d
  obtain ⟨t,ht,r,s⟩ := a _ (lt_min d (half_pos q))
  obtain ⟨u,v⟩ := lt_min_iff.mp r
  have w : h.deltaEta E X.μ k t < -((X.levels Y E).value k / 2) := p ⟨ht,u⟩
  linarith [min_le_right δ ((X.levels Y E).value k / 2)]

def LowerAfterWarming : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ n, ∃ k ≥ n, (X.warm Y t).LowerAt E h k

include N G in
theorem lower_after (M : X.SolutionL2 l) (A : X.LowerAfterWarming Y E h) :
    ∃ t : ℝ, 0 < t ∧ ∀ n, ∃ k ≥ n, ((X.warm Y t).levels Y E).value k ≤ 0 := by
  obtain ⟨t,ht,a⟩ := A
  refine ⟨t,ht,fun n => ?_⟩
  obtain ⟨k,d,p⟩ := a n
  exact ⟨k,d,(X.warm Y t).level_nonpos Y E h N G (X.heat_solution Y M (N.solution E h) t)
    (X.warm_finite_solution Y E h N G M ht) k p⟩

include N G in
theorem matched_at_heights (M : X.Eigen (D.covariance l))
    (A : X.LowerAfterWarming Y E h) : X.μ = Y.μ := by
  obtain ⟨t,ht,a⟩ := X.lower_after Y E h N G (M.solution E h) A
  exact X.identify_smoothed Y E h M N G ht a

include N G in
theorem centered_at_heights (M : X.CenteredSolution l) (ne : l ∉ E.excluded)
    (A : X.LowerAfterWarming Y E h) :
    X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ := by
  obtain ⟨t,ht,a⟩ := X.lower_after Y E h N G M.toL2 A
  exact X.identify_centered Y E h N G M ne ht a

end GaussianWave.Process

end
