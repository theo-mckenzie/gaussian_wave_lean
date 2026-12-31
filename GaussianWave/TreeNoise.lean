import GaussianWave.CavityDeterminants

/-!
# Positive-height noise is strictly positive and admits overlap regression
-/

noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (l : ℝ) {η : ℝ} {x y u v : V}
open scoped ComplexConjugate InnerProductSpace
open Region SimpleGraph SimpleGraph.Walk

theorem im_strict (ht : 0 < η) : StrictKernel (D.imEntry l η) := by
  intro S _
  let w := spectralPoint l η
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
    have r : ∀ i j : S, (covMat (D.imEntry l η) S) i j =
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

theorem noise_strict (a : 0 < η) : StrictKernel (D.noiseK l η) := by
  intro S _
  exact (D.im_strict l a S).smul a

theorem im_predict (a : 0 < η) {w : V} (vw : D.graph.Adj v w) (vu : D.graph.Adj v u)
    (ne : w ≠ u) : ∃ r s : ℝ, ∀ z, (z = v ∨ D.path v z = cons vu (D.path u z)) →
      D.imEntry l η z w = r * D.imEntry l η z u + s * D.imEntry l η z v := by
  obtain ⟨r,s,hc⟩ := two_real_coefficients (D.cav_pos l a u v) (D.cav l η v w)
  refine ⟨r,s,fun z hz => ?_⟩
  have next : D.path w z = cons vw.symm (D.path v z) := by
    rcases D.path_step vw (z := z) with e|e
    · rcases hz with rfl|h
      · have b := congrArg Walk.length e
        simp [D.path_self] at b
      exact (ne (cons.inj (e.symm.trans h)).1).elim
    · exact e
  have q := D.columns (w := spectralPoint l η) (by simpa [spectralPoint] using a)
  unfold imEntry
  rw [q.along vw next]
  apply regression_im hc
  rcases hz with rfl|h
  · exact Or.inr ((q.cut u z vu.symm).diagonal vu.symm (q.full z)).symm
  · left
    rw [q.along vu.symm h]
    unfold cav
    ring

theorem noise_predicts (a : 0 < η) {A R : Set V} (p : D.Covered A R) :
    Predicts (D.noiseK l η) A R := by
  apply Predicts.scale (K := D.imEntry l η)
  intro w
  by_cases h : w.val ∈ A
  · exact ⟨⟨w, h, w.property⟩,⟨w, h, w.property⟩,1,0,fun z _ => by simp⟩
  obtain ⟨v,hv,u,hu,vw,vu,ne,hz⟩ := p w ⟨w.property,h⟩
  obtain ⟨b,c,r⟩ := D.im_predict l a vw vu ne
  exact ⟨⟨u,hu⟩,⟨v,hv⟩,b,c,fun z h => r z (hz z h)⟩

end GaussianWave.TypedTree

end

/-!
# Radius independence of the averaged contrast for overlap-additive data
-/

noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (l : ℝ) {η : ℝ} {x y u v : V}

def RespectsCuts (F : Set V → ℝ) : Prop :=
  ∀ {A R : Set V}, A.Finite → R.Finite → D.Covered A R →
    F (A ∪ R) + F (A ∩ R) = F A + F R

def BallInvariant (F : Set V → ℝ) : Prop :=
  ∀ k, ∀ {x y}, D.ty x = D.ty y → F (D.ball x k) = F (D.ball y k)

variable {F : Set V → ℝ} (E : Expanding B)

theorem fan_additive (p : D.RespectsCuts F) (x : V) (k : ℕ) :
    F (D.ball x (k+1)) +
      (∑ i, (F (D.lens x (D.nbr x i) (k+1)) - F (D.ball x (k+1)))) =
        F (D.ball x (k+2)) := by
  suffices q : ∀ J : Finset (Fin (B.deg (D.ty x))), F (D.ball x (k+1)) +
      (∑ i ∈ J, (F (D.lens x (D.nbr x i) (k+1)) - F (D.ball x (k+1)))) =
        F (D.fan x (k+1) J) by simpa only [D.fan_univ] using q Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty => simp [fan]
  | @insert i J hi ih =>
    have q := p (D.fan_finite x (k+1) J) (D.lens_finite x (D.nbr x i) (k+1))
      (D.fan_covered x k J i hi)
    rw [D.fan_overlap x (k+1) J i hi] at q
    rw [Finset.sum_insert hi, D.fan_insert]
    linarith

theorem step_additive (p : D.RespectsCuts F) (x : V) (k : ℕ) :
    (F (D.ball x (k+2)) - (∑ i, F (D.lens x (D.nbr x i) (k+1))) / 2) -
      (F (D.ball x (k+1)) - (∑ i, F (D.lens x (D.nbr x i) k)) / 2) =
      (∑ i, (F (D.ball (D.nbr x i) (k+1)) - F (D.ball x (k+1)))) / 2 := by
  rw [← D.fan_additive p,Finset.sum_div,Finset.sum_div,Finset.sum_div]
  rw [add_sub_assoc,show ∀ u v w : ℝ, u + v - (u - w) = v + w by intros; ring,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have q := p (D.ball_finite x (k+1)) (D.ball_finite (D.nbr x i) (k+1))
    (D.lens_covered (D.nbr_adj x i) k)
  rw [D.lens_overlap (D.nbr_adj x i)] at q
  unfold lens at *
  linarith

theorem constant_L (p : D.RespectsCuts F) (h : D.BallInvariant F) (k : ℕ) :
    D.L E k (fun S => F S.val) = D.L E 0 (fun S => F S.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Eq.trans ?_ ih
    apply sub_eq_zero.mp
    rw [D.L_nbr,D.L_nbr,← Finset.sum_sub_distrib]
    simp only [← mul_sub,D.step_additive p]
    simp only [Finset.sum_sub_distrib,← mul_div_assoc,← Finset.sum_div,mul_sub]
    have r := D.incident_flip E (fun x _ => F (D.ball x (k+1))) (fun _ _ i _ => h _ i)
    exact div_eq_zero_iff.mpr (.inl (sub_eq_zero.mpr r))

def ballEquiv (e : D.graph ≃g D.graph) (x : V) (k : ℕ) : D.ball x k ≃ D.ball (e x) k :=
  Equiv.subtypeEquiv e.toEquiv (fun z => by
    change D.depth x z ≤ k ↔ D.depth (e x) (e z) ≤ k
    rw [D.depth_map e])

theorem size_constant (k : ℕ) : D.L E k (fun S => S.val.ncard) = 1 := by
  let n (A : Set V) := (A.ncard : ℝ)
  have p : D.RespectsCuts n := by
    intro A R a r _
    unfold n
    exact_mod_cast Set.ncard_union_add_ncard_inter A R a r
  have b : D.BallInvariant n := by
    intro k x y h
    obtain ⟨e,_,he⟩ := D.move_star h (x := x) (y := y) rfl
    have r : e x = y := he none
    subst y
    exact congrArg Nat.cast (Nat.card_congr (D.ballEquiv e x k))
  have s (x : V) : (D.ball x 1).ncard = B.deg (D.ty x) + 1 := by
    have z : x ∉ range (D.nbr x) := by
      rintro ⟨i,hi⟩
      exact (D.nbr_adj x i).ne hi.symm
    rw [D.ball_succ x 0]
    have e : (⋃ i, {D.nbr x i}) = range (D.nbr x) := by ext y; simp [eq_comm]
    simp only [ball_zero,e]
    rw [ncard_insert_of_notMem z,ncard_range_of_injective (D.nbr_inj x),Nat.card_fin]
  have t (x : V) (i) : (D.lens x (D.nbr x i) 0).ncard = 2 := by
    simpa [lens] using Set.ncard_pair (D.nbr_adj x i).ne.symm
  change D.L E k (fun S => n S.val) = _
  rw [D.constant_L E p b,D.L_nbr,← B.normalized]
  apply Finset.sum_congr rfl
  intro i _
  simp only [n,s,t,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

end GaussianWave.TypedTree

end

/-!
# Finite-height determinant formula on all radii
-/

noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (l : ℝ) {η : ℝ} {x y u v : V}
open Region
variable (E : Expanding B)

theorem noise_map (a : 0 < η) (e : D.graph ≃g D.graph) (x y : V) :
    D.noiseK l η (e x) (e y) = D.noiseK l η x y := by
  have q := D.columns (w := spectralPoint l η) (by simpa [spectralPoint] using a)
  have r := ((q.full (e x)).pull e).symmetric (q.full y)
  exact congrArg (fun z : ℂ => η * z.im) (r.trans ((q.full y).symmetric (q.full x)))

theorem log_invariant (a : 0 < η) : D.BallInvariant (logBlock (D.noiseK l η)) := by
  intro k x y h
  obtain ⟨e,_,he⟩ := D.move_star h (x := x) (y := y) rfl
  have r : e x = y := he none
  subst y
  letI := (D.ball_finite x k).fintype
  letI := (D.ball_finite (e x) k).fintype
  rw [logBlock_eq,logBlock_eq,← det_submatrix_equiv_self (D.ballEquiv e x k)]
  congr 2
  ext i j
  exact (D.noise_map l a e i j).symm

theorem noise_determinant (a : 0 < η) (k : ℕ) :
    D.L E k (D.noiseLog l η) = D.logPotential E l η := by
  have p : D.RespectsCuts (logBlock (D.noiseK l η)) :=
    fun u v h => det_predict (D.noise_strict l a) u v (D.noise_predicts l a h)
  have q : (fun S : {S : Set V // S.Finite} => logBlock (D.noiseK l η) S.val) =
      D.noiseLog l η := by
    funext S
    rw [logBlock,dif_pos S.property]
    rfl
  rw [← q,D.constant_L E p (D.log_invariant l a),q,D.L_noise_zero l E a]

end GaussianWave.TypedTree

end

/-!
# Entropy of the noise, from the finite graph to all tree radii

The parameter s is the variance multiplier. Substituting t² recovers
the manuscript's standard deviation convention.
-/

noncomputable section
namespace GaussianWave
open Region Filter Topology
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (E : Expanding B) (l : ℝ) {η s : ℝ}

namespace TypedTree

def noiseH (l η s : ℝ) : Statistic V := by
  intro S
  letI := S.property.fintype
  exact entropy (Ambient.gaussianLaw (covMat (D.noiseK l η) S.val) s)

theorem noiseH_eq (a : 0 < η) (b : 0 < s) :
    D.noiseH l η s = normalH 1 s • (fun S => (S.val.ncard : ℝ)) +
      (2:ℝ)⁻¹ • D.noiseLog l η := by
  funext S
  letI := S.property.fintype
  have r := (Ambient.gaussian_entropy (D.noise_strict l a S.val) b).2
  rw [noiseH,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,noiseLog,blockDet]
  rw [r,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,smul_eq_mul,smul_eq_mul]
  simp only [normalH,Nat.cast_one]
  ring

theorem tree_noise_entropy (a : 0 < η) (b : 0 < s) (k : ℕ) :
    D.L E k (D.noiseH l η s) = normalH 1 s + D.logPotential E l η / 2 := by
  rw [D.noiseH_eq l a b,map_add,map_smul,map_smul,D.noise_determinant l E a,D.size_constant,
    smul_eq_mul,smul_eq_mul,mul_one,div_eq_inv_mul]

end TypedTree

namespace Types.Parts
variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
include grow

theorem noise_entropy (a : 0 < η) (b : 0 < s) (k : ℕ) :
    Tendsto (fun n => (Z n).conditionalNoise l η s) atTop
      (𝓝 (D.L E k (D.noiseH l η s))) := by
  rw [D.tree_noise_entropy E l a b k]
  exact finite_noise_limit D E l Z grow a b

end Types.Parts
end GaussianWave

end
