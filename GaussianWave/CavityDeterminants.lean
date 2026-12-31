import GaussianWave.NoiseTrace
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The finite-height cavity quantities and their differentiability
-/

noncomputable section
namespace GaussianWave
open Set Filter Topology
open scoped Classical ComplexConjugate InnerProductSpace

theorem log_modulus {f : ℝ → ℂ} {z : ℂ} {t : ℝ} (h : HasDerivAt f z t) (a : f t ≠ 0) :
    HasDerivAt (fun u => Real.log ‖f u‖) (z / f t).re t := by
  have w := (h.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr a))).div_const 2
  simp only [Real.log_pow,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at w
  apply w.congr_deriv
  rw [real_inner_eq_re_inner ℂ,Complex.div_re,Complex.normSq_eq_norm_sq]
  change (2 * (z * conj (f t)).re / ‖f t‖^2 / 2) = _
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem height_derivative (l t : ℝ) : HasDerivAt (spectralPoint l) Complex.I t := by
  simpa only [Complex.ofReal_one,one_mul] using
    (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).const_add (l:ℂ))

namespace TypedTree
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (l : ℝ) {η : ℝ} {x y : V}

def coordinate (x : V) : Waves V →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f : Waves V => f x
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Waves V →ₗ[ℂ] ℂ)
    1 (fun f => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) _ _)

theorem column_diff (S : Set V) (a : 0 < η) (x y : V) :
    DifferentiableAt ℝ (fun t => D.column S (spectralPoint l t) x y) η := by
  have b : 0 < (spectralPoint l η).im := by simpa [spectralPoint] using a
  have q := spectrum.hasDerivAt_resolvent
    (show spectralPoint l η ∈ resolventSet ℂ (D.adjacency S) from spectrum.notMem_iff.mp (D.outside_spectrum S b))
  have e := (q.clm_apply (hasDerivAt_const (spectralPoint l η) (unitVector x))).neg
  have r := (coordinate y).hasFDerivAt.comp_hasDerivAt _ e
  exact (r.scomp η (height_derivative l η)).differentiableAt

def cav (l η : ℝ) (x y : V) := D.column (D.cone x y) (spectralPoint l η) y y
def speed (l η : ℝ) (x y : V) := deriv (fun u => D.cav l u x y) η
def bond (l η : ℝ) (x y : V) := 1 - D.cav l η x y * D.cav l η y x

theorem cav_deriv (a : 0 < η) (x y : V) :
    HasDerivAt (fun u => D.cav l u x y) (D.speed l η x y) η :=
  (D.column_diff l (D.cone x y) a y y).hasDerivAt

theorem full_pos (a : 0 < η) (x : V) : 0 < (D.fullG l η x).im :=
  D.diagonal_positive _ (by simpa [spectralPoint] using a) _

theorem cav_pos (a : 0 < η) (x y : V) : 0 < (D.cav l η x y).im :=
  D.diagonal_positive _ (by simpa [spectralPoint] using a) _

theorem cav_ne (a : 0 < η) (x y : V) : D.cav l η x y ≠ 0 :=
  fun e => (D.cav_pos l a x y).ne' (congrArg Complex.im e)

theorem full_ne (a : 0 < η) (x : V) : D.fullG l η x ≠ 0 :=
  fun e => (D.full_pos l a x).ne' (congrArg Complex.im e)

theorem bond_identity (a : 0 < η) (e : D.graph.Adj x y) :
    D.fullG l η x * D.bond l η x y = D.cav l η y x := by
  have q := D.columns (w := spectralPoint l η) (by simpa [spectralPoint] using a)
  have h := (q.cut y x e.symm).diagonal e.symm (q.full x)
  rw [q.adjacent e] at h
  change D.cav l η y x = D.fullG l η x + D.cav l η y x *
    (-D.cav l η x y * D.fullG l η x) at h
  rw [bond]
  linear_combination -h

theorem bond_ne (a : 0 < η) (e : D.graph.Adj x y) : D.bond l η x y ≠ 0 := by
  intro b
  have h := D.bond_identity l a e
  rw [b,mul_zero] at h
  exact D.cav_ne l a _ _ h.symm

end TypedTree
end GaussianWave

end

/-!
# Differentiating the logarithmic window uniformly on a compact interval
-/

noncomputable section
namespace GaussianWave
open Set Filter Topology
variable (l : ℝ) {η t : ℝ}

def rate (l η x : ℝ) := 2/η * (1 - window l η x)

theorem continuous_window (a : 0 < η) : Continuous (window l η) :=
  continuous_const.div (by fun_prop) (fun x => (show 0 < (x-l)^2+η^2 by positivity).ne')

theorem window_derivative (a : 0 < η) (x : ℝ) :
    HasDerivAt (fun t => logWindow l t x) (rate l η x) η := by
  have p := (hasDerivAt_id' η).pow 2
  have u : 0 < (x-l)^2+η^2 := by positivity
  have t := (p.div (p.const_add ((x-l)^2)) u.ne').log (window_pos l a x).ne'
  apply t.congr_deriv
  unfold rate window
  norm_num [Pi.pow_apply,Pi.div_apply]
  field_simp

theorem window_slope (a : 0 < η) (b : 0 < t) (d : t ≠ η) (x : ℝ) :
    ∃ z, |z - η| ≤ |t - η| ∧
      slope (fun y => logWindow l y x) η t = rate l z x := by
  have g (u v : ℝ) (p : 0 < u) (e : u < v) :
      ∃ z ∈ Ioo u v, rate l z x = slope (fun y => logWindow l y x) u v := by
    rw [slope_def_field]
    exact exists_hasDerivAt_eq_slope _ (fun y => rate l y x) e
      (fun w hw => (window_derivative l (p.trans_le hw.1) x).continuousAt.continuousWithinAt)
      (fun w hw => window_derivative l (p.trans hw.1) x)
  rcases d.lt_or_gt with e|e
  · obtain ⟨z,⟨p,q⟩,r⟩ := g _ _ b e
    rw [slope_comm]
    rw [abs_of_neg (sub_neg.mpr e)]
    exact ⟨z,by rw [abs_of_neg (sub_neg.mpr q)]; linarith,r.symm⟩
  · obtain ⟨z,⟨p,q⟩,r⟩ := g _ _ a e
    rw [abs_of_pos (sub_pos.mpr e)]
    exact ⟨z,by rw [abs_of_pos (sub_pos.mpr p)]; linarith,r.symm⟩

theorem rate_joint : ContinuousOn (fun z : ℝ × ℝ => rate l z.1 z.2)
    {z | 0 < z.1} := by
  intro z h
  change 0 < z.1 at h
  apply ContinuousAt.continuousWithinAt
  unfold rate window
  exact (continuousAt_const.div continuousAt_fst h.ne').mul (continuousAt_const.sub
    ((continuousAt_fst.pow 2).div (by fun_prop)
      (show (z.2-l)^2+z.1^2 ≠ 0 by positivity)))

theorem uniform_slope (a : 0 < η) {K : Set ℝ} (h : IsCompact K)
    {ε : ℝ} (u : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] η, 0 < t ∧ ∀ x ∈ K,
      |slope (fun y => logWindow l y x) η t - rate l η x| < ε := by
  have m := (isCompact_Icc (a := η/2) (b := η+η)).prod h
  have c := m.uniformContinuousOn_of_continuous
    ((rate_joint l).mono (fun z q => (half_pos a).trans_le q.1.1))
  obtain ⟨δ,d,b⟩ := Metric.uniformContinuousOn_iff.mp c ε u
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds η (lt_min d (half_pos a)))] with t e p
  rw [Metric.mem_ball,Real.dist_eq,lt_min_iff] at p
  have r := abs_lt.mp p.2
  have y : 0 < t := by linarith
  refine ⟨y,?_⟩
  intro x hx
  obtain ⟨z,g,v⟩ := window_slope l a y e x
  have q := abs_lt.mp (g.trans_lt p.2)
  rw [v,← Real.dist_eq]
  apply b (z,x) ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,hx⟩
    (η,x) ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,hx⟩
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨by rw [Real.dist_eq]; exact g.trans_lt p.1,by simpa using d⟩

end GaussianWave

end

/-!
# Derivative of the logarithmic spectral potential
-/

noncomputable section
namespace GaussianWave.TypedTree
open Filter Topology Set Counting
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (E : Expanding B) (l : ℝ) {η t : ℝ}

theorem spectral_one : D.spectralValue E (fun _ => 1) = 1 := by
  have h : cfc (fun _ : ℝ => 1) D.A = 1 := cfc_one ℝ D.A (D.self_adjoint _)
  rw [spectralValue,h]
  have e (x : V) : sourceForm x 1 = 1 := by
    change (unitVector x x).re = 1
    rw [unitVector_apply,if_pos rfl,Complex.one_re]
  simp_rw [e]
  exact Law.avg_const _ _

theorem spectral_sub (f g : ℝ → ℝ) (a : Continuous f) (b : Continuous g) :
    D.spectralValue E (fun x => f x - g x) = D.spectralValue E f - D.spectralValue E g := by
  unfold spectralValue
  rw [cfc_sub _ _ _ a.continuousOn b.continuousOn,← map_sub]
  simp only [map_sub,Pi.sub_def]

def logPotential (l η : ℝ) := D.spectralValue E (logWindow l η)
def averageIm (l η : ℝ) := ∑ i, B.w i * (D.fullG l η (D.root E i)).im

theorem value_rate (a : 0 < η) :
    D.spectralValue E (rate l η) = 2/η - 2 * D.averageIm E l η := by
  have h := continuous_window l a
  unfold rate
  rw [D.spectral_scale E _ _ (continuous_const.sub h),
    D.spectral_sub E _ _ continuous_const h,D.spectral_one,D.window_value E l a,averageIm]
  have e (j : I) : B.w j * (η * (D.fullG l η (D.root E j)).im) =
      η * (B.w j * (D.fullG l η (D.root E j)).im) := by ring
  simp_rw [e,← Finset.mul_sum]
  field_simp

theorem value_slope (a : 0 < η) (b : 0 < t) :
    D.spectralValue E (fun x => slope (fun y => logWindow l y x) η t) =
      slope (D.logPotential E l) η t := by
  have p := continuous_logWindow l a
  have q := continuous_logWindow l b
  simp only [slope_def_field,div_eq_inv_mul,logPotential]
  rw [D.spectral_scale E _ _ (q.sub p),D.spectral_sub E _ _ q p]

theorem logPotential_derivative (a : 0 < η) :
    HasDerivAt (D.logPotential E l) (2/η - 2 * D.averageIm E l η) η := by
  rw [← D.value_rate E l a,hasDerivAt_iff_tendsto_slope]
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [uniform_slope l a (show IsCompact D.interval from isCompact_Icc)
    (half_pos e)] with t b
  rw [Real.dist_eq,← D.value_slope E l a b.1]
  have m : Continuous (fun x => slope (fun y => logWindow l y x) η t) := by
    simp only [slope_def_field]
    exact ((continuous_logWindow l b.1).sub (continuous_logWindow l a)).div_const _
  have n : Continuous (rate l η) :=
    continuous_const.mul (continuous_const.sub (continuous_window l a))
  exact (D.spectral_near E m n (half_pos e).le (fun x r => (b.2 x r).le)).trans_lt (half_lt_self e)

theorem window_estimate (a : 0 < η) (x : ℝ) (h : x ∈ D.interval) :
    |logWindow l η x| ≤ (D.radius+|l|)^2 / η^2 := by
  have q : |x-l| ≤ D.radius+|l| := (abs_sub _ _).trans (add_le_add (abs_le.mpr h) le_rfl)
  have g : (x-l)^2 ≤ (D.radius+|l|)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [logWindow,abs_of_nonpos (Real.log_nonpos (window_pos _ a _).le (window_le _ a _)),
    ← Real.log_inv,window,inv_div]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  have r : 0 < η^2 := by positivity
  rw [div_sub_one r.ne',add_sub_cancel_right]
  exact div_le_div_of_nonneg_right g r.le

theorem logPotential_infty : Tendsto (D.logPotential E l) atTop (𝓝 0) := by
  have q := (tendsto_const_nhds (x := (D.radius+|l|)^2)).div_atTop
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) (α := ℝ))
  have z : D.spectralValue E (fun _ => 0) = 0 := by
    have g := D.spectral_scale E 0 (fun _ => 1) continuous_const
    simpa using g
  apply Metric.tendsto_nhds.mpr
  intro ε u
  filter_upwards [eventually_gt_atTop (0:ℝ),q.eventually (gt_mem_nhds u)] with η a b
  rw [Real.dist_eq,sub_zero]
  have g := D.spectral_near E (continuous_logWindow l a) (g := fun _ => 0) continuous_const
    (show 0 ≤ (D.radius+|l|)^2 / η^2 by positivity)
    (fun x h => by rw [sub_zero]; exact D.window_estimate l a x h)
  rw [z,sub_zero] at g
  exact g.trans_lt b

end GaussianWave.TypedTree

end

/-!
# Derivatives of the vertex and edge log terms
-/

noncomputable section
namespace GaussianWave.TypedTree
open Set Filter Topology
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (l : ℝ) {η : ℝ} {x y u v : V}

def den (l η : ℝ) (x : V) :=
  -spectralPoint l η - ∑ i, D.cav l η x (D.nbr x i)

def flux (l η : ℝ) (x y : V) := (D.fullG l η x * D.speed l η x y).re

theorem den_inv (a : 0 < η) (x : V) : (D.den l η x)⁻¹ = D.fullG l η x :=
  inv_eq_of_mul_eq_one_left
    ((D.columns (w := spectralPoint l η) (by simpa [spectralPoint] using a)).diagonal x)

theorem log_full (a : 0 < η) (x : V) :
    HasDerivAt (fun t => Real.log ‖D.fullG l t x‖)
      (-(D.fullG l η x).im + ∑ i, D.flux l η x (D.nbr x i)) η := by
  have h : D.den l η x ≠ 0 := fun e => D.full_ne l a x (by rw [← D.den_inv l a,e,inv_zero])
  have m := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i t => D.cav l t x (D.nbr x i)) (fun i _ => D.cav_deriv l a x (D.nbr x i))
  have d := (height_derivative l η).neg.sub m
  have e := (log_modulus d h).neg
  have g : (fun t => Real.log ‖D.fullG l t x‖) =ᶠ[𝓝 η] fun t => -Real.log ‖D.den l t x‖ := by
    filter_upwards [lt_mem_nhds a] with t p
    rw [← D.den_inv l p,norm_inv,Real.log_inv]
  apply (e.congr_of_eventuallyEq g).congr_deriv
  change -((-Complex.I - ∑ i, D.speed l η x (D.nbr x i)) / D.den l η x).re = _
  rw [div_eq_mul_inv,D.den_inv l a,sub_mul,neg_mul,Complex.sub_re,Complex.neg_re,
    Complex.I_mul_re,Finset.sum_mul,Complex.re_sum]
  unfold flux
  simp_rw [mul_comm (D.speed l η x _)]
  ring

theorem log_bond (a : 0 < η) (e : D.graph.Adj x y) :
    HasDerivAt (fun t => Real.log ‖D.bond l t x y‖)
      (-(D.flux l η x y + D.flux l η y x)) η := by
  have d := ((D.cav_deriv l a x y).mul (D.cav_deriv l a y x)).const_sub 1
  have b := D.bond_ne l a e
  apply (log_modulus d b).congr_deriv
  have f := D.bond_identity l a e
  have g : D.fullG l η y * D.bond l η x y = D.cav l η x y := by
    rw [bond,mul_comm (D.cav l η x y)]
    exact D.bond_identity l a e.symm
  unfold flux
  rw [← Complex.add_re,← Complex.neg_re]
  apply congrArg Complex.re
  apply (div_eq_iff b).mpr
  rw [← f,← g]
  ring

theorem flux_equal (a : 0 < η) (e : D.graph.Adj x y) (f : D.graph.Adj u v)
    (r : D.ty x = D.ty u) (t : D.ty y = D.ty v) :
    D.flux l η x y = D.flux l η u v := by
  have p : D.fullG l η x = D.fullG l η u :=
    (D.columns (w := spectralPoint l η) (by simpa [spectralPoint] using a)).diagonal_type r
  have q : (fun s => D.cav l s x y) =ᶠ[𝓝 η] fun s => D.cav l s u v := by
    filter_upwards [lt_mem_nhds a] with s h
    exact (D.columns (w := spectralPoint l s) (by simpa [spectralPoint] using h)).cavity_type e f r t
  rw [flux,flux,p,speed,speed,q.deriv_eq]

end GaussianWave.TypedTree

end

/-!
# Cancellation of the cavity derivatives

Opposite orientations have the same total weight. The derivative of
the bond term cancels the cavity derivatives of the full diagonal.
-/

noncomputable section
namespace GaussianWave.TypedTree
open Filter Topology
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (E : Expanding B) (l : ℝ) {η : ℝ}

def incident (f : V → V → ℝ) :=
  ∑ i, B.w i * ∑ j, f (D.root E i) (D.nbr (D.root E i) j)

def directed (f : V → V → ℝ) (i : I) (j : Fin (B.deg i)) :=
  f (D.root E i) (D.site (D.root_type E i) (some j))

theorem sum_slots_eq {i : I} {x : V} (e : D.ty x = i) (f : V → ℝ) :
    (∑ j, f (D.nbr x j)) = ∑ j, f (D.site e (some j)) := by
  subst i
  rfl

theorem incident_eq (f : V → V → ℝ) : D.incident E f = B.total (D.directed E f) := by
  unfold incident Types.total directed
  exact Finset.sum_congr rfl (fun i _ => congrArg (B.w i * ·)
    (D.sum_slots_eq (D.root_type E i) (f (D.root E i))))

theorem incident_flip (f : V → V → ℝ)
    (ty : ∀ {x y u v}, D.graph.Adj x y → D.graph.Adj u v →
      D.ty x = D.ty u → D.ty y = D.ty v → f x y = f u v) :
    D.incident E (fun x y => f y x) = D.incident E f := by
  have q : B.total (fun i j => D.directed E f i j - D.directed E (fun x y => f y x) i j) = 0 := by
    apply B.total_antisymm
    intro a i b j e g
    have p := (D.slots (D.root_type E a) i).property
    have r := (D.slots (D.root_type E b) j).property
    have h := (D.slot_type (D.root_type E a) i).trans (e.trans (D.root_type E b).symm)
    have k := (D.slot_type (D.root_type E b) j).trans (g.trans (D.root_type E a).symm)
    have u := ty p r.symm k.symm h
    have v := ty r p.symm h.symm k
    simp only [directed,site]
    linarith
  rw [incident_eq,incident_eq]
  unfold Types.total at *
  simp only [Finset.sum_sub_distrib,mul_sub,sub_eq_zero] at q
  exact q.symm

def greenPotential (l η : ℝ) :=
  2 * Real.log η + ∑ i, B.w i * (2 * Real.log ‖D.fullG l η (D.root E i)‖ +
    ∑ j, Real.log ‖D.bond l η (D.root E i) (D.nbr (D.root E i) j)‖)

theorem green_derivative (a : 0 < η) :
    HasDerivAt (D.greenPotential E l) (2/η - 2*D.averageIm E l η) η := by
  have b (x : V) := ((D.log_full l a x).const_mul 2).add
    (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun j t => Real.log ‖D.bond l t x (D.nbr x j)‖)
      (fun j _ => D.log_bond l a (D.nbr_adj x j)))
  have h := (((hasDerivAt_id' η).log a.ne').const_mul 2).add
    (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i t => B.w i * (2 * Real.log ‖D.fullG l t (D.root E i)‖ +
        ∑ j, Real.log ‖D.bond l t (D.root E i) (D.nbr (D.root E i) j)‖))
      (fun i _ => (b (D.root E i)).const_mul (B.w i)))
  apply h.congr_deriv
  have q := D.incident_flip E (D.flux l η) (fun p r i j => D.flux_equal l a p r i j)
  unfold incident at q
  unfold averageIm
  simp only [Finset.sum_neg_distrib,Finset.sum_add_distrib,mul_add,mul_neg,
    mul_left_comm (B.w _) (2:ℝ),← Finset.mul_sum]
  dsimp only at q
  rw [q]
  ring

end GaussianWave.TypedTree

end

/-!
# Matching the constants of integration at large height
-/

noncomputable section
namespace GaussianWave.TypedTree
open Filter Topology Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (E : Expanding B) (l : ℝ) {η : ℝ}

theorem column_bound (S : Set V) (x : V) (a : 0 < η) :
    ‖D.column S (spectralPoint l η) x‖ ≤ η⁻¹ := by
  have g : 0 < (spectralPoint l η).im := by simpa [spectralPoint] using a
  have h := D.ward S (D.outside_spectrum S g) x
  let z := D.column S (spectralPoint l η) x
  have b : η * ‖z‖^2 ≤ ‖z‖ := by
    have e : (spectralPoint l η).im = η := by simp [spectralPoint]
    rw [e] at h
    exact h.symm.le.trans ((Complex.im_le_norm _).trans (lp.norm_apply_le_norm (by norm_num) _ _))
  change ‖z‖ ≤ _
  by_cases p : z = 0
  · rw [p,norm_zero]; exact (inv_pos.mpr a).le
  rw [← one_div,le_div_iff₀ a]
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr p)).mp
  nlinarith

theorem cav_infty (x y : V) : Tendsto (fun t => D.cav l t x y) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
  · exact Eventually.of_forall (fun _ => norm_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t a
    exact (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ _).trans
      (D.column_bound l (D.cone x y) y a)

theorem bond_log_infty (x y : V) :
    Tendsto (fun t => Real.log ‖D.bond l t x y‖) atTop (𝓝 0) := by
  have e := ((D.cav_infty l x y).mul (D.cav_infty l y x)).const_sub 1
  rw [mul_zero,sub_zero] at e
  simpa only [Function.comp_def,norm_one,Real.log_one,bond] using
    (Real.continuousAt_log (norm_ne_zero_iff.mpr (one_ne_zero : (1:ℂ) ≠ 0))).tendsto.comp e.norm

theorem den_infty (x : V) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹ * D.den l t x) atTop (𝓝 (-Complex.I)) := by
  have a : Tendsto (fun t : ℝ => (t:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have b := tendsto_finset_sum Finset.univ (fun i _ => D.cav_infty l x (D.nbr x i))
  rw [Finset.sum_const_zero] at b
  have h := (a.mul ((b.const_add (l:ℂ)).neg)).sub (tendsto_const_nhds (x := Complex.I))
  rw [zero_mul,zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t e
  have p : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr e.ne'
  rw [den,spectralPoint]
  field_simp
  ring

theorem full_log_infty (x : V) :
    Tendsto (fun t => Real.log t + Real.log ‖D.fullG l t x‖) atTop (𝓝 0) := by
  have a := (D.den_infty l x).norm.inv₀ (by simp)
  rw [norm_neg,Complex.norm_I,inv_one] at a
  have b := (Real.continuousAt_log one_ne_zero).tendsto.comp a
  rw [Real.log_one] at b
  apply b.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t p
  have c := D.full_ne l p x
  simp only [Function.comp_apply,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
    mul_inv,inv_inv,← norm_inv (D.den l t x),D.den_inv l p,Real.log_mul p.ne' (norm_ne_zero_iff.mpr c)]

theorem green_infty : Tendsto (D.greenPotential E l) atTop (𝓝 0) := by
  have q (x : V) := ((D.full_log_infty l x).const_mul 2).add
    (tendsto_finset_sum Finset.univ (fun j _ => D.bond_log_infty l x (D.nbr x j)))
  have h := tendsto_finset_sum Finset.univ (fun i _ => (q (D.root E i)).const_mul (B.w i))
  simp only [Finset.sum_const_zero,mul_zero,zero_add] at h
  apply h.congr
  intro t
  rw [greenPotential]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,B.normalized,one_mul]
  ring

theorem logPotential_eq_green (a : 0 < η) :
    D.logPotential E l η = D.greenPotential E l η := by
  let f t := D.logPotential E l t - D.greenPotential E l t
  have d (t : ℝ) (u : 0 < t) : HasDerivAt f 0 t := by
    simpa only [sub_self] using
      (D.logPotential_derivative E l u).sub (D.green_derivative E l u)
  have h : Tendsto f atTop (𝓝 (f η)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop η] with t b
    obtain ⟨c,_,e⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) b
      (fun x k => (d x (a.trans_le k.1)).continuousAt.continuousWithinAt)
      (fun x k => d x (a.trans k.1))
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_pos.mpr b).ne')).symm
  have p := (D.logPotential_infty E l).sub (D.green_infty E l)
  rw [sub_zero] at p
  exact sub_eq_zero.mp (tendsto_nhds_unique h p)

end GaussianWave.TypedTree

end

/-!
# Two determinant identities for a star and a rooted edge
-/

noncomputable section
namespace GaussianWave
open Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

theorem det_drop_one (u : J → ℝ) (t : ℝ) {M : Matrix J J ℝ}
    (e : ∀ i j, M i j = (if i = j then u i else 0) - u i * (u j / t)) :
    M.det = (∏ i, u i) * (1 - (∑ i, u i) / t) := by
  let A : Matrix J Unit ℝ := Matrix.of fun _ _ => 1
  let B : Matrix Unit J ℝ := Matrix.of fun _ j => u j / t
  have a : M = diagonal u * (1 - A * B) := by
    ext i j
    rw [e,diagonal_mul,sub_apply,one_apply,mul_apply]
    by_cases h : i = j <;> simp [h,A,B,mul_sub]
  rw [a,det_mul,det_diagonal,det_one_sub_mul_comm,det_unique,sub_apply,one_apply,mul_apply]
  simp [A,B,Finset.sum_div]

theorem det_border {M : Matrix (Unit ⊕ J) (Unit ⊕ J) ℝ} {b : ℝ}
    (a : b ≠ 0) (h : M (.inl ()) (.inl ()) = b) :
    M.det = b * (Matrix.of (fun i j =>
      M (.inr i) (.inr j) - M (.inr i) (.inl ()) / b * M (.inl ()) (.inr j))).det := by
  have e : M.toBlocks₁₁.det = b := (det_unique _).trans h
  letI : Invertible M.toBlocks₁₁ := M.toBlocks₁₁.invertibleOfIsUnitDet
    (by rw [e]; exact isUnit_iff_ne_zero.mpr a)
  have r := congrArg (fun A : Matrix Unit Unit ℝ => A () ())
    (mul_invOf_self M.toBlocks₁₁)
  change (M.toBlocks₁₁ * ⅟M.toBlocks₁₁) () () = (1 : Matrix Unit Unit ℝ) () () at r
  simp only [mul_apply,Fintype.sum_unique,one_apply_eq] at r
  have p : (⅟M.toBlocks₁₁) () () = b⁻¹ := by
    change M (.inl ()) (.inl ()) * _ = 1 at r
    rw [h] at r
    exact eq_inv_of_mul_eq_one_right r
  conv => lhs; rw [← fromBlocks_toBlocks M,det_fromBlocks₁₁]
  congr 1
  congr 1
  ext i j
  simp only [sub_apply,mul_apply,Fintype.sum_unique,of_apply,div_eq_mul_inv]
  change _ - _ * (⅟M.toBlocks₁₁) () () * _ = _
  rw [p]
  rfl

end GaussianWave

end

/-!
# Imaginary parts on the center and an arbitrary selection of neighbors
-/

noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (l : ℝ) {η : ℝ} {x y u v : V}

def invIm (z : ℂ) := z.im / ‖z‖^2

theorem invIm_eq (z : ℂ) : invIm z = -(z⁻¹).im := by
  simp [invIm,Complex.inv_im,Complex.normSq_eq_norm_sq,neg_div]

theorem full_mass (a : 0 < η) (x : V) :
    invIm (D.fullG l η x) = η + ∑ i, (D.cav l η x (D.nbr x i)).im := by
  rw [invIm_eq,← D.den_inv l a,inv_inv,den]
  simp [spectralPoint,Complex.im_sum,sub_eq_add_neg,add_comm]

theorem cut_mass (a : 0 < η) (e : D.graph.Adj x y) :
    invIm (D.fullG l η x) - (D.cav l η x y).im = invIm (D.cav l η y x) := by
  have b := D.bond_identity l a e
  have c := D.cav_ne l a y x
  have d := D.full_ne l a x
  have h : (D.cav l η y x)⁻¹ = (D.fullG l η x)⁻¹ + D.cav l η x y := by
    rw [bond] at b
    field_simp
    linear_combination b
  rw [invIm_eq,invIm_eq,h,Complex.add_im]
  ring

theorem leaf_schur (g h k : ℂ) (a : 0 < g.im) :
    (h * k * g).im - (-h * g).im / g.im * (-k * g).im = -h.im * (k.im / invIm g) := by
  rw [invIm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,div_div_eq_mul_div]
  simp only [Complex.mul_im,Complex.mul_re,Complex.neg_im,Complex.neg_re]
  field_simp
  ring

def imEntry (l η : ℝ) (x y : V) := (D.column univ (spectralPoint l η) x y).im

theorem im_symm (a : 0 < η) (x y : V) : D.imEntry l η x y = D.imEntry l η y x := by
  have q := D.columns (w := spectralPoint l η) (by simpa [spectralPoint] using a)
  exact congrArg Complex.im ((q.full x).symmetric (q.full y))

theorem leaf_entry (a : 0 < η) (e : D.graph.Adj x y) (f : D.graph.Adj x u) :
    D.imEntry l η y u - D.imEntry l η y x / D.imEntry l η x x * D.imEntry l η x u =
      (if y = u then (D.cav l η x y).im else 0) -
      (D.cav l η x y).im * ((D.cav l η x u).im / invIm (D.fullG l η x)) := by
  have q := D.columns (w := spectralPoint l η) (by simpa [spectralPoint] using a)
  have r : D.column univ (spectralPoint l η) y u =
      (if y = u then D.cav l η x y else 0) + D.cav l η x y * D.cav l η x u * D.fullG l η x := by
    have h := (q.cut x u f).cut f (q.full y)
    rw [(q.full y).symmetric (q.full x),q.adjacent e] at h
    by_cases p : y = u
    · subst u
      rw [if_pos rfl]
      unfold cav fullG
      linear_combination -h
    · rw [(q.cut x u f).outside y (D.cone_neighbor f e p)] at h
      rw [if_neg p]
      unfold cav fullG
      linear_combination -h
  rw [D.im_symm l a y x]
  unfold imEntry
  rw [r,Complex.add_im,add_sub_assoc,q.adjacent e,q.adjacent f]
  change (if y = u then D.cav l η x y else 0).im +
    ((D.cav l η x y * D.cav l η x u * D.fullG l η x).im - (-D.cav l η x y * D.fullG l η x).im / (D.fullG l η x).im *
      (-D.cav l η x u * D.fullG l η x).im) = _
  rw [leaf_schur _ _ _ (D.full_pos l a x)]
  split <;> simp [sub_eq_add_neg]

theorem det_selected {J : Type} [Fintype J] [DecidableEq J] (a : 0 < η) (c : Unit ⊕ J → V)
    (inj : Function.Injective c) (adj : ∀ i, D.graph.Adj (c (.inl ())) (c (.inr i))) :
    (Matrix.of (fun i j => D.imEntry l η (c i) (c j))).det =
      ‖D.fullG l η (c (.inl ()))‖^2 *
      (invIm (D.fullG l η (c (.inl ()))) -
        ∑ i, (D.cav l η (c (.inl ())) (c (.inr i))).im) *
      ∏ i, (D.cav l η (c (.inl ())) (c (.inr i))).im := by
  let x := c (.inl ())
  let g := D.fullG l η x
  let u (i : J) := (D.cav l η x (c (.inr i))).im
  have b : g.im ≠ 0 := (D.full_pos l a x).ne'
  have d : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr (D.full_ne l a x)
  rw [det_border b rfl,det_drop_one u (invIm g) (by
    intro i j
    simpa only [inj.eq_iff,Sum.inr.injEq] using D.leaf_entry l a (adj i) (adj j))]
  change g.im * ((∏ i, u i) * (1 - (∑ i, u i) / invIm g)) =
    ‖g‖^2 * (invIm g - ∑ i, u i) * ∏ i, u i
  unfold invIm
  field_simp
 

end GaussianWave.TypedTree

end

/-!
# The star and edge determinants at strictly positive height
-/

noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (l : ℝ) {η : ℝ} {x y u v : V}
open Region

def blockDet (K : V → V → ℝ) (S : {S : Set V // S.Finite}) := by
  letI := S.property.fintype
  exact (covMat K S.val).det

def noiseK (l η : ℝ) (x y : V) := η * D.imEntry l η x y

theorem det_enum {J : Type} [Fintype J] [DecidableEq J] {S : Set V} (f : S.Finite)
    (K : V → V → ℝ) (c : J → V) (inj : Function.Injective c) (r : Set.range c = S) :
    blockDet K ⟨S,f⟩ = (Matrix.of (fun i j => K (c i) (c j))).det := by
  subst S
  letI := f.fintype
  exact (det_submatrix_equiv_self (Equiv.ofInjective c inj) (covMat K (Set.range c))).symm

theorem noise_star (a : 0 < η) (x : V) :
    blockDet (D.noiseK l η) ⟨_,D.ball_finite x 1⟩ =
      η^(B.deg (D.ty x)+2) * ‖D.fullG l η x‖^2 * ∏ i, (D.cav l η x (D.nbr x i)).im := by
  let c := Sum.elim (fun _ : Unit => x) (D.nbr x)
  have h : Function.Injective c := by
    intro i j e
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => exact ((D.nbr_adj x j).ne e).elim
    | inr i =>
      cases j with
      | inl j => exact ((D.nbr_adj x i).ne e.symm).elim
      | inr j => exact congrArg Sum.inr (D.nbr_inj _ e)
  have r : Set.range c = D.ball x 1 := by
    ext z
    change _ ↔ D.depth x z ≤ 1
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl _ => exact (D.depth_self x).le.trans (by decide)
      | inr j => exact (D.depth_adj (D.nbr_adj x j)).le
    · intro e
      rcases Nat.eq_zero_or_pos (D.depth x z) with p|p
      · exact ⟨.inl (),D.depth_zero.mp p⟩
      obtain ⟨j,hj⟩ := D.nbr_onto (D.depth_one.mp (Nat.le_antisymm e p))
      exact ⟨.inr j,hj⟩
  rw [det_enum _ _ c h r]
  change (η • (Matrix.of (fun i j => D.imEntry l η (c i) (c j)))).det = _
  rw [det_smul,D.det_selected l a c h (D.nbr_adj x),Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  simp only [c,Sum.elim_inl,Sum.elim_inr,D.full_mass l a,add_sub_cancel_right]
  rw [pow_add,pow_add]
  ring

theorem noise_edge (a : 0 < η) (e : D.graph.Adj x y) :
    blockDet (D.noiseK l η) ⟨_,D.lens_finite x y 0⟩ =
      η^2 * (D.cav l η x y).im * (D.cav l η y x).im / ‖D.bond l η x y‖^2 := by
  let c := Sum.elim (fun _ : Unit => x) (fun _ : Unit => y)
  have h : Function.Injective c := by
    intro i j b
    cases i <;> cases j
    · rfl
    · exact (e.ne b).elim
    · exact (e.ne b.symm).elim
    · rfl
  have r : Set.range c = D.lens x y 0 := by
    ext z
    simp only [Set.mem_range,lens,ball_zero,mem_union,mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨.inl (),rfl⟩
      · exact ⟨.inr (),rfl⟩
  rw [det_enum _ _ c h r]
  change (η • (Matrix.of (fun i j => D.imEntry l η (c i) (c j)))).det = _
  rw [det_smul,D.det_selected l a c h (fun _ => e),Fintype.card_sum,Fintype.card_unit,
    Fintype.sum_unique,Fintype.prod_unique]
  simp only [c,Sum.elim_inl,Sum.elim_inr,D.cut_mass l a e]
  rw [invIm]
  have p := norm_ne_zero_iff.mpr (D.full_ne l a x)
  have q := norm_ne_zero_iff.mpr (D.bond_ne l a e)
  rw [← D.bond_identity l a e,norm_mul]
  field_simp
  ring

end GaussianWave.TypedTree

end

/-!
# The radius-zero logarithmic determinant contrast
-/

noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  (D : TypedTree B V) (l : ℝ) {η : ℝ} {x y u v : V}
variable (E : Expanding B)

def noiseLog (l η : ℝ) : Statistic V := fun S => Real.log (blockDet (D.noiseK l η) S)
def leafLog (l η : ℝ) (x y : V) := Real.log (D.cav l η x y).im

theorem log_star (a : 0 < η) (x : V) :
    D.noiseLog l η ⟨_,D.ball_finite x 1⟩ = ((B.deg (D.ty x):ℝ)+2) * Real.log η +
      2 * Real.log ‖D.fullG l η x‖ + ∑ i, D.leafLog l η x (D.nbr x i) := by
  have r := (norm_pos_iff.mpr (D.full_ne l a x))
  have t (i : Fin (B.deg (D.ty x))) (_ : i ∈ Finset.univ) :=
    (D.cav_pos l a x (D.nbr x i)).ne'
  rw [noiseLog,D.noise_star l a,Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr t),
    Real.log_mul (by positivity) (by positivity),Real.log_prod _ _ t,Real.log_pow,Real.log_pow]
  simp [leafLog]

theorem log_edge (a : 0 < η) (e : D.graph.Adj x y) :
    D.noiseLog l η ⟨_,D.lens_finite x y 0⟩ = 2 * Real.log η +
      D.leafLog l η x y + D.leafLog l η y x - 2 * Real.log ‖D.bond l η x y‖ := by
  have b := norm_pos_iff.mpr (D.bond_ne l a e)
  have c := D.cav_pos l a x y
  have d := D.cav_pos l a y x
  rw [noiseLog,D.noise_edge l a e,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) d.ne',Real.log_mul (by positivity) c.ne',Real.log_pow,Real.log_pow]
  simp [leafLog]

theorem L_nbr (k : ℕ) (f : Statistic V) :
    D.L E k f = ∑ i, B.w i * (f ⟨_,D.ball_finite (D.root E i) (k+1)⟩ -
      (∑ j, f ⟨_,D.lens_finite (D.root E i) (D.nbr (D.root E i) j) k⟩) / 2) := by
  unfold L contrast
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [D.sum_slots_eq (D.root_type E i) (fun y => f ⟨_,D.lens_finite (D.root E i) y k⟩)])

theorem leaf_balance (a : 0 < η) :
    D.incident E (fun x y => D.leafLog l η y x) = D.incident E (D.leafLog l η) := by
  apply D.incident_flip
  intro x y u v e f p q
  have g := D.columns (w := spectralPoint l η) (by simpa [spectralPoint] using a)
  exact congrArg (fun z : ℂ => Real.log z.im) (g.cavity_type e f p q)

theorem L_noise_zero (a : 0 < η) :
    D.L E 0 (D.noiseLog l η) = D.logPotential E l η := by
  rw [D.L_nbr,D.logPotential_eq_green E l a,greenPotential]
  have e (x : V) (i) := D.log_edge l a (D.nbr_adj x i)
  simp only [zero_add,D.log_star l a,e,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  have p := D.leaf_balance l E a
  unfold incident at p
  have q : (∑ i, B.w i * (2 * Real.log η)) = 2 * Real.log η := by
    rw [← Finset.sum_mul,B.normalized,one_mul]
  apply sub_eq_zero.mp
  rw [← sub_sub,← q,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  convert congrArg (fun t => t / 2) (sub_eq_zero.mpr p.symm) using 1
  · rw [← Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [q]
    ring
  · simp

end GaussianWave.TypedTree

end

/-!
# Determinants on overlapping regions

Regress the new coordinates on two sites of the overlap. This yields
the same Schur complement from either conditioning set.
-/

noncomputable section
namespace GaussianWave.TypedTree
open Matrix Set Region
open scoped Classical
variable {V : Type} {A B R : Set V} {K : V → V → ℝ}

def StrictKernel (K : V → V → ℝ) : Prop :=
  ∀ (S : Set V) [Fintype S], (covMat K S).PosDef

def logBlock (K : V → V → ℝ) (S : Set V) :=
  if h : S.Finite then Real.log (blockDet K ⟨S,h⟩) else 0

theorem logBlock_eq (K : V → V → ℝ) (S : Set V) [Fintype S] :
    logBlock K S = Real.log (covMat K S).det := by
  rw [logBlock,dif_pos (Set.toFinite _)]
  unfold blockDet
  congr 1
  exact congrArg (fun (f : Fintype S) => @Matrix.det _ _ f _ _ (covMat K S)) (Subsingleton.elim _ _)

def crossBlock (K : V → V → ℝ) (A B : Set V) := Matrix.of fun i : A => fun j : B => K i j

theorem det_join (g : StrictKernel K) [Fintype A] [Fintype R]
    (dis : Disjoint A R) (L : Matrix A R ℝ) (e : covMat K A * L = crossBlock K A R) :
    logBlock K (A ∪ R) = logBlock K A +
      Real.log (covMat K R - crossBlock K R A * L).det := by
  letI := ((Set.toFinite A).union (Set.toFinite R)).fintype
  let w := (Equiv.Set.union dis).symm
  have h : IsUnit (covMat K A).det := (isUnit_iff_isUnit_det _).mp (g A).isUnit
  letI := (covMat K A).invertibleOfIsUnitDet h
  have m : (covMat K (A ∪ R)).submatrix w w =
      fromBlocks (covMat K A) (crossBlock K A R) (crossBlock K R A) (covMat K R) := by
    ext i j
    cases i <;> cases j <;> rfl
  have q := (g (A ∪ R)).det_pos.ne'
  rw [logBlock_eq,logBlock_eq]
  rw [← det_submatrix_equiv_self w,m,det_fromBlocks₁₁,
    Matrix.mul_assoc,← e,← Matrix.mul_assoc (⅟(covMat K A)),invOf_mul_self,Matrix.one_mul] at q ⊢
  exact Real.log_mul h.ne_zero (right_ne_zero_of_mul q)

def predictMat (u v : R → A) (a b : R → ℝ) : Matrix A R ℝ :=
  Matrix.of fun i j => (if i = u j then a j else 0) + (if i = v j then b j else 0)

theorem apply_predict [Fintype A] (u v : R → A) (a b : R → ℝ) (z : B) (j : R) :
    (crossBlock K B A * predictMat u v a b) z j =
    a j * K z (u j) + b j * K z (v j) := by
  simp [mul_apply,crossBlock,predictMat,mul_add,mul_ite,Finset.sum_add_distrib,mul_comm]

theorem det_predict (g : StrictKernel K) (f : A.Finite) (h : B.Finite) (p : Predicts K A B) :
    logBlock K (A ∪ B) + logBlock K (A ∩ B) = logBlock K A + logBlock K B := by
  let R := B \ A
  let T := A ∩ B
  letI := f.fintype
  letI := (h.diff (t := A)).fintype
  letI := (f.inter_of_left B).fintype
  choose u v a b e using fun j : R => p ⟨j,j.property.1⟩
  let lift (z : T) : A := ⟨z,z.property.1⟩
  have d : Disjoint A R := disjoint_sdiff_self_right
  have t : T ⊆ A := inter_subset_left
  have q := det_join g d (predictMat (lift ∘ u) (lift ∘ v) a b) (by
    ext i j
    exact (apply_predict (K := K) (lift ∘ u) (lift ∘ v) a b i j).trans (e j _ i.property).symm)
  have s := det_join g (Disjoint.mono_left t d) (predictMat u v a b) (by
    ext i j
    exact (apply_predict (K := K) u v a b i j).trans (e j _ i.property.1).symm)
  have z : crossBlock K R A * predictMat (lift ∘ u) (lift ∘ v) a b =
      crossBlock K R T * predictMat u v a b := by
    ext i j
    rw [apply_predict,apply_predict]
    rfl
  have e₁ : A ∪ R = A ∪ B := by unfold R; grind
  have e₂ : T ∪ R = B := by unfold T R; grind
  rw [e₁,z] at q
  rw [e₂] at s
  change _ + logBlock K T = _
  rw [q,s]
  ring

end GaussianWave.TypedTree

end
