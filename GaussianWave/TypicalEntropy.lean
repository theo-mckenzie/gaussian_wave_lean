import GaussianWave.IndependentSmoothing

/-! Fixed radius entropy comparison, with finiteness required just on the
representative regions contributing to the contrast at that radius. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Region Filter Topology
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ}
namespace Process
variable (X : Process D) (E : Expanding B) (h : D.IsRegular l)

include E h in
theorem supported_patch (M : X.SolutionL2 l) {S J : Set V} (P : D.Patch S J)
    [Fintype S] {r : ℕ} (R : Reduced (covMat (D.covariance l) S) r) :
    R.Supported (law X.μ S) := by
  have m : MeasurableSet {u | R.A *ᵥ R.P *ᵥ u = u} :=
    measurableSet_eq_fun ((continuous_applyMatrix _).comp (continuous_applyMatrix _)).measurable
      measurable_id
  apply (ae_map_iff (measurable_restrictLabels _).aemeasurable m).mpr
  filter_upwards [M.equation] with z hz
  have f : Fits (D.covariance l) S z := by
    have e : D.covariance l = D.kernel (h.2.data.boundary E) := h.2.data.kernel_eq E
    rw [e]
    exact P.extend _ z (fun y _ => hz y)
  exact f.recover R

def AtRadius (D : TypedTree B V) (E : Expanding B) (k : ℕ) (S : Set V) : Prop :=
  ∃ a, S = D.ball (D.root E a) (k+1) ∨
    ∃ i, S = D.lens (D.root E a) (D.site (D.root_type E a) (some i)) k

theorem AtRadius.patch {k : ℕ} {S : Set V} (q : AtRadius D E k S) :
    ∃ J : Set V, D.Patch S J := by
  obtain ⟨a,rfl|⟨i,rfl⟩⟩ := q
  · exact ⟨_,D.ball_patch E _ _⟩
  have t := (D.slots (D.root_type E a) i).property
  cases k with
  | zero => exact ⟨_,D.edge_patch E t⟩
  | succ j => exact ⟨_,D.lens_patch E t j⟩

def FiniteAt (k : ℕ) := ∀ (S : Set V) (f : S.Finite), AtRadius D E k S →
  FiniteEntropy (h.readLaw E X.μ S f)

theorem radius_tendsto {A : Type} {p : Filter A} {F : A → Statistic V} {G : Statistic V}
    (k : ℕ) (v : ∀ S : {S : Set V // S.Finite}, AtRadius D E k S.val →
      Tendsto (fun t => F t S) p (𝓝 (G S))) :
    Tendsto (fun t => D.L E k (F t)) p (𝓝 (D.L E k G)) := by
  unfold TypedTree.L
  simp only [LinearMap.coe_mk,AddHom.coe_mk,contrast]
  apply tendsto_finset_sum
  intro a _
  apply Tendsto.const_mul
  apply (v _ ⟨a,.inl rfl⟩).sub
  apply Tendsto.div_const
  apply tendsto_finset_sum
  intro i _
  exact v _ ⟨a,.inr ⟨i,rfl⟩⟩

theorem typical_noise (p : X.FreshTypical E) (M : ScoreL2 X.μ id) : X.NoiseBound E h :=
  X.profiles_bound E h M (X.ordered_profiles E l (X.numbered_ordered E
    (X.balls_numbered E (X.orders_balls E (X.fresh_orders E p)))))

theorem noise_at_radius (M : X.SolutionL2 l) {k : ℕ} (H : X.FiniteAt E h k)
    {η : ℝ} (u : 0 < η) :
    Tendsto (fun s => D.L E k (h.noiseGain X.μ η s)) (𝓝[>] 0)
      (𝓝 (h.deltaEta E X.μ k η)) := by
  let F := fun s => h.noiseGain X.μ η s + normalH 1 s • h.ranks E
  have a (S : {S : Set V // S.Finite}) (q : AtRadius D E k S.val) :
      Tendsto (fun s => F s S) (𝓝[>] 0) (𝓝 (h.etaEntropy E X.μ η S)) := by
    obtain ⟨J,P⟩ := q.patch E
    letI := S.property.fintype
    let R := h.chart E S.val S.property
    have e := Ambient.small_noise _ R (h.noise_positive u S.val)
      (X.supported_patch E h M P R) (region_second M.square S.val) (H _ _ q)
    have g (s : ℝ) : normalH (h.dim E S.val S.property) s =
        normalH 1 s * (h.dim E S.val S.property : ℝ) := by
      simp only [normalH,Nat.cast_one]
      ring
    simp_rw [g] at e
    exact e
  obtain ⟨Y,G,N,_⟩ := section_five_of_regular E h
  have b := radius_tendsto E (F := F) (G := h.etaEntropy E X.μ η) k a
  simpa only [F,map_add,map_smul,Y.rank_balance E h N G,smul_zero,add_zero] using b

theorem typical_entropy (p : X.FreshTypical E) (M : X.SolutionL2 l)
    {k : ℕ} (H : X.FiniteAt E h k) {η : ℝ} (u : 0 < η) :
    0 ≤ h.deltaEta E X.μ k η :=
  ge_of_tendsto (X.noise_at_radius E h M H u)
    (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono
      (fun _ s => X.typical_noise E h p M.square k η u _ s))

end Process
end GaussianWave

end

/-! At infinite height the compressed resolvent volume becomes the
ordinary Euclidean volume on the solution space. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Region Filter Topology
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ}

namespace TypedTree
variable (D) (l) (x y : V)

theorem real_large : Tendsto (fun t => (D.column Set.univ (spectralPoint l t) x y).re)
    atTop (𝓝 0) := by
  suffices v : Tendsto (fun t => D.column Set.univ (spectralPoint l t) x y)
      atTop (𝓝 0) from Complex.continuous_re.continuousAt.tendsto.comp v
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
  · exact .of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t a
  exact (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ _).trans
    (D.column_bound l _ _ a)

namespace IsRegular
variable {D l} (h : D.IsRegular l)

theorem high_entry :
    Tendsto (fun t => t * (h.2.data.G t x y).im) atTop (𝓝 (if y = x then 1 else 0)) := by
  have a := tendsto_finset_sum Finset.univ (fun i _ => D.real_large l x (D.nbr y i))
  have b := ((D.real_large l x y).const_mul l).sub a
  rw [mul_zero,Finset.sum_const_zero,sub_zero] at b
  have c := b.add_const (if y = x then 1 else 0)
  rw [zero_add] at c
  apply c.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have q := congrArg Complex.re (((h.2.data.columns t ht).full x).point y)
  simp only [op,Complex.sub_re,Complex.re_sum,Complex.mul_im,spectralPoint,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
    Complex.I_re,Complex.I_im,apply_ite Complex.re,Complex.one_re,Complex.zero_re,
    zero_add,mul_one,mul_zero,sub_zero,add_zero] at q
  change l * (h.2.data.G t x y).re - (∑ i, (h.2.data.G t x (D.nbr y i)).re) +
    (if y = x then 1 else 0) = t * (h.2.data.G t x y).im
  linarith

theorem high_noise (S : Set V) : Tendsto (h.2.data.noise S) atTop (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  rw [one_apply]
  have a := high_entry (D := D) i j h
  rw [@eq_comm V j i,Subtype.val_inj] at a
  by_cases b : i = j
  · rw [if_pos b] at a ⊢
    exact a
  rw [if_neg b] at a ⊢
  exact a

end IsRegular
end TypedTree

namespace Reduced
variable {J : Type} [Fintype J] [DecidableEq J] {K : Matrix J J ℝ} {r : ℕ}
    (R : Reduced K r)

theorem compressed_cont : ContinuousAt (fun M => Real.log (R.compressed M).det) 1 := by
  have c : ContinuousAt Ring.inverse (1 : Matrix J J ℝ).det := by
    simp only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (by simp)
  have e : Continuous (fun X : Matrix J J ℝ => R.Aᵀ * X * R.A) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have p : ContinuousAt (fun M => R.compressed M) 1 :=
    e.continuousAt.comp (continuousAt_matrix_inv _ c)
  have v : ContinuousAt (fun M => (R.compressed M).det) 1 :=
    (continuous_id.matrix_det.tendsto _).comp p
  exact v.log (R.compress_pos (1 : Matrix J J ℝ) Matrix.PosDef.one).det_pos.ne'

end Reduced
end GaussianWave

end

/-! Intrinsic entropy in orthonormal coordinates and the fixed-radius
inequalities in the manuscript. No finiteness outside one radius is used. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Region Filter Topology
open scoped Classical MatrixOrder
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ}
namespace Process
variable (X : Process D) (E : Expanding B) (h : D.IsRegular l)

def euclideanLaw (S : Set V) (f : S.Finite) :=
  letI := f.fintype
  (h.readLaw E X.μ S f).map ((h.chart E S f).chartRoot 1).mulVec

def intrinsicField : Statistic V := fun S => entropy (X.euclideanLaw E h S.val S.property)

def intrinsic (k : ℕ) := D.L E k (X.intrinsicField E h)

def IntrinsicFinite (k : ℕ) := ∀ (S : Set V) (f : S.Finite), AtRadius D E k S →
  FiniteEntropy (X.euclideanLaw E h S f)

theorem euclidean_coordinates (M : X.SolutionL2 l) {k : ℕ} {S : Set V} (f : S.Finite)
    (a : AtRadius D E k S) :
    letI := f.fintype
    let R := h.chart E S f
    (R.orthogonal 1)ᵀ * R.orthogonal 1 = 1 ∧
      X.euclideanLaw E h S f = (law X.μ S).map (R.orthogonal 1)ᵀ.mulVec := by
  obtain ⟨J,p⟩ := a.patch E
  letI := f.fintype
  let R := h.chart E S f
  refine ⟨R.orthonormal 1 Matrix.PosDef.one,?_⟩
  have u := R.euclidean_coordinates 1 Matrix.PosDef.one (X.supported_patch E h M p R)
  have e : (1 : Matrix S S ℝ).mulVec = id := funext one_mulVec
  rw [CFC.sqrt_one,inv_one,e,Measure.map_id] at u
  exact u

theorem intrinsic_finite_iff (k : ℕ) : X.IntrinsicFinite E h k ↔ X.FiniteAt E h k := by
  constructor
  · intro a S f p
    letI := f.fintype
    let R := h.chart E S f
    let U := R.chartRoot 1
    have b : IsUnit U.det := R.root_unit 1 Matrix.PosDef.one
    haveI := Measure.isProbabilityMeasure_map (μ := h.readLaw E X.μ S f)
      (continuous_applyMatrix U).measurable.aemeasurable
    have av : FiniteEntropy ((h.readLaw E X.μ S f).map U.mulVec) := a S f p
    have v : FiniteEntropy (((h.readLaw E X.μ S f).map U.mulVec).map U⁻¹.mulVec) :=
      (av.matrix (show IsUnit U⁻¹.det by rw [det_nonsing_inv,Ring.inverse_eq_inv]; exact b.inv)).1
    rw [Measure.map_map (continuous_applyMatrix _).measurable
      (continuous_applyMatrix _).measurable,
      show U⁻¹.mulVec ∘ U.mulVec = id by
        funext x
        simp only [Function.comp_apply,mulVec_mulVec,nonsing_inv_mul _ b,one_mulVec,id_eq],
      Measure.map_id] at v
    exact v
  intro a S f p
  letI := f.fintype
  exact ((h.chart E S f).volume_change 1 Matrix.PosDef.one (a S f p)).1

def changeField (η : ℝ) : Statistic V := fun S =>
  letI := S.property.fintype
  let R := h.chart E S.val S.property
  (Real.log (R.compressed (h.2.data.noise S.val η)).det - Real.log (R.compressed 1).det) / 2

theorem high_volume (k : ℕ) :
    Tendsto (fun η => D.L E k (changeField E h η)) atTop (𝓝 0) := by
  rw [← map_zero (D.L E k)]
  apply radius_tendsto E k
  intro S _
  letI := S.property.fintype
  let R := h.chart E S.val S.property
  have a := R.compressed_cont.tendsto.comp (h.high_noise S.val)
  have e := (a.sub_const (Real.log (R.compressed 1).det)).div_const 2
  rw [sub_self,zero_div] at e
  exact e

theorem intrinsic_change {k : ℕ} (H : X.IntrinsicFinite E h k) {η : ℝ} (u : 0 < η) :
    h.deltaEta E X.μ k η = X.intrinsic E h k + D.L E k (changeField E h η) := by
  have a (S : Set V) (f : S.Finite) (p : AtRadius D E k S) :
      h.etaEntropy E X.μ η ⟨S,f⟩ = (X.intrinsicField E h + changeField E h η) ⟨S,f⟩ := by
    letI := f.fintype
    let R := h.chart E S f
    have v := (X.intrinsic_finite_iff E h k).mp H S f p
    have e := (R.volume_change 1 Matrix.PosDef.one v).2
    have t := (R.volume_change _ (h.noise_positive u S) v).2
    change entropy _ = entropy _ + (Real.log (R.compressed (h.2.data.noise S η)).det -
      Real.log (R.compressed 1).det) / 2
    exact t.trans (by unfold euclideanLaw; rw [e]; ring)
  rw [intrinsic,← map_add,TypedTree.IsRegular.deltaEta]
  unfold TypedTree.L
  simp only [LinearMap.coe_mk,AddHom.coe_mk,contrast]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (congrArg₂ (· - ·)
    (a _ _ ⟨i,.inl rfl⟩) (congrArg (· / 2) ?_))
  exact Finset.sum_congr rfl fun j _ => a _ _ ⟨i,.inr ⟨j,rfl⟩⟩

end Process
end GaussianWave

end

/-! The intrinsic lower bound and the exact Gaussian comparison at one radius. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Region Filter Topology
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ}
namespace Process
variable (X : Process D) (E : Expanding B) (h : D.IsRegular l)

variable {k : ℕ} (H : X.IntrinsicFinite E h k) (p : X.FreshTypical E)
    (M : X.SolutionL2 l) (Y : Process D) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)

include H in
theorem intrinsic_limit :
    Tendsto (h.deltaEta E X.μ k) atTop (𝓝 (X.intrinsic E h k)) := by
  have v := (high_volume E h k).const_add (X.intrinsic E h k)
  rw [add_zero] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t u
  exact (X.intrinsic_change E h H u).symm

include H M p in
theorem intrinsic_nonneg : 0 ≤ X.intrinsic E h k :=
  ge_of_tendsto (X.intrinsic_limit E h H) ((eventually_gt_atTop (0:ℝ)).mono fun _ u =>
    X.typical_entropy E h p M ((X.intrinsic_finite_iff E h k).mp H) u)

include N G in
theorem wave_intrinsic (k : ℕ) : Y.IntrinsicFinite E h k :=
  (Y.intrinsic_finite_iff E h k).mpr fun S f _ => (Y.read_wave E h N G S f).finite_entropy

include H N G in
theorem fixed_comparison {η : ℝ} (u : 0 < η) :
    X.intrinsic E h k - Y.intrinsic E h k =
      h.deltaEta E X.μ k η - h.deltaEta E Y.μ k η := by
  rw [X.intrinsic_change E h H u,Y.intrinsic_change E h (Y.wave_intrinsic E h N G k) u,
    add_sub_add_right_eq_sub]

include H N G in
theorem boundary_intrinsic :
    Tendsto (h.deltaEta E X.μ k) (𝓝[>] 0) (𝓝 (X.intrinsic E h k - Y.intrinsic E h k)) := by
  have v := (Y.wave_entropy_limit E h N G k).const_add
    (X.intrinsic E h k - Y.intrinsic E h k)
  rw [add_zero] at v
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin] with t u
  exact (congrArg (· + h.deltaEta E Y.μ k t)
    (X.fixed_comparison E h H Y N G (show 0 < t from u))).trans (sub_add_cancel _ _)

include H N G M p in
theorem intrinsic_lower : Y.intrinsic E h k ≤ X.intrinsic E h k :=
  sub_nonneg.mp <| ge_of_tendsto (X.boundary_intrinsic E h H Y N G)
    (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono fun _ u =>
      X.typical_entropy E h p M ((X.intrinsic_finite_iff E h k).mp H) u)

end Process
end GaussianWave

end
