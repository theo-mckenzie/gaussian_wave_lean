import GaussianWave.HaarLaw

/-! Lifts of the four-clique drawn from six arbitrary permutations. -/
noncomputable section
namespace GaussianWave.Clique
open Types.Parts Counting Config Config.Numbering Superposition Matrix MeasureTheory Fintype
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

variable {F : Type}

abbrev Edge := {z : Fin 4 × Fin 4 // z.1 < z.2}
abbrev Permutations (F : Type) := Edge → Equiv.Perm F
abbrev Dart (F : Type) := Σ x : Fin 4 × F, {j : Fin 4 // j ≠ x.1}

theorem six : card Edge = 6 := by decide

variable (σ : Permutations F)
def along (i j : Fin 4) : Equiv.Perm F :=
  if h : i < j then σ ⟨(i,j),h⟩
  else if k : j < i then (σ ⟨(j,i),k⟩).symm else Equiv.refl F

theorem backwards (i j : Fin 4) (x : F) : along σ j i (along σ i j x) = x := by
  rcases lt_trichotomy i j with h|h|h
  · simp [along,h,not_lt.mpr h.le]
  · subst j; simp [along]
  · simp [along,h,not_lt.mpr h.le]

def flip (e : Dart F) : Dart F :=
  ⟨(e.2.val,along σ e.1.1 e.2.val e.1.2),e.1.1,e.2.property.symm⟩

theorem flip_flip (e : Dart F) : flip σ (flip σ e) = e := by
  rcases e with ⟨⟨i,x⟩,j,h⟩
  simp [flip,backwards]

theorem no_fixed (e : Dart F) : flip σ e ≠ e :=
  fun h => e.2.property (congrArg (fun d => d.1.1) h)

variable [Fintype F] [Nonempty F]

def parts (F : Type) [Fintype F] [Nonempty F] : Cubic.B.Parts where
  N := 4 * card F
  n _ := 4 * card F
  size := by have := Fintype.card_pos (α := F);positivity
  ratio _ := by simp [Cubic.B]
  even _ := Even.mul_right (Even.mul_right (by decide : Even 4) _) _

def identify (F : Type) [Fintype F] [Nonempty F] : (parts F).Site ≃ Fin 4 × F :=
  Fintype.equivOfCardEq (by rw [sites,card_prod,card_fin];rfl)

def outgoing (x : (parts F).Site) : (parts F).Out x ≃ {j : Fin 4 // j ≠ (identify F x).1} :=
  Fintype.equivOfCardEq (by
    rw [out_degree,Fintype.card_subtype_compl (fun j => j = (identify F x).1),
      Fintype.card_subtype_eq,card_fin]
    rfl)

def index (F : Type) [Fintype F] [Nonempty F] : (parts F).Port ≃ Dart F :=
  Equiv.sigmaCongr (identify F) outgoing

def matching : Pairing (parts F).Port where
  mate i := (index F).symm (flip σ (index F i))
  back i := by simp [flip_flip]
  free i h := no_fixed σ (index F i) (by simpa using congrArg (index F) h)

theorem draw_exists :
    ∃ g : Shuffle (parts F).color, (parts F).draw g = matching σ :=
  Pairing.transitive (parts F).template (matching σ) (parts F).balanced.respects
    (fun _ => Subsingleton.elim ..)

end GaussianWave.Clique

end

/-! For every choice of the six permutations and every positive fiber
size the old vector gives a full-kernel match with a fixed LP gap. -/
noncomputable section
namespace GaussianWave.Clique
open Types.Parts Counting Config Config.Numbering Superposition Matrix MeasureTheory Fintype
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

variable {F : Type}

variable [Fintype F] [Nonempty F] (σ : Permutations F)

def sample := (draw_exists σ).choose

theorem follows (x : (parts F).Site) (i : (parts F).Out x) :
    identify F ((parts F).peer ((parts F).draw (sample σ)) x i) =
      ((outgoing x i).val,along σ (identify F x).1 (outgoing x i).val (identify F x).2) := by
  have a (p : (parts F).Port) : identify F p.1 = (index F p).1 := rfl
  rw [sample,(draw_exists σ).choose_spec,peer,a]
  change (index F ((index F).symm (flip σ (index F ((parts F).send x i))))).1 = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem adjacency (f : Fin 4 × F → ℝ) (x : (parts F).Site) :
    ((parts F).matrix ((parts F).draw (sample σ)) *ᵥ (f ∘ identify F)) x =
      ∑ j : {j : Fin 4 // j ≠ (identify F x).1},
        f (j.val,along σ (identify F x).1 j.val (identify F x).2) := by
  rw [action,← Equiv.sum_comp (outgoing x)]
  simp_rw [Function.comp_apply,follows]

def colors (F : Type) [Fintype F] [Nonempty F] (x : (parts F).Site) := (identify F x).1

theorem covers : Cover (parts F) (sample σ) (colors F) := by
  intro x
  refine ⟨(Equiv.optionCongr (outgoing x)).trans
    (Equiv.optionSubtypeNe (identify F x).1),rfl,fun i => ?_⟩
  rw [colors,follows]
  rfl

theorem all_lifts :
    let P := parts F
    let g := sample σ
    let a := signal (colors F)
    let D := Cubic.tree
    let E := Cubic.expanding
    D.IsRegular (-1) ∧ length₂ a = 1 ∧ P.matrix (P.draw g) *ᵥ a = (-1:ℝ) • a ∧
      (∀ v, (P.amplify a v)^2 = if colors F v = 0 then 3 else 1/3) ∧
      ∃ X Y : Process D,
        P.empirical D E g (P.amplify a) = profile D E X ∧
        X.SolutionL2 (-1) ∧ X.rootSecond E = 1 ∧
        Y.Gaussian ∧ Y.Eigen (D.covariance (-1)) ∧
        (∀ v, (∫ z, z v ∂X.μ) = 0) ∧
        X.secondKernel = (Y.unitWave E).secondKernel ∧
        ∀ k, 1/12 ≤ Xi D E k (-1) (profile D E X) := by
  have h := covers σ
  have m := h.covariance_match Cubic.tree Cubic.expanding
  exact ⟨m.1,h.normalized,h.eigen,h.conditional_square,m.2⟩

end GaussianWave.Clique

end

/-! Radial second moments, symmetry and integrability for invariant
probability measures on a real projection sphere. -/
noncomputable section
namespace GaussianWave.Superposition
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Eigenbasis
open scoped Classical
variable {J : Type} [Fintype J] [DecidableEq J] {P : Matrix J J ℝ}

variable {μ : Measure (J → ℝ)} (s : Pᵀ = P) (p : P * P = P) (a : HaarOn P μ)
include a

theorem sphere_energy : ∀ᵐ x ∂μ, energy x = 1 := by
  filter_upwards [a.2.1] with x h
  rw [←length_square,h.1,one_pow]

theorem sphere_l2 : ScoreL2 μ id := by
  haveI := a.1
  intro i
  apply MemLp.of_bound (by exact (measurable_pi_apply i).aestronglyMeasurable) (1:ℝ)
  filter_upwards [sphere_energy a] with x h
  have e := Finset.single_le_sum (s := Finset.univ) (f := fun j => x j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change x i ^ 2 ≤ energy x at e
  rw [h] at e
  change ‖x i‖ ≤ 1
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

theorem sphere_mean (i : J) : (∫ x, x i ∂μ) = 0 := by
  let U : unitaryGroup J ℝ :=
    ⟨-1,by constructor <;> simp⟩
  have j := a.2.2 U (by change (-1 : Matrix J J ℝ) * P * (-1 : Matrix J J ℝ)ᵀ = P;simp)
  have q := integral_map (μ := μ) (continuous_applyMatrix U.val).measurable.aemeasurable
    (f := fun x => x i) (measurable_pi_apply _).aestronglyMeasurable
  rw [j] at q
  simp only [U,neg_mulVec,one_mulVec,Pi.neg_apply,integral_neg] at q
  linarith

include s p in
theorem radial_square (v y : J → ℝ) (u : length₂ y = 1) (t : P *ᵥ y = y) :
    (∫ x, (v ⬝ᵥ x)^2 ∂μ) =
      energy (P *ᵥ v) * ∫ x, (y ⬝ᵥ x)^2 ∂μ := by
  let z := P *ᵥ v
  let w := length₂ z • y
  have r : length₂ z = length₂ w := by
    rw [show w = _ from rfl,length_smul,u,mul_one,
      abs_of_nonneg (show 0 ≤ length₂ z from Real.sqrt_nonneg _)]
  have e : P *ᵥ (z-w) = z-w := by
    unfold w z
    rw [mulVec_sub,mulVec_mulVec,p,mulVec_smul,t]
  have m := a.2.2 (reflection (z-w)) (reflect_preserves s _ e)
  have j : (∫ x, (v ⬝ᵥ x)^2 ∂μ) = ∫ x, (z ⬝ᵥ x)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [a.2.1] with x h
    exact congrArg (·^2) (show v ⬝ᵥ x = z ⬝ᵥ x from by
      unfold z;conv_lhs => rw [← h.2,dotProduct_mulVec,← mulVec_transpose,s])
  rw [j,← m,integral_map (continuous_applyMatrix _).measurable.aemeasurable
    (by apply Measurable.aestronglyMeasurable;unfold dotProduct;fun_prop),m,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [dotProduct_mulVec,← mulVec_transpose]
  change ((reflector (z-w))ᵀ *ᵥ z ⬝ᵥ x)^2 = _
  rw [reflect_symm,exchange _ _ r]
  unfold w
  rw [smul_dotProduct,smul_eq_mul,mul_pow,length_square]

end GaussianWave.Superposition

end

/-! Conditional covariance of the Haar vector. Its length is fixed,
yet its first two moments coincide with those of the raw projection. -/
noncomputable section
namespace GaussianWave.Superposition
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Eigenbasis
open scoped Classical
variable {J : Type} [Fintype J] [DecidableEq J] {P : Matrix J J ℝ}

variable {μ : Measure (J → ℝ)} (s : Pᵀ = P) (p : P * P = P) (a : HaarOn P μ)

omit [DecidableEq J] in
include s p in
theorem projection_energy (v : J → ℝ) : energy (P *ᵥ v) = v ⬝ᵥ P *ᵥ v := by
  have j (x : J → ℝ) : energy x = x ⬝ᵥ x := by simp [energy,dotProduct,pow_two]
  rw [j,dotProduct_mulVec v P v,← mulVec_transpose,s]
  rw [dotProduct_comm (P *ᵥ v) v,dotProduct_mulVec v P v,←mulVec_transpose,s]
  conv_lhs => rw [dotProduct_mulVec,←mulVec_transpose,s,mulVec_mulVec,p]

include s p a in
theorem sphere_cov (r : 0 < P.trace) : CenteredCov μ (P.trace⁻¹ • P) := by
  haveI := a.1
  obtain ⟨y,q,t⟩ := a.2.1.exists
  let c := ∫ x, (y ⬝ᵥ x)^2 ∂μ
  have h (v : J → ℝ) : (∫ x, (v ⬝ᵥ x)^2 ∂μ) = (v ⬝ᵥ P *ᵥ v) * c := by
    rw [radial_square s p a v y q t,projection_energy s p]
  have b (i : J) : (∫ x, (x i)^2 ∂μ) = P i i * c := by
    simpa [dotProduct_single,single_dotProduct,mulVec_single] using h (Pi.single i 1)
  have l (i j : J) : Integrable (fun x : J → ℝ => x i * x j) μ :=
    (sphere_l2 a i).integrable_mul (sphere_l2 a j)
  have u (i : J) : Integrable (fun x : J → ℝ => x i ^ 2) μ := by
    simp_rw [pow_two]
    exact l i i
  have w : P.trace * c = 1 := by
    have k := integral_congr_ae (sphere_energy a)
    unfold energy at k
    rw [integral_finset_sum _ (fun j _ => u j),integral_const] at k
    simp_rw [b,←Finset.sum_mul] at k
    simpa [Matrix.trace] using k
  have j : c = P.trace⁻¹ := by field_simp;linarith
  refine ⟨sphere_l2 a,sphere_mean a,?_⟩
  intro i k
  have d := h (Pi.single i 1 + Pi.single k 1)
  simp only [add_dotProduct,single_dotProduct,mulVec_add,Pi.add_apply,mulVec_single,
    one_mul,MulOpposite.op_one,one_smul,Matrix.col_apply] at d
  simp_rw [add_sq, mul_assoc (2:ℝ)] at d
  rw [integral_add (show Integrable (fun x : J → ℝ => x i ^ 2 + 2*(x i*x k)) μ from
      (u i).add ((l i k).const_mul 2)) (u k),
    integral_add (u i) ((l i k).const_mul 2),integral_const_mul,b,b] at d
  have a₀ : P k i = P i k := congrArg (fun A => A i k) s
  rw [a₀] at d
  rw [smul_apply,smul_eq_mul,←j]
  linarith

variable {M : Matrix J J ℝ} (h : M.IsHermitian) (l r : ℝ)

omit a in
theorem band_trace :
    (band h l r).trace = ((band h l r).rank : ℝ) := by
  rw [band_rank,band,Eigenbasis.apply,trace_mul_comm,← Matrix.mul_assoc,
    unitary.coe_star_mul_self,one_mul,trace_diagonal]
  simp [IntervalApprox.mask,Finset.sum_boole]

omit a in
theorem haar_covariance (m : 0 < (band h l r).rank) (u : HaarOn (band h l r) μ) :
    CenteredCov μ (((band h l r).rank : ℝ)⁻¹ • band h l r) := by
  have b := sphere_cov (band_symm h l r) (band_idem h l r) u
    (by rw [band_trace]; exact_mod_cast m)
  rwa [band_trace] at b

omit a in
theorem normalized_covariance (m : 0 < (band h l r).rank) :
    CenteredCov ((iid J).map (fun ξ => unitDir (raw (band h l r) ξ)))
      (((band h l r).rank : ℝ)⁻¹ • band h l r) :=
  haar_covariance h l r m (raw_normalized h l r m)

end GaussianWave.Superposition

end

/-! One Gaussian input, two spectral windows. The mixed covariance
is exactly the projection of their intersection, with both rank factors. -/
noncomputable section
namespace GaussianWave.Superposition
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Eigenbasis
open scoped Classical
variable {J : Type} [Fintype J] [DecidableEq J] {P : Matrix J J ℝ}

variable {M : Matrix J J ℝ} (h : M.IsHermitian) (a b c d : ℝ)
open IntervalApprox

theorem intersection :
    band h a b * band h c d = band h (max a c) (min b d) := by
  rw [band,band,band,times]
  congr 1
  funext t
  simp only [mask,Set.mem_Icc,max_le_iff,le_min_iff]
  split_ifs <;> norm_num <;> tauto

theorem projected_cross (i j : J) :
    (∫ ξ, (band h a b *ᵥ ξ) i * (band h c d *ᵥ ξ) j ∂iid J) =
      band h (max a c) (min b d) i j := by
  have u := (iid_cov J).linear_pair (band h a b i) (band h c d j)
  rw [one_mulVec] at u
  refine u.trans ?_
  conv_rhs => rw [←intersection,←band_symm h c d,mul_apply]
  rfl

theorem raw_cross (i j : J) :
    (∫ ξ, raw (band h a b) ξ i * raw (band h c d) ξ j ∂iid J) =
      band h (max a c) (min b d) i j /
        (Real.sqrt (band h a b).rank * Real.sqrt (band h c d).rank) := by
  simp only [raw,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_mul_mul_comm ((Real.sqrt (band h a b).rank)⁻¹) _
    ((Real.sqrt (band h c d).rank)⁻¹)]
  rw [integral_const_mul,projected_cross]
  ring

def rawLinear (P : Matrix J J ℝ) : (J → ℝ) →L[ℝ] (J → ℝ) :=
  (Real.sqrt P.rank)⁻¹ • (Matrix.toLin' P).toContinuousLinearMap

theorem independent_windows (e : ∀ j, h.eigenvalues j ∉ Icc (max a c) (min b d)) :
    IndepFun (raw (band h a b)) (raw (band h c d)) (iid J) := by
  apply (iid_cov J).blocks_indep (rawLinear (band h a b)) (rawLinear (band h c d))
  intro i j
  change (∫ ξ, raw (band h a b) ξ i * raw (band h c d) ξ j ∂iid J) = _
  rw [raw_cross]
  simp [band,entry_eq,mask,e]

theorem independent_directions (e : ∀ j, h.eigenvalues j ∉ Icc (max a c) (min b d)) :
    IndepFun (fun ξ => unitDir (raw (band h a b) ξ)) (fun ξ => unitDir (raw (band h c d) ξ))
      (iid J) := by
  have u : Measurable (unitDir (J := J)) := by
    have t : Continuous (length₂ (J := J)) := by unfold length₂ energy; fun_prop
    exact t.measurable.inv.smul measurable_id'
  exact (independent_windows h a b c d e).comp u u

end GaussianWave.Superposition

end

/-! Orthogonal symmetry survives conditioning on any measurable set
of radii. Haar uniqueness then separates the direction from the radius. -/
noncomputable section
namespace GaussianWave.Superposition
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Eigenbasis
open scoped Classical
variable {J : Type} [Fintype J] [DecidableEq J] {P : Matrix J J ℝ}

omit [DecidableEq J] in
theorem length_measurable : Measurable (length₂ (J := J)) :=
  (show Continuous (length₂ (J := J)) by unfold length₂ energy;fun_prop).measurable

omit [DecidableEq J] in
theorem unitDir_measurable : Measurable (unitDir (J := J)) :=
  length_measurable.inv.smul measurable_id'

def invariantUnder (P : Matrix J J ℝ) (μ : Measure (J → ℝ)) :=
  ∀ U : unitaryGroup J ℝ, U.val * P * U.valᵀ = P → μ.map U.val.mulVec = μ

variable {μ : Measure (J → ℝ)} (a : invariantUnder P μ)

include a in
theorem restrict_length (S : Set ℝ) (m : MeasurableSet S) :
    invariantUnder P (μ.restrict (length₂ ⁻¹' S)) := by
  intro U q
  have e : U.val.mulVec ⁻¹' (length₂ ⁻¹' S) = length₂ ⁻¹' S := by
    ext x
    simp [length₂,energy_of_isometry _ (ortho U)]
  have b := Measure.restrict_map (μ := μ) (continuous_applyMatrix U.val).measurable
    (length_measurable m)
  rwa [a U q,e,eq_comm] at b

include a in
theorem direction_preserves : invariantUnder P (μ.map unitDir) := by
  intro U q
  have v : U.val.mulVec ∘ unitDir = unitDir ∘ U.val.mulVec := by
    funext x
    simp only [Function.comp_apply,unitDir,length₂,mulVec_smul,energy_of_isometry _ (ortho U)]
  rw [Measure.map_map (continuous_applyMatrix _).measurable unitDir_measurable,v,
    ← Measure.map_map unitDir_measurable (continuous_applyMatrix _).measurable,a U q]

variable [IsProbabilityMeasure μ] (b : HaarOn P (μ.map unitDir))

include a b in
theorem conditioned_sphere {S : Set ℝ} (m : MeasurableSet S) (q : μ (length₂ ⁻¹' S) ≠ 0) :
    HaarOn P ((μ (length₂ ⁻¹' S))⁻¹ • (μ.restrict (length₂ ⁻¹' S)).map unitDir) := by
  let A : Set (J → ℝ) := length₂ ⁻¹' S
  have c : (μ.restrict A).map unitDir ≤ μ.map unitDir := by
    exact Measure.map_mono Measure.restrict_le_self unitDir_measurable
  refine ⟨⟨?_⟩,?_,?_⟩
  · rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply unitDir_measurable MeasurableSet.univ,
      Set.preimage_univ,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel q (measure_ne_top _ _)]
  · have v : ∀ᵐ y ∂(μ.restrict (length₂ ⁻¹' S)).map unitDir, length₂ y = 1 ∧ P *ᵥ y = y :=
      ae_mono c b.2.1
    rw [ae_iff] at v ⊢
    rw [Measure.smul_apply,v,smul_zero]
  intro U t
  rw [Measure.map_smul,direction_preserves (restrict_length a S m) U t]

include a b in
theorem radial_independent (s : Pᵀ = P) (p : P * P = P) : IndepFun length₂ unitDir μ := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S T m n
  by_cases q : μ (length₂ ⁻¹' S) = 0
  · rw [q,zero_mul]
    exact measure_mono_null inter_subset_left q
  have e := haar_unique s p (conditioned_sphere a b m q) b
  have v := congrArg (fun ν => ν T) e
  dsimp only at v
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply unitDir_measurable n,
    Measure.restrict_apply (unitDir_measurable n),Measure.map_apply unitDir_measurable n,
    Set.inter_comm] at v
  rw [← v,←mul_assoc,ENNReal.mul_inv_cancel q (measure_ne_top _ _),one_mul]

theorem length_direction {M : Matrix J J ℝ} (h : M.IsHermitian) (l r : ℝ)
    (m : 0 < (band h l r).rank) :
    IndepFun (fun ξ => length₂ (raw (band h l r) ξ))
      (fun ξ => unitDir (raw (band h l r) ξ)) (iid J) := by
  let P := band h l r
  have q : Measurable (raw P) :=
    measurable_const.smul (continuous_applyMatrix _).measurable
  let ν := (iid J).map (raw P)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map q.aemeasurable
  haveI : IsGaussian ν := (raw_law h l r).2
  have e : invariantUnder P ν := by
    intro U u
    haveI := gaussian_matrix (μ := ν) U.val
    have k : CenteredCov ν (((P.rank : ℝ)⁻¹) • P) := (raw_law h l r).1
    have j := k.map U.val
    rw [Matrix.mul_smul,Matrix.smul_mul,u] at j
    exact gaussian_unique j k
  have b : HaarOn P (ν.map unitDir) := by
    rw [show ν = _ from rfl,Measure.map_map unitDir_measurable q]
    exact raw_normalized h l r m
  have t := radial_independent e b (band_symm h l r) (band_idem h l r)
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S T m n
  have d := indepFun_iff_measure_inter_preimage_eq_mul.mp t S T m n
  unfold ν at d
  rw [Measure.map_apply q ((length_measurable m).inter (unitDir_measurable n)),
    Measure.map_apply q (length_measurable m),Measure.map_apply q (unitDir_measurable n)] at d
  exact d

end GaussianWave.Superposition

/-! Sharp residual estimate with an arbitrary perturbation, using the
operator norm between Euclidean spaces. -/
namespace GaussianWave.Superposition
open Matrix Eigenbasis IntervalApprox
open scoped Classical
variable {J : Type} [Fintype J] [DecidableEq J] {M : Matrix J J ℝ}

def spectralNorm (M : Matrix J J ℝ) :=
  ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖

theorem mul_length (x : J → ℝ) :
    length₂ (M *ᵥ x) ≤ spectralNorm M * length₂ x := by
  have u := (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm (WithLp.toLp 2 x)
  rw [length_euclidean,length_euclidean]
  exact u

theorem perturbed_residual (u : M.IsHermitian) (l : ℝ) {h : ℝ} (p : 0 ≤ h)
    {x : J → ℝ} (a : band u (l-h) (l+h) *ᵥ x = x) (v : J → ℝ) :
    length₂ (M *ᵥ (x+v) - l • (x+v)) ≤
      h * length₂ x + (spectralNorm M + |l|) * length₂ v := by
  have b := band_residual u l p a
  have c : length₂ (M *ᵥ v - l • v) ≤ (spectralNorm M + |l|) * length₂ v := by
    rw [add_mul]
    exact (length_sub _ _).trans (add_le_add (mul_length _) (length_smul _ _).le)
  rw [mulVec_add,smul_add,add_sub_add_comm]
  refine le_trans ?_ (add_le_add b c)
  simp_rw [length_euclidean,WithLp.toLp_add]
  exact norm_add_le _ _

end GaussianWave.Superposition

end

/-! One width schedule for every fixed ball radius and every member
of a finite family of locally convergent graph laws. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace Types.Parts
open Config.Numbering Superposition Sampling Warming

variable (D : TypedTree B V) (E : Expanding B)
    (Λ : Set ℝ) (c : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)

namespace LocalLimit
variable {T : Type} [Finite T] (Z : ℕ → B.Parts) (U : T → Experiment Z)
    (H : ∀ i, LocalLimit Z (U i))

include c r H in
theorem all_radii :
    ∃ h : ℕ → ℝ, Antitone h ∧ Tendsto h atTop (𝓝 0) ∧ (∀ n, 0 < h n) ∧
      ∀ i : T, ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) →
      Tendsto (fun n => chance (Z n) (U i n)
        ((Z n).superFailure D E k Λ (h n) ε (τ n))) atTop (𝓝 0) := by
  choose d p t using fun (j : ℕ) (i : T) (k : ℕ) =>
    simultaneous_superpositions D E k Λ c r Z (U i) (H i) (pos j)
  have l (j : ℕ) : ∃ v : ℝ, 0 < v ∧ ∀ i : T, ∀ k : Fin (j+1), v ≤ d j i k := by
    have y : ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ i : T, ∀ k : Fin (j+1), v ≤ d j i k :=
      eventually_all.mpr fun i => eventually_all.mpr fun k =>
        mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (p j i k))
    exact ((show ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v from self_mem_nhdsWithin).and y).exists
  choose v g m using l
  obtain ⟨w,b,q,s⟩ := width_selection v g
  let A (j n : ℕ) := ∀ i : T, ∀ k : Fin (j+1),
    chance (Z n) (U i n) ((Z n).superFailure D E k Λ
      (w j) (height j) (tolerance D E k (height j))) ≤ height j
  have a (j) : ∀ᶠ n in atTop, A j n := by
    unfold A
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    exact (t j i k (w j) (s j).1 ((s j).2.trans (m j i k))).eventually (ge_mem_nhds (pos j))
  obtain ⟨u,z,f,y⟩ := select_late A a
  have x := (down.mono_right nhdsWithin_le_nhds).comp f
  refine ⟨w ∘ u,b.comp_monotone z,q.comp f,fun _ => (s _).1,?_⟩
  intro i k ε e τ o
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds x
    (.of_forall fun _ => chance_nonneg _ _ _)
  filter_upwards [y,f.eventually (eventually_ge_atTop k),x.eventually (ge_mem_nhds (half_pos e)),
    o.eventually (ge_mem_nhds (tolerance_pos D E k e))] with n h m b c
  apply le_trans _ (h i ⟨k,Nat.lt_succ_of_le m⟩)
  exact chance_mono _ _ ((Z n).enlarge_error D E k Λ e b c
    (tolerance_pos D E k (pos (u n))).le)

end LocalLimit
end Types.Parts

end GaussianWave

end

/-! One schedule on all admissible vertex counts, covering configuration,
uniform simple matrices and every permissible dart-paired base. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace Types.Parts.EverySize
open Config.Numbering Superposition Sampling Warming

variable (D : TypedTree B V) (E : Expanding B)
    (Λ : Set ℝ) (c : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)

theorem finite_bases (B : Types I) : Finite B.Base := by
  apply Finite.of_injective (fun R : B.Base => R.edge)
  rintro ⟨x,p⟩ ⟨y,q⟩ h
  change x = y at h
  subst y
  rfl

def experiments : Option B.Base → Experiment (enumerate E)
  | none => lawOfGraphs (enumerate E)
  | some R => liftSequence R (enumerate E) (fun _ => R.fibers E _)

theorem local_experiments (i : Option B.Base) :
    LocalLimit (enumerate E) (experiments E i) := by
  have g := growing _ (increasing E)
  cases i with
  | none => exact ⟨g,mean_local _ g⟩
  | some R => exact ⟨g,lifts_local R _ g (fun _ => R.fibers E _)⟩

include c r in
theorem common_widths :
    ∃ h : ℕ → ℝ, Antitone h ∧ Tendsto h atTop (𝓝 0) ∧ (∀ n, 0 < h n) ∧
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) →
      Tendsto (fun P : B.Parts => P.chance (P.superFailure D E k Λ (h P.N) ε (τ P.N)))
        (large B) (𝓝 0) ∧
      Tendsto (fun P : B.Parts => P.simpleMean (P.matrixRisk D E k Λ (h P.N) ε (τ P.N)))
        (large B) (𝓝 0) ∧
      ∀ R : B.Base, ∀ i : I, Tendsto (fun P : B.Parts =>
        P.liftRisk D E k Λ (h P.N) ε (τ P.N) R (R.fibers E P) i) (large B) (𝓝 0) := by
  letI := finite_bases B
  obtain ⟨h,a,t,p,v⟩ := LocalLimit.all_radii D E Λ c r _ (experiments E) (local_experiments E)
  refine ⟨h ∘ step E,a.comp_monotone (step_mono E),t.comp (step_growth E),
    fun _ => p _,fun k ε e τ u => ?_⟩
  have d := u.comp (increasing E).tendsto_atTop
  have f := v none k ε e _ d
  refine ⟨(all_limit E).mp ?_,(all_limit E).mp ?_,fun R i => (all_limit E).mp ?_⟩
  · simp only [Function.comp_apply,step_exact]
    exact f
  · simp only [Function.comp_apply,step_exact]
    exact simple_probability D E k Λ _ (growing _ (increasing E)) h (fun _ => ε)
      (fun n => τ (enumerate E n).N) f
  simp only [Function.comp_apply,step_exact,liftRisk_eq]
  exact v (some R) k ε e _ d

end Types.Parts.EverySize

end GaussianWave

end

/-! One event compares all eigenbases and the common Gaussian superposition
on exactly the same shrinking windows. The unit scale applies to the latter. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace Types.Parts
open Config.Numbering Superposition Sampling Warming

variable (D : TypedTree B V) (E : Expanding B)
    (Λ : Set ℝ) (c : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)

def jointFailure (P : B.Parts) (k : ℕ) (h τ ε δ : ℝ)
    (g : Shuffle P.color) (ξ : P.Site → ℝ) : Prop :=
  P.lowOrBad D E Λ h τ g ∨ P.superFailure D E k Λ h ε δ g ξ

namespace Model
open LocalLimit

variable {T : Type} [Finite T] (Z : ℕ → B.Parts) (U : T → Experiment Z)
    (H : ∀ i, Model Z (U i))
include c r H in
theorem joint_selection :
    ∃ h τ : ℕ → ℝ, Antitone h ∧ Antitone τ ∧ Tendsto h atTop (𝓝 0) ∧
      Tendsto τ atTop (𝓝 0) ∧ (∀ n, 0 < h n ∧ 0 < τ n) ∧
      ∀ i : T, ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => LocalLimit.chance (Z n) (U i n)
        ((Z n).jointFailure D E Λ k (h n) (τ n) ε (δ n))) atTop (𝓝 0) := by
  choose a z b using fun j i => uniform_window D E Z (U i) (H i) Λ c r (pos j)
  choose d p t using fun (j : ℕ) (i : T) (k : ℕ) =>
    LocalLimit.simultaneous_superpositions D E k Λ c r Z (U i) (H i).localLimit (pos j)
  have l (j) : ∃ v : ℝ, 0 < v ∧ ∀ i : T, v ≤ a j i ∧ ∀ k : Fin (j+1), v ≤ d j i k := by
    have y : ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ i : T, v ≤ a j i ∧ ∀ k : Fin (j+1), v ≤ d j i k :=
      eventually_all.mpr fun i => Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (z j i)) :
        ∀ᶠ v in 𝓝[>] (0:ℝ), v ≤ a j i) (eventually_all.mpr fun k =>
          mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (p j i k)))
    exact ((show ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v from self_mem_nhdsWithin).and y).exists
  choose v g m using l
  obtain ⟨w,anti,q,s⟩ := width_selection v g
  choose C u e using fun j i => b j i (w j) (s j).1 ((s j).2.trans (m j i).1)
  let A (j n : ℕ) := ∀ i : T,
    (U i n).prob ((Z n).lowOrBad D E Λ (w j) (height j)) ≤ height j ∧
    ∀ k : Fin (j+1), LocalLimit.chance (Z n) (U i n) ((Z n).superFailure D E k Λ
      (w j) (height j) (tolerance D E k (height j))) ≤ height j
  have y (j) : ∀ᶠ n in atTop, A j n := by
    unfold A
    refine eventually_all.mpr fun i => Filter.Eventually.and ?_ (eventually_all.mpr fun k => ?_)
    · filter_upwards [(e j i _ (pos j)).eventually (gt_mem_nhds (pos j)),
        (growing Z (H i).growth).eventually (eventually_ge_atTop (1 / height j / C j i))] with n l' s'
      refine le_trans (Law.prob_mono _ ?_) l'.le
      rintro g' ⟨B,x,hx,f⟩
      refine ⟨B,x,hx,f.imp_left ?_⟩
      intro v'
      rw [rank_count,div_lt_iff₀ (Nat.cast_pos.mpr (Z n).size)]
      exact v'.trans_le ((div_le_iff₀ (u j i)).mp s' |>.trans_eq (mul_comm _ _))
    · exact (t j i k (w j) (s j).1 ((s j).2.trans ((m j i).2 k))).eventually (ge_mem_nhds (pos j))
  obtain ⟨o,mono,f,Y⟩ := select_late A y
  have hh : Antitone height := by
    intro i j e
    exact inv_anti₀ (Quant.step_pos _) (by unfold Quant.step; gcongr)
  have x : Tendsto (height ∘ o) atTop (𝓝 0) := Quant.fine.comp f
  refine ⟨w ∘ o,height ∘ o,anti.comp_monotone mono,hh.comp_monotone mono,q.comp f,x,
    fun _ => ⟨(s _).1,pos _⟩,fun i k ε e' δ hδ => ?_⟩
  have L := x.add x
  rw [zero_add] at L
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds L
    (.of_forall fun _ => LocalLimit.chance_nonneg _ _ _)
  filter_upwards [Y,f.eventually (eventually_ge_atTop k),x.eventually (ge_mem_nhds (half_pos e')),
    hδ.eventually (ge_mem_nhds (tolerance_pos D E k e'))] with n h' k' b' c'
  unfold jointFailure
  refine le_trans (LocalLimit.chance_union _ _ _ _) ?_
  rw [LocalLimit.chance_graph]
  exact add_le_add (h' i).1 (le_trans (LocalLimit.chance_mono _ _ ((Z n).enlarge_error D E k Λ e' b' c'
    (tolerance_pos D E k (pos (o n))).le)) ((h' i).2 ⟨k,Nat.lt_succ_of_le k'⟩))

end Model
end Types.Parts
end GaussianWave

end

/-! One joint event on all admissible vertex counts, covering configuration,
uniform simple matrices and every permissible dart-paired base. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace Types.Parts.EverySize
open Config.Numbering Superposition Sampling Warming

variable (D : TypedTree B V) (E : Expanding B)
    (Λ : Set ℝ) (c : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)

/-- The simple law is obtained by conditioning a shuffle, the lift law
by independent permutations and the configuration law by all shuffles. -/
def graphLaw : (Option B.Base ⊕ Unit) → ∀ P : B.Parts, Law (Shuffle P.color)
  | .inl none, P => draws P.color
  | .inl (some R), P => P.liftLaw R (R.fibers E P)
  | .inr _, P => (draws P.color).given SimpleDraw

theorem graph_model (i : Option B.Base ⊕ Unit) :
    Model (enumerate E) (fun n => graphLaw E i (enumerate E n)) := by
  rcases i with (_|R)|_
  · exact (Ensemble.configuration B).model _ (fun _ => trivial) (increasing E)
  · exact lift_model _ R (increasing E) (fun _ => R.fibers E _)
  · exact simple_model _ (increasing E)

include c r in
theorem joint_windows :
    ∃ h τ : ℕ → ℝ, Antitone h ∧ Antitone τ ∧ Tendsto h atTop (𝓝 0) ∧
      Tendsto τ atTop (𝓝 0) ∧ (∀ n, 0 < h n ∧ 0 < τ n) ∧
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun P : B.Parts => P.chance
        (P.jointFailure D E Λ k (h P.N) (τ P.N) ε (δ P.N))) (large B) (𝓝 0) ∧
      Tendsto (fun P : B.Parts => LocalLimit.chance P ((draws P.color).given SimpleDraw)
        (P.jointFailure D E Λ k (h P.N) (τ P.N) ε (δ P.N))) (large B) (𝓝 0) ∧
      ∀ R : B.Base, Tendsto (fun P : B.Parts =>
        LocalLimit.chance P (P.liftLaw R (R.fibers E P))
        (P.jointFailure D E Λ k (h P.N) (τ P.N) ε (δ P.N))) (large B) (𝓝 0) := by
  letI := finite_bases B
  obtain ⟨h,τ,a,b,d,e,p,v⟩ := Model.joint_selection D E Λ c r (enumerate E)
    (fun i n => graphLaw E i (enumerate E n)) (graph_model E)
  refine ⟨h ∘ step E,τ ∘ step E,a.comp_monotone (step_mono E),b.comp_monotone (step_mono E),
    d.comp (step_growth E),e.comp (step_growth E),fun _ => p _,fun k ε m δ q => ?_⟩
  have u := q.comp (increasing E).tendsto_atTop
  refine ⟨(all_limit E).mp ?_,(all_limit E).mp ?_,fun R => (all_limit E).mp ?_⟩
  · simp only [Function.comp_apply,step_exact]
    exact v (.inl none) k ε m _ u
  · simp only [Function.comp_apply,step_exact]
    exact v (.inr ()) k ε m _ u
  simp only [Function.comp_apply,step_exact]
  exact v (.inl (some R)) k ε m _ u

end Types.Parts.EverySize
end GaussianWave

end

/-! With high graph probability every basis passes and the common Gaussian
passes with high conditional probability. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace Types.Parts.EverySize
open Config.Numbering Superposition Sampling Warming

variable (D : TypedTree B V) (E : Expanding B)
    (Λ : Set ℝ) (c : IsCompact Λ) (r : ∀ l ∈ Λ, D.IsRegular l)

theorem joint_measurable (P : B.Parts) (k : ℕ) (h τ ε δ : ℝ) (g : Shuffle P.color) :
    MeasurableSet {ξ | P.jointFailure D E Λ k h τ ε δ g ξ} := by
  by_cases e : P.lowOrBad D E Λ h τ g
  · simp [jointFailure,e]
  simpa [jointFailure,e] using P.superFailure_measurable D E k Λ g h ε δ

def conditionalFailure (P : B.Parts) (k : ℕ) (h τ ε δ α : ℝ) (g : Shuffle P.color) :=
  P.lowOrBad D E Λ h τ g ∨ α <
    (iid P.Site).real {ξ | P.superFailure D E k Λ h ε δ g ξ}

theorem conditional_bound (P : B.Parts) (Q : Law (Shuffle P.color)) (k : ℕ)
    (h τ ε δ : ℝ) {α : ℝ} (a : 0 < α) :
    Q.prob (conditionalFailure D E Λ P k h τ ε δ α) ≤
      LocalLimit.chance P Q (P.jointFailure D E Λ k h τ ε δ) / min α 1 := by
  apply (le_div_iff₀' (lt_min a zero_lt_one)).mpr
  unfold LocalLimit.chance
  refine Law.markov Q (fun _ => measureReal_nonneg) _ ?_
  rintro g (u|u)
  · simp [jointFailure,u]
  refine le_trans ((min_le_left _ _).trans u.le) ?_
  exact measureReal_mono (fun _ v => Or.inr v)

include c r in
theorem conditional_windows :
    ∃ h τ : ℕ → ℝ, Antitone h ∧ Antitone τ ∧ Tendsto h atTop (𝓝 0) ∧
      Tendsto τ atTop (𝓝 0) ∧ (∀ n, 0 < h n ∧ 0 < τ n) ∧
      ∀ i : Option B.Base ⊕ Unit, ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      ∀ α : ℝ, 0 < α → Tendsto (fun P : B.Parts => (graphLaw E i P).prob
        (conditionalFailure D E Λ P k (h P.N) (τ P.N) ε (δ P.N) α)) (large B) (𝓝 0) := by
  obtain ⟨h,τ,b,d,f,y,p,v⟩ := joint_windows D E Λ c r
  refine ⟨h,τ,b,d,f,y,p,fun i k ε e δ q α a => ?_⟩
  have t : Tendsto (fun P : B.Parts => LocalLimit.chance P (graphLaw E i P)
      (P.jointFailure D E Λ k (h P.N) (τ P.N) ε (δ P.N))) (large B) (𝓝 0) := by
    have m := v k ε e δ q
    rcases i with (_|R)|_
    · exact m.1
    · exact m.2.2 R
    · exact m.2.1
  have z := t.div_const (min α 1)
  rw [zero_div] at z
  exact squeeze_zero (fun P => Law.prob_nonneg _ _)
    (fun P => conditional_bound D E Λ P _ k _ _ _ _ a) z

end Types.Parts.EverySize
end GaussianWave

end
