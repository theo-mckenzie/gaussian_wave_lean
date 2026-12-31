import GaussianWave.WindowLimits
import GaussianWave.UniformCovariance

/-! Exact multiplicity constant in the Euclidean ball estimate. A label
appearing at several tree coordinates is counted at each occurrence. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace Types.Parts
open Config.Numbering Superposition Sampling Region
variable (D : TypedTree B V) (E : Expanding B) (k : ℕ)
    (P : B.Parts) (g : Shuffle P.color) (f : P.Site → ℝ)

def ballType (i : I) (j : Fin (card (region D E k i))) :=
  D.ty (orderOfSet (region D E k i) j)

def ballCount (i j : I) := Counting.count (ballType D E k i) j

theorem types_present (B : Types I) : (Finset.univ : Finset I).Nonempty := by
  by_contra h
  have q := B.normalized
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at q
  exact zero_ne_one q

def ballConstant := Finset.univ.sup' (types_present B)
    (fun j => (B.w j)⁻¹ * ∑ i, B.w i * (ballCount D E k i j : ℝ))

theorem constant_bound (j : I) :
    ∑ i, B.w i * (ballCount D E k i j : ℝ) ≤ B.w j * ballConstant D E k := by
  rw [← inv_mul_le_iff₀ (B.positive j)]
  exact Finset.le_sup' (f := fun j => (B.w j)⁻¹ * ∑ i, B.w i * (ballCount D E k i j : ℝ))
    (Finset.mem_univ _)

theorem ballConstant_nonneg : 0 ≤ ballConstant D E k := by
  obtain ⟨j,_⟩ := types_present B
  exact nonneg_of_mul_nonneg_right ((Finset.sum_nonneg (fun i _ =>
    mul_nonneg (B.positive _).le (Nat.cast_nonneg _))).trans (constant_bound D E k j)) (B.positive j)

def typePower (j : I) := P.fiberMean j (fun x => f x ^ 2)

theorem typePower_nonneg (j : I) : 0 ≤ P.typePower f j := by
  unfold typePower fiberMean
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem power_average : ∑ i, B.w i * P.typePower f i = P.squareMean f := by
  rw [squareMean,roots,Law.mean_uniform,P.sites,Fintype.sum_sigma,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have a := B.positive i
  have b : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  rw [typePower,fiberMean,P.ratio]
  field_simp

theorem ball_coordinate (i : I) (j : Fin (card (region D E k i))) :
    (Law.uniform (P.fresh_total D E k i)).mean (fun z => P.freshBall D E k i g f z j ^ 2) =
      P.typePower f (ballType D E k i j) := by
  haveI := D.countable
  obtain ⟨X,u⟩ := invariant_realization (D := D) g f E
  let F : Vec (card (region D E k i)) → ℝ := fun z => z j ^ 2
  have a : (∫ z, F z ∂(P.empirical D E g f k i : Measure _)) =
      (Law.uniform (P.fresh_total D E k i)).mean (fun z => P.freshBall D E k i g f z j ^ 2) :=
    uniform_integral _ _ F
  rw [←a,u]
  change (∫ z, F z ∂regionLaw X (region D E k i)) = _
  rw [reg_eq,integral_map (measurable_restrictLabels _).aemeasurable
    (show Measurable F from by unfold F;fun_prop).aestronglyMeasurable]
  exact empirical_root_exact D E u (orderOfSet _ j) (fun x => x^2) (by fun_prop)

theorem type_power (i : I) :
    (Law.uniform (P.fresh_total D E k i)).mean (fun z =>
      ∑ j, P.freshBall D E k i g f z j ^ 2) =
      ∑ j, ballCount D E k i j * P.typePower f j := by
  have d := map_sum (Law.uniform (P.fresh_total D E k i)).mean
    (fun j z => P.freshBall D E k i g f z j ^ 2) Finset.univ
  simp only [P.ball_coordinate D E k g f] at d
  rw [← Fintype.sum_fiberwise (ballType D E k i)
    (fun j => P.typePower f (ballType D E k i j))] at d
  refine Eq.trans (congrArg (Law.uniform (P.fresh_total D E k i)).mean ?_) (d.trans ?_)
  · ext z;rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [show ∀ x : {x // ballType D E k i x = j}, ballType D E k i x = j from fun x => x.property]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold ballCount Counting.count
  exact congrArg (fun n : ℕ => (n:ℝ) * P.typePower f j) same_card

theorem ball_multiplicity :
    ∑ i, B.w i * (Law.uniform (P.fresh_total D E k i)).mean (fun z =>
      ∑ j, P.freshBall D E k i g f z j ^ 2) ≤ ballConstant D E k * P.squareMean f := by
  simp_rw [type_power,Finset.mul_sum]
  rw [Finset.sum_comm,← power_average,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simp_rw [← mul_assoc,← Finset.sum_mul]
  rw [mul_comm (ballConstant D E k)]
  exact mul_le_mul_of_nonneg_right (constant_bound D E k j) (P.typePower_nonneg f j)

end Types.Parts
end GaussianWave

end

/-! Sharp Euclidean Lipschitz constants for the empirical test in the
superposition argument, before and after projection. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

namespace Types.Parts
open Config.Numbering Superposition Sampling Region
variable (D : TypedTree B V) (E : Expanding B) (k : ℕ)
    (P : B.Parts) (g : Shuffle P.color) (f : P.Site → ℝ)

theorem mean_sq_le {J : Type} [Fintype J] (Q : Law J) (r : J → ℝ) :
    Q.mean r ^ 2 ≤ Q.mean (fun j => r j ^ 2) := by
  have v := Q.mean_nonneg (f := fun j => (r j - Q.mean r)^2) (fun j => sq_nonneg _)
  simp only [sub_sq,Law.mean_add,Law.mean_sub,Law.mean_mul_const,Law.mean_const_mul,
    Law.avg_const] at v
  nlinarith

abbrev BallTest := (i : I) → Vec (card (region D E k i)) → ℝ

variable (F : BallTest D E k) {L : ℝ} (l : 0 ≤ L)
    (h : ∀ i u v, |F i u - F i v| ≤ L * Real.sqrt (∑ j, (u j-v j)^2))

def spatial :=
  ∑ i, B.w i * (Law.uniform (P.fresh_total D E k i)).mean
    (fun z => F i (P.freshBall D E k i g f z))

theorem spatial_integral :
    P.spatial D E k g f F = ∑ i, B.w i *
      ∫ z, F i z ∂(P.empirical D E g f k i : Measure _) := by
  simp only [spatial,empirical,freshObserved,uniform_integral]

include h in
theorem spatial_square (v : P.Site → ℝ) :
    (P.spatial D E k g f F - P.spatial D E k g v F)^2 ≤
      L^2 * (ballConstant D E k * P.squareMean (f-v)) := by
  let Q (i : I) := Law.uniform (P.fresh_total D E k i)
  let r (i : I) (j : Fin (P.n i) × P.FreshTable D E k i) := F i (P.freshBall D E k i g f j) - F i (P.freshBall D E k i g v j)
  have a : P.spatial D E k g f F - P.spatial D E k g v F =
      (TypedTree.rootWeights (B := B)).mean (fun i => (Q i).mean (r i)) := by
    simp only [r,Law.mean_sub]
    rfl
  rw [a]
  apply (mean_sq_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (P.ball_multiplicity D E k g (f-v)) (sq_nonneg L))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (L^2)]
  apply mul_le_mul_of_nonneg_left _ (B.positive i).le
  apply (mean_sq_le _ _).trans
  rw [←Law.mean_const_mul]
  apply Law.mono
  intro j
  have u := pow_le_pow_left₀ (abs_nonneg _) (h i (P.freshBall D E k i g f j)
    (P.freshBall D E k i g v j)) 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at u
  exact u

include l h in
theorem spatial_lipschitz (v : P.Site → ℝ) :
    |P.spatial D E k g f F - P.spatial D E k g v F| ≤
      L * Real.sqrt (ballConstant D E k / P.N) * length₂ (f-v) := by
  have u := ballConstant_nonneg D E k
  have r := P.spatial_square D E k g f F h v
  rw [squareMean_eq] at r
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg l (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (Superposition.energy_nonneg _)]
  exact r.trans_eq (by ring)

theorem projection_difference (v : P.Site → ℝ) (a b : ℝ) :
    P.squareMean (P.sampleGaussian g (a-b) (a+b) f - P.sampleGaussian g (a-b) (a+b) v) ≤
    Superposition.energy (f-v) / ((P.proj g (a-b) (a+b)).rank : ℝ) := by
  let M := P.proj g (a-b) (a+b)
  have r : 0 < (P.N : ℝ) := Nat.cast_pos.mpr P.size
  rw [squareMean_eq,sampleGaussian,Superposition.labels,← mulVec_sub,smul_mulVec,Superposition.energy_smul,
    Real.sq_sqrt (by positivity),div_le_iff₀ r]
  calc
    _ ≤ ((P.N:ℝ) / M.rank) * Superposition.energy (f-v) :=
      mul_le_mul_of_nonneg_left (P.window_bessel g a b _) (by positivity)
    _ = _ := by unfold M;ring

include l h in
theorem gaussian_lipschitz (v : P.Site → ℝ) (a b : ℝ) :
    |P.spatial D E k g (P.sampleGaussian g (a-b) (a+b) f) F -
     P.spatial D E k g (P.sampleGaussian g (a-b) (a+b) v) F| ≤
    L * Real.sqrt (ballConstant D E k / (P.proj g (a-b) (a+b)).rank) * length₂ (f-v) := by
  have u := ballConstant_nonneg D E k
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg l (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (Superposition.energy_nonneg _)]
  refine (P.spatial_square D E k g _ F h _).trans ?_
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (P.projection_difference g f v a b) u) (sq_nonneg L)).trans_eq
  ring

end Types.Parts
end GaussianWave

end

/-! Exponential tilting of a real standard Gaussian square. -/
noncomputable section
namespace GaussianWave.Superposition
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Real Eigenbasis
open scoped Classical

def tilt (v : ℝ) := (v-1)/(2*v)

theorem square_mgf {v : ℝ} (h : 0 < v) :
    mgf (fun x : ℝ => x^2) (gaussianReal 0 1) (tilt v) = √v := by
  rw [mgf,integral_gaussianReal_eq_integral_smul one_ne_zero]
  have d (x : ℝ) : gaussianPDFReal 0 1 x • exp (tilt v * x^2) =
      (√(2 * π))⁻¹ * exp (-(1/(2*v)) * x^2) := by
    rw [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_one,mul_assoc,← Real.exp_add]
    congr 2
    unfold tilt
    field_simp
    ring
  simp_rw [d]
  rw [integral_const_mul,integral_gaussian,show π / (1/(2*v)) = (2*π)*v by field_simp,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * π),inv_mul_cancel_left₀ (by positivity)]

variable {J : Type} [Fintype J] (S : Finset J)
theorem sumSq_mgf {v : ℝ} (h : 0 < v) :
    mgf (sumSq S) (iid J) (tilt v) = (√v)^S.card := by
  let X (i : J) (ξ : J → ℝ) := ξ i ^ 2
  have p : iIndepFun X (iid J) :=
    iIndepFun_pi (μ := fun _ : J => gaussianReal 0 1) (X := fun _ x => x^2)
      (fun _ => (by fun_prop : Measurable _).aemeasurable)
  have b (i : J) : mgf (X i) (iid J) (tilt v) = √v := by
    have a := measurePreserving_eval (fun _ : J => gaussianReal 0 1) i
    have q := square_mgf h
    rw [← a.map_eq,mgf_map a.measurable.aemeasurable
      (by apply Measurable.aestronglyMeasurable;fun_prop)] at q
    exact q
  have e : sumSq S = ∑ j ∈ S, X j := by
    funext ξ
    rw [Finset.sum_apply]
    rfl
  rw [e,p.mgf_sum (fun i => by unfold X;fun_prop)]
  simp only [b,Finset.prod_const]

theorem sumSq_integrable {v : ℝ} (h : 0 < v) :
    Integrable (fun ξ => exp (tilt v * sumSq S ξ)) (iid J) := by
  by_contra u
  have d := mgf_undef u
  rw [sumSq_mgf S h] at d
  exact (by positivity : 0 < (√v)^S.card).ne' d

end GaussianWave.Superposition

end

/-! A uniform exponential tail for the sum of independent Gaussian squares.
We use a two-sided Chernoff bound, including both endpoints of the tail. -/
noncomputable section
namespace GaussianWave.Superposition
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Real Eigenbasis
open scoped Classical

theorem tilt_bound (n : ℕ) {v : ℝ} (p : 0 < v) (q : v ≤ 2) :
    exp (-tilt v * (n * v)) * (√v)^n ≤ exp (-(n:ℝ)*(v-1)^2/18) := by
  have a := Real.sqrt_pos.mpr p
  have b := Real.sq_sqrt p.le
  have d : (√v+1)^2 ≤ 9 := by nlinarith
  have k : (v-1)^2 ≤ 9*(√v-1)^2 := by
    rw [show v-1 = (√v+1)*(√v-1) by nlinarith,mul_pow]
    exact mul_le_mul_of_nonneg_right d (sq_nonneg _)
  have t : -(v-1)/2 + log (√v) ≤ -(v-1)^2/18 := by
    nlinarith [Real.log_le_sub_one_of_pos a]
  have z : -tilt v * (n * v) = n * (-(v-1)/2) := by unfold tilt;field_simp
  rw [z,← Real.exp_log a,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) n)]

variable {J : Type} [Fintype J] (S : Finset J)
theorem chi_square {u : ℝ} (p : 0 < u) (q : u < 1) :
    (iid J).real {ξ | S.card * u ≤ |sumSq S ξ - S.card|} ≤
      2 * exp (-(S.card:ℝ)*u^2/18) := by
  have a : 0 < 1+u := by linarith
  have b : 0 < 1-u := by linarith
  have v := measure_ge_le_exp_mul_mgf (S.card * (1+u))
    (show 0 ≤ tilt (1+u) from div_nonneg (by linarith) (by positivity)) (sumSq_integrable S a)
  have w := measure_le_le_exp_mul_mgf (S.card * (1-u))
    (show tilt (1-u) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    (sumSq_integrable S b)
  rw [sumSq_mgf S a] at v
  rw [sumSq_mgf S b] at w
  have i := v.trans (tilt_bound _ a (by linarith))
  have j := w.trans (tilt_bound _ b (by linarith))
  rw [show 1+u-1 = u by ring] at i
  rw [show 1-u-1 = -u by ring,neg_sq] at j
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add i j))
  intro ξ h
  change (S.card : ℝ)*u ≤ |sumSq S ξ - S.card| at h
  rcases le_abs.mp h with l|l
  · left; simp only [mem_setOf]; linarith
  · right; simp only [mem_setOf]; linarith

variable [DecidableEq J] {M : Matrix J J ℝ} (h : M.IsHermitian) (a b : ℝ)

theorem projected_tail {u : ℝ} (p : 0 < u) (q : u < 1) :
    (iid J).real {ξ | (band h a b).rank * u ≤
      |energy (band h a b *ᵥ ξ) - (band h a b).rank|} ≤
      2 * exp (-((band h a b).rank:ℝ)*u^2/18) := by
  let T := block h a b
  let A := {ξ : J → ℝ | T.card * u ≤ |sumSq T ξ - T.card|}
  have m : MeasurableSet A := by
    unfold A
    exact measurableSet_le measurable_const (by unfold sumSq; fun_prop)
  simp_rw [band_energy,band_rank]
  change (iid J).real (rotate h ⁻¹' A) ≤ _
  rw [Measure.real,← Measure.map_apply (rotate_iid h).measurable m,(rotate_iid h).map_eq]
  exact chi_square T p q

theorem raw_tail (r : 0 < (band h a b).rank) {u : ℝ} (p : 0 < u) (q : u < 1) :
    (iid J).real {ξ | u ≤ |energy (raw (band h a b) ξ) - 1|} ≤
      2 * exp (-((band h a b).rank:ℝ)*u^2/18) := by
  refine (measureReal_mono ?_).trans (projected_tail h a b p q)
  intro ξ t
  have l : 0 < ((band h a b).rank : ℝ) := Nat.cast_pos.mpr r
  simp only [mem_setOf,raw,energy_smul,inv_pow,Real.sq_sqrt l.le,← div_eq_inv_mul] at t
  rw [div_sub_one l.ne',abs_div,abs_of_pos l,le_div_iff₀ l,mul_comm] at t
  exact t

end GaussianWave.Superposition

end

/-! Counting distinct projections by two one-sided counts. Repetitions
of eigenvalues and closed lower endpoints are handled explicitly. -/
noncomputable section
namespace GaussianWave.Superposition
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Real Eigenbasis
open scoped Classical

open Fintype IntervalApprox
variable {J : Type} [Fintype J] [DecidableEq J] {M : Matrix J J ℝ}
    (h : M.IsHermitian)

abbrev Code (J : Type) [Fintype J] := Fin (card J+1) × Fin (card J+1)

def below (t : ℝ) := Finset.univ.filter (fun j => h.eigenvalues j < t)
def through (t : ℝ) := Finset.univ.filter (fun j => h.eigenvalues j ≤ t)
def intervalCode (a b : ℝ) : Code J :=
  (⟨(below h a).card,Nat.lt_succ_of_le (Finset.card_le_univ _)⟩,
   ⟨(through h b).card,Nat.lt_succ_of_le (Finset.card_le_univ _)⟩)

omit [Fintype J] [DecidableEq J] in
theorem count_injective (f : ℝ → Finset J) (m : Monotone f) {s t : ℝ}
    (e : (f s).card = (f t).card) : f s = f t := by
  rcases le_total s t with a|a
  · exact Finset.eq_of_subset_of_card_le (m a) e.ge
  · exact (Finset.eq_of_subset_of_card_le (m a) e.le).symm

theorem band_code {a b u v : ℝ} (e : intervalCode h a b = intervalCode h u v) :
    band h a b = band h u v := by
  have j := count_injective (below h)
    (fun _ _ g => Finset.monotone_filter_right _ (fun _ p => lt_of_lt_of_le p g))
    (show (below h a).card = (below h u).card from congrArg (fun z => z.1.val) e)
  have k := count_injective (through h)
    (fun _ _ g => Finset.monotone_filter_right _ (fun _ p => le_trans p g))
    (show (through h b).card = (through h v).card from congrArg (fun z => z.2.val) e)
  have l (i : J) : h.eigenvalues i ∈ Icc a b ↔ h.eigenvalues i ∈ Icc u v := by
    have r : i ∈ below h a ↔ i ∈ below h u := by rw [j]
    have s : i ∈ through h b ↔ i ∈ through h v := by rw [k]
    simp only [below,through,Finset.mem_filter,Finset.mem_univ,true_and] at r s
    simpa only [not_lt,mem_Icc] using and_congr (not_congr r) s
  unfold band
  rw [Eigenbasis.apply,Eigenbasis.apply]
  simp only [mask,l]

def bands (m : ℕ) := {P : Matrix J J ℝ | ∃ a b, band h a b = P ∧ m ≤ P.rank}

theorem bands_count (m : ℕ) :
    (bands h m).Finite ∧ (bands h m).ncard ≤ (card J+1)^2 := by
  have d : ∀ P ∈ bands h m, ∃ a b, band h a b = P :=
    fun _ ⟨a,b,p,_⟩ => ⟨a,b,p⟩
  choose! l r u using d
  let f := fun P => intervalCode h (l P) (r P)
  have p : Set.MapsTo f (bands h m) univ := fun _ _ => trivial
  have q : Set.InjOn f (bands h m) := fun P t Q s e =>
    (u P t).symm.trans ((band_code h e).trans (u Q s))
  refine ⟨Set.Finite.of_injOn p q (finite_univ),?_⟩
  have z := Set.ncard_le_ncard_of_injOn f p q
  simpa only [Code,ncard_univ,Nat.card_eq_fintype_card,card_prod,card_fin,sq] using z

theorem all_norms {m : ℕ} (r : 0 < m) {u : ℝ} (p : 0 < u) (q : u < 1) :
    (iid J).real {ξ | ∃ a b : ℝ, m ≤ (band h a b).rank ∧
      u ≤ |energy (raw (band h a b) ξ) - 1|} ≤
    ((card J:ℝ)+1)^2 * (2 * exp (-(m:ℝ)*u^2/18)) := by
  obtain ⟨f,v⟩ := bands_count h m
  rw [ncard_eq_toFinset_card _ f] at v
  let A (P : Matrix J J ℝ) := {ξ | u ≤ |energy (raw P ξ) - 1|}
  have b (P : Matrix J J ℝ) (t : P ∈ f.toFinset) :
      (iid J).real (A P) ≤ 2 * exp (-(m:ℝ)*u^2/18) := by
    obtain ⟨a,b,rfl,y⟩ := f.mem_toFinset.mp t
    refine (raw_tail h a b (r.trans_le y) p q).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr y)) (sq_nonneg _))
        (by norm_num))) (by norm_num)
  refine (measureReal_mono ?_).trans ((measureReal_biUnion_finset_le f.toFinset A).trans
    ((Finset.sum_le_sum b).trans ?_))
  · rintro ξ ⟨a,b,t,x⟩
    exact mem_iUnion₂.mpr ⟨band h a b,f.mem_toFinset.mpr ⟨a,b,rfl,t⟩,x⟩
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v) (by positivity)

end GaussianWave.Superposition

end

/-! A Householder reflection exchanging two vectors of equal length
in a real spectral subspace and fixing its orthogonal complement. -/
noncomputable section
namespace GaussianWave.Superposition
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Eigenbasis
open scoped Classical
variable {J : Type} [Fintype J] [DecidableEq J] {P : Matrix J J ℝ}

def reflector (v : J → ℝ) : Matrix J J ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v

theorem reflect_symm (v : J → ℝ) : (reflector v)ᵀ = reflector v := by
  rw [reflector,transpose_sub,transpose_one,transpose_smul,transpose_vecMulVec]

theorem reflect_square (v : J → ℝ) : reflector v * reflector v = 1 := by
  by_cases e : v ⬝ᵥ v = 0
  · simp [reflector,e]
  let c : ℝ := 2 / (v ⬝ᵥ v)
  let W := vecMulVec v v
  have d : (c • W) * (c • W) = c • W + c • W := by
    rw [Matrix.smul_mul,Matrix.mul_smul,show W * W = (v ⬝ᵥ v) • W from
      (vecMulVec_mul_vecMulVec v v v v).trans (vecMulVec_smul _ _ _),
      smul_smul,smul_smul,← add_smul]
    congr 1
    unfold c
    field_simp
    ring
  change (1 - c • W) * (1 - c • W) = 1
  rw [sub_mul,one_mul,mul_sub,mul_one,d]
  abel

def reflection (v : J → ℝ) : unitaryGroup J ℝ :=
  ⟨reflector v,by
    have s : star (reflector v) = reflector v := by
      rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,reflect_symm]
    exact ⟨by rw [s,reflect_square],by rw [s,reflect_square]⟩⟩

theorem reflect_preserves (s : Pᵀ = P) (v : J → ℝ) (f : P *ᵥ v = v) :
    (reflection v).val * P * (reflection v).valᵀ = P := by
  have a : v ᵥ* P = v := by rw [← mulVec_transpose,s,f]
  have b : reflector v * P = P * reflector v := by
    rw [reflector,sub_mul,mul_sub,mul_one,one_mul,Matrix.smul_mul,Matrix.mul_smul,
      vecMulVec_mul,mul_vecMulVec,a,f]
  change reflector v * P * (reflector v)ᵀ = P
  rw [reflect_symm,b,mul_assoc,reflect_square,mul_one]

theorem exchange (x y : J → ℝ) (l : length₂ x = length₂ y) :
    reflector (x-y) *ᵥ x = y := by
  by_cases b : x = y
  · simp [b,reflector]
  let v := x-y
  have t : v ⬝ᵥ v ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr b)
  have j : x ⬝ᵥ x = y ⬝ᵥ y := by
    have k := (length_square x).symm.trans ((congrArg (·^2) l).trans (length_square y))
    simpa only [energy,pow_two,dotProduct] using k
  have d : 2 / (v ⬝ᵥ v) * (v ⬝ᵥ x) = 1 := by
    rw [div_mul_eq_mul_div,div_eq_one_iff_eq t]
    unfold v
    simp only [sub_dotProduct,dotProduct_sub,dotProduct_comm y x,j]
    ring
  have w : vecMulVec v v *ᵥ x = (v ⬝ᵥ x) • v := by
    rw [vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  change reflector v *ᵥ x = y
  rw [reflector,sub_mulVec,one_mulVec,smul_mulVec,w,smul_smul,d,one_smul]
  exact sub_sub_cancel _ _

end GaussianWave.Superposition

end

/-! Uniqueness on the unit sphere of any real orthogonal projection.
Reflection invariance makes the characteristic function radial there.
Averaging it against a second invariant law and swapping the integrals
identifies the two probability measures, including in rank one. -/
noncomputable section
namespace GaussianWave.Superposition
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Eigenbasis
open scoped Classical
variable {J : Type} [Fintype J] [DecidableEq J] {P : Matrix J J ℝ}

def plane (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

variable {μ ν : Measure (J → ℝ)} (s : Pᵀ = P) (p : P * P = P)
    (a : HaarOn P μ) (b : HaarOn P ν)
include s p a

theorem integrate_direction (v y : J → ℝ) (u : length₂ y = 1) (t : P *ᵥ y = y) :
    (∫ x, plane (v ⬝ᵥ x) ∂μ) =
      ∫ x, plane (length₂ (P *ᵥ v) * (y ⬝ᵥ x)) ∂μ := by
  let z := P *ᵥ v
  let w := length₂ z • y
  have r : length₂ z = length₂ w := by
    rw [show w = _ from rfl,length_smul,u,mul_one,abs_of_nonneg (show 0 ≤ length₂ z from Real.sqrt_nonneg _)]
  have e : P *ᵥ (z-w) = z-w := by
    unfold w z
    rw [mulVec_sub,mulVec_mulVec,p,mulVec_smul,t]
  have m := a.2.2 (reflection (z-w)) (reflect_preserves s _ e)
  have j : (∫ x, plane (v ⬝ᵥ x) ∂μ) = ∫ x, plane (z ⬝ᵥ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [a.2.1] with x h
    exact congrArg plane (show v ⬝ᵥ x = z ⬝ᵥ x from by
      unfold z;conv_lhs => rw [← h.2,dotProduct_mulVec,← mulVec_transpose,s])
  rw [j,← m,integral_map (continuous_applyMatrix _).measurable.aemeasurable
    (by apply Measurable.aestronglyMeasurable;unfold plane dotProduct;fun_prop),m]
  apply integral_congr_ae
  filter_upwards with x
  rw [dotProduct_mulVec,← mulVec_transpose]
  change plane ((reflector (z-w))ᵀ *ᵥ z ⬝ᵥ x) = _
  rw [reflect_symm,exchange _ _ r]
  unfold w
  rw [smul_dotProduct]
  rfl

include b in
theorem haar_unique : μ = ν := by
  haveI := a.1
  haveI := b.1
  apply Measure.ext_of_charFunDual
  funext L
  let v := fun i => L (Pi.single i 1)
  have l (x : J → ℝ) : L x = v ⬝ᵥ x := by
    have e : ∑ i, x i • (Pi.single i (1:ℝ) : J → ℝ) = x := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [←e,map_sum]
    simp only [map_smul,v,dotProduct,smul_eq_mul,mul_comm]
  rw [charFunDual_apply,charFunDual_apply]
  simp_rw [l]
  let F := fun (y x : J → ℝ) => plane (length₂ (P *ᵥ v) * (y ⬝ᵥ x))
  have i : Integrable (Function.uncurry F) (ν.prod μ) := by
    apply Integrable.of_bound _ 1
    · exact .of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry F plane dotProduct
    fun_prop
  let f := fun x => plane (v ⬝ᵥ x)
  calc
    (∫ x, f x ∂μ) = ∫ y, ∫ x, F y x ∂μ ∂ν := by
      have d : (∫ _ : J → ℝ, (∫ x, f x ∂μ) ∂ν) = ∫ x, f x ∂μ := by simp
      refine d.symm.trans (integral_congr_ae ?_)
      filter_upwards [b.2.1] with y h
      exact integrate_direction s p a v y h.1 h.2
    _ = ∫ x, ∫ y, F y x ∂ν ∂μ := integral_integral_swap (f := F) i
    _ = ∫ y, f y ∂ν := by
      have d : (∫ _ : J → ℝ, (∫ y, f y ∂ν) ∂μ) = ∫ y, f y ∂ν := by simp
      refine Eq.trans (integral_congr_ae ?_) d
      filter_upwards [a.2.1] with x h
      rw [show (∫ y, f y ∂ν) = _ from integrate_direction s p b v x h.1 h.2]
      exact integral_congr_ae (.of_forall fun y => by simp only [F,dotProduct_comm y x])

omit s p a in
theorem haar_iff {M : Matrix J J ℝ} (h : M.IsHermitian) (l r : ℝ)
    (m : 0 < (band h l r).rank) :
    HaarOn (band h l r) μ ↔ μ = (iid J).map (fun ξ => unitDir (raw (band h l r) ξ)) :=
  ⟨fun q => haar_unique (band_symm h l r) (band_idem h l r) q (raw_normalized h l r m),
   fun e => e.symm ▸ raw_normalized h l r m⟩

end GaussianWave.Superposition

end
