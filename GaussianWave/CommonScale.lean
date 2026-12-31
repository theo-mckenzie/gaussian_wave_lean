import GaussianWave.DegreeMatrix

/-! Bounded Lipschitz cosine probes for the conditional single-scale
transfer. The normalization is undone when the expectation is read. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant
open scoped NNReal ENNReal
open Region
namespace SingleScale

theorem gaussian_cos (b : ℝ≥0) (t : ℝ) :
    (∫ x, Real.cos (t*x) ∂gaussianReal 0 b) = Real.exp (-((b:ℝ) * t^2)/2) := by
  let f (x : ℝ) := Complex.exp ((t:ℂ) * x * Complex.I)
  have j : Integrable f (gaussianReal 0 b) :=
    .of_bound (by unfold f; fun_prop) 1 (.of_forall fun x => by
      rw [show f x = Complex.exp (↑(t*x) * Complex.I) from by simp [f],
        Complex.norm_exp_ofReal_mul_I])
  have a (x) : Real.cos (t*x) = RCLike.re (f x) := by
    rw [← Complex.exp_ofReal_mul_I_re,Complex.ofReal_mul]
    rfl
  simp_rw [a]
  rw [integral_re j,show (∫ x, f x ∂gaussianReal 0 b) =
    charFun (gaussianReal 0 b) t from (charFun_apply_real t).symm,charFun_gaussianReal]
  have e : (t:ℂ) * (↑(0:ℝ)) * Complex.I - ↑(b:ℝ) * ↑t ^ 2 / 2 =
      Complex.ofReal (-((b:ℝ) * t^2)/2) := by push_cast; ring
  rw [e,← Complex.ofReal_exp]
  rfl

theorem cos_dist (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x-y| := by
  rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num))
    Real.abs_sin_le_abs (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

def cosine (i : I) (t : ℝ) : RootTest I where
  read j x := if j = i then (1 + Real.cos (t*x))/(2+|t|) else 0
  range j x := by
    split
    · have v := abs_le.mp (Real.abs_cos_le_one (t*x))
      exact ⟨div_nonneg (by linarith) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [abs_nonneg t])⟩
    exact ⟨le_rfl,zero_le_one⟩
  diff j x y := by
    split
    · rw [Real.dist_eq,Real.dist_eq,← sub_div,add_sub_add_left_eq_sub,
        abs_div,abs_of_pos (by positivity : 0 < 2 + |t|),div_le_iff₀ (by positivity)]
      apply (cos_dist _ _).trans
      rw [← mul_sub,abs_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      linarith
    rw [dist_self]
    exact dist_nonneg

def varianceAt (l : ℝ) (i : I) :=
  D.covariance l (D.root E i) (D.root E i) / normalizer D E l

theorem variance_pos {l : ℝ} (r : D.IsRegular l) (i : I) :
    0 < varianceAt D E l i :=
  div_pos (TypedTree.StarKernel.positive (r.star_kernel E) E _) (normalizer_pos D E r)

theorem root_law {l : ℝ} (r : D.IsRegular l) (s : ℝ) (i : I) :
    (waveProfile D E l s 0 i : Measure (Vec (card (region D E 0 i)))).map (fun z => z (centerIndex D E 0 i)) =
      gaussianReal 0 (s^2 * varianceAt D E l i).toNNReal := by
  obtain ⟨v,g⟩ := wave_cov D E r s 0 i
  let m := centerIndex D E 0 i
  have a := v.gaussian_projection (Pi.single m 1)
  rw [single_dotProduct,one_mul,Matrix.mulVec_single_one] at a
  have u : label (Pi.single m (1:ℝ)) = fun z => z m := by
    funext z
    rw [label,single_dotProduct,one_mul]
  rw [u] at a
  have e : (profileCov D E l s 0 i).col m m = s^2 * varianceAt D E l i := by
    simp only [profileCov,Matrix.col_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
      m,centerIndex,orderOfSet,Equiv.symm_apply_apply,varianceAt]
    rw [mul_pow,inv_pow,Real.sq_sqrt (normalizer_pos D E r).le]
    ring
  rw [e] at a
  exact a

end SingleScale
end Types.Parts
end GaussianWave

end

/-! The first and second moments of exp(−s²) from one root type. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant
open scoped NNReal ENNReal
open Region
namespace SingleScale

def factor (B : Types I) (i : I) (t : ℝ) := (2 + |t|) / B.w i

theorem factor_pos (B : Types I) (i : I) (t : ℝ) :
    0 < factor B i t := div_pos (by positivity) (B.positive i)

def moment (i : I) (t : ℝ) (L : Profiles D E) :=
  factor B i t * rootValue D E 0 (cosine i t) L - 1

theorem moment_control (i : I) (t : ℝ) (L M : Profiles D E) :
    |moment D E i t L - moment D E i t M| ≤
      (2 * factor B i t) * localDistance D E L M := by
  rw [moment,moment,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (factor_pos _ _ _),
    mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (root_local D E _ L M) (factor_pos _ _ _).le

variable {J : Type} [Fintype J] (Q : Law J) (L : J → Profiles D E)
attribute [local instance] markedMetric markedBorel
attribute [local instance 2000] markedSpace

theorem moment_mixture (i : I) (t : ℝ) :
    moment D E i t (mixture D E Q L) = Q.mean (fun j => moment D E i t (L j)) := by
  unfold moment rootValue
  rw [mixture_value]
  have h (f : J → ℝ) (a : ℝ) :
      Q.mean (fun j => a * f j - 1) = a * Q.mean f - 1 := by
    change Q.mean (a • f - fun _ => 1) = _
    rw [map_sub,map_smul,Q.avg_const,smul_eq_mul]
  exact (h _ _).symm

variable {l : ℝ} (r : D.IsRegular l)
include r in
theorem wave_moment (s : ℝ) (i : I) (t : ℝ) :
    moment D E i t (waveProfile D E l s) = Real.exp (-(s^2 * varianceAt D E l i * t^2)/2) := by
  let T := Vec (card (region D E 0 i))
  let μ : Measure T := (waveProfile D E l s 0 i : Measure T)
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (waveProfile D E l s 0 i : Measure T))
  let y := fun z : T => z (centerIndex D E 0 i)
  have m : Measurable y := measurable_pi_apply _
  have h : Integrable (fun z => Real.cos (t * y z)) μ :=
    .of_bound (by fun_prop) 1 (.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have c : (∫ z, Real.cos (t * y z) ∂μ) = Real.exp (-(s^2 * varianceAt D E l i * t^2)/2) := by
    rw [← integral_map (f := fun x : ℝ => Real.cos (t * x)) m.aemeasurable
      (by fun_prop),show μ.map y = _ from root_law D E r s i,gaussian_cos,
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg s) (variance_pos D E r i).le)]
  rw [moment,root_split,Finset.sum_eq_single i]
  · simp only [cosine,if_true]
    change factor B i t * (B.w i * ∫ z, (1 + Real.cos (t * y z))/(2+|t|) ∂μ) - 1 = _
    rw [integral_div,integral_add (integrable_const _) h,integral_const,measureReal_univ_eq_one,
      one_smul,c,factor]
    have := B.positive i
    have v : (0:ℝ) < 2 + |t| := by positivity
    field_simp
    ring
  · intro j _ n
    simp [cosine,n]
  · simp

def damping (s : ℝ) := Real.exp (-(s^2))

theorem damping_range (s : ℝ) : damping s ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩

def first (l : ℝ) (i : I) := Real.sqrt (2 / varianceAt D E l i)
def second (l : ℝ) (i : I) := 2 / Real.sqrt (varianceAt D E l i)

include r in
theorem two_moments (i : I) (s : ℝ) :
    moment D E i (first D E l i) (waveProfile D E l s) = damping s ∧
    moment D E i (second D E l i) (waveProfile D E l s) = (damping s)^2 := by
  have p := variance_pos D E r i
  rw [wave_moment D E r,wave_moment D E r,first,second,Real.sq_sqrt (by positivity),
    div_pow,Real.sq_sqrt p.le,damping,pow_two (Real.exp _),← Real.exp_add]
  constructor <;> congr 1 <;> field_simp
  ring

end SingleScale
end Types.Parts
end GaussianWave

end

/-! Quantitative identifiability of a single Gaussian scale in a
mixture. The scale can be zero and all bounds hold on each graph. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant
open scoped NNReal ENNReal
open Region
namespace SingleScale

variable {J : Type} [Fintype J] (Q : Law J) (L : J → Profiles D E)
    (a : J → ℝ) {l : ℝ} (r : D.IsRegular l)

theorem moment_error (i : I) (t : ℝ) (s : ℝ) (l : ℝ) :
    |Q.mean (fun j => moment D E i t (waveProfile D E l (a j))) -
      moment D E i t (waveProfile D E l s)| ≤ 2 * factor B i t *
      (Q.mean (fun j => localDistance D E (L j) (waveProfile D E l (a j))) +
        localDistance D E (mixture D E Q L) (waveProfile D E l s)) := by
  let f := fun j => moment D E i t (waveProfile D E l (a j))
  let y := fun j => moment D E i t (L j)
  have h : |Q.mean f - Q.mean y| ≤ 2 * factor B i t *
      Q.mean (fun j => localDistance D E (L j) (waveProfile D E l (a j))) := by
    rw [abs_sub_comm,← map_sub,← Q.mean_const_mul]
    exact (Q.avg_abs _).trans (Q.mono fun j =>
      moment_control D E i t (L j) (waveProfile D E l (a j)))
  have v := moment_control D E i t (mixture D E Q L) (waveProfile D E l s)
  rw [moment_mixture] at v
  rw [mul_add]
  exact (abs_sub_le _ (Q.mean y) _).trans (add_le_add h v)

theorem from_moments {x : J → ℝ} {d A C : ℝ} (p : d ∈ Icc (0:ℝ) 1)
    (u : |Q.mean x - d| ≤ A) (w : |Q.mean (fun j => (x j)^2) - d^2| ≤ C) :
    Q.mean (fun j => (x j - d)^2) ≤ C + 2*A := by
  have e (j) : (x j - d)^2 = (x j)^2 + d^2 - 2*d*x j := by ring
  simp_rw [e]
  rw [Q.mean_sub,Q.mean_add,Q.avg_const,Q.mean_const_mul]
  have t := (mul_le_mul_of_nonneg_left (abs_le.mp u).1 p.1)
  have a := (mul_le_of_le_one_left (le_trans (abs_nonneg _) u) p.2)
  linarith [(abs_le.mp w).2]

def penalty (l : ℝ) (i : I) :=
  2 * factor B i (second D E l i) + 2 * (2 * factor B i (first D E l i))

theorem penalty_pos (l : ℝ) (i : I) : 0 < penalty D E l i := by
  have := factor_pos B i (first D E l i)
  have := factor_pos B i (second D E l i)
  unfold penalty
  positivity

include r in
theorem damping_bound (i : I) (s : ℝ) :
    Q.mean (fun j => (damping (a j) - damping s)^2) ≤ penalty D E l i *
      (Q.mean (fun j => localDistance D E (L j) (waveProfile D E l (a j))) +
        localDistance D E (mixture D E Q L) (waveProfile D E l s)) := by
  have f := moment_error D E Q L a i (first D E l i) s l
  have g := moment_error D E Q L a i (second D E l i) s l
  simp_rw [fun b => (two_moments D E r i b).1] at f
  simp_rw [fun b => (two_moments D E r i b).2] at g
  apply (from_moments Q (x := fun j => damping (a j)) (damping_range s) f g).trans
  rw [penalty,add_mul,mul_assoc (2:ℝ) (2 * factor B i (first D E l i))]

theorem damping_injective : InjOn damping (Icc (0:ℝ) 1) := by
  intro x hx y hy t
  have e : x^2 = y^2 := neg_injective (Real.exp_injective t)
  nlinarith [hx.1,hy.1]

include r in
theorem exact_identification (i : I) (s : ℝ) (p : s ∈ Icc (0:ℝ) 1)
    (h : ∀ j, a j ∈ Icc (0:ℝ) 1)
    (e : mixture D E Q (fun j => waveProfile D E l (a j)) = waveProfile D E l s)
    (j : J) (w : 0 < Q.p j) : a j = s := by
  have t := damping_bound D E Q (fun j => waveProfile D E l (a j)) a r i s
  have z (X : Profiles D E) : localDistance D E X X = 0 := (allBalls D E).self X
  simp_rw [e,z,Q.avg_const,add_zero,mul_zero] at t
  apply damping_injective (h j) p
  by_contra q
  have u : 0 < Q.p j * (damping (a j) - damping s)^2 :=
    mul_pos w (sq_pos_of_ne_zero (sub_ne_zero.mpr q))
  exact t.not_gt (u.trans_le (Finset.single_le_sum
    (f := fun k => Q.p k * (damping (a k) - damping s)^2)
    (fun k _ => mul_nonneg (Q.nonneg k) (sq_nonneg _)) (Finset.mem_univ j)))

end SingleScale
end Types.Parts
end GaussianWave

end

/-! A common modulus controls squared scale error and the entire
local weak distance using the two bounded moments. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant
open scoped NNReal ENNReal
open Region
namespace SingleScale

variable {l : ℝ} (r : D.IsRegular l)

def gap (l : ℝ) (x : ℝ × ℝ) :=
  (x.1 - x.2)^2 + localDistance D E (waveProfile D E l x.1) (waveProfile D E l x.2)

include r in
theorem gap_modulus {ρ : ℝ} (p : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
      gap D E l (a,s) ≤ ρ + C * (damping a - damping s)^2 := by
  have u : Continuous (fun s => waveProfile D E l s) :=
    (joint_wave D E {l} (by simpa using r)).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => Set.mem_singleton _)
  have c : Continuous (gap D E l) := by
    have y : Continuous (fun p : ℝ × ℝ =>
        (waveProfile D E l p.1,waveProfile D E l p.2)) :=
      (u.comp continuous_fst).prodMk (u.comp continuous_snd)
    have w := (test_continuous D E).comp y
    simp only [Function.comp_def] at w
    unfold gap
    exact ((continuous_fst.sub continuous_snd).pow 2).add w
  let S := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩ {x | ρ ≤ gap D E l x}
  have k : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const c)
  let f := fun x : ℝ × ℝ => (damping x.1 - damping x.2)^2
  have t : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ ≤ f x := by
    by_cases b : S.Nonempty
    · obtain ⟨x,h,m⟩ := k.exists_isMinOn b (show Continuous f by unfold f damping; fun_prop).continuousOn
      refine ⟨f x,sq_pos_of_ne_zero (sub_ne_zero.mpr ?_),fun _ h => m h⟩
      intro y
      have e := damping_injective h.1.1 h.1.2 y
      have j : ρ ≤ gap D E l x := h.2
      rw [gap,e,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at j
      exact p.not_ge (j.trans_eq ((allBalls D E).self _))
    exact ⟨1,one_pos,fun x h => (b ⟨x,h⟩).elim⟩
  obtain ⟨δ,d,y⟩ := t
  refine ⟨3/δ,by positivity,fun a ha s hs => ?_⟩
  by_cases w : ρ ≤ gap D E l (a,s)
  · have z := mul_le_mul_of_nonneg_left (y (a,s) ⟨⟨ha,hs⟩,w⟩) (by positivity : 0 ≤ 3/δ)
    rw [div_mul_cancel₀ _ d.ne'] at z
    apply le_trans _ (z.trans (le_add_of_nonneg_left p.le))
    have g : (a-s)^2 ≤ 1 := by
      have v : a-s ≤ 1 := by linarith [ha.2,hs.1]
      have w : -1 ≤ a-s := by linarith [ha.1,hs.2]
      nlinarith
    exact (add_le_add g (distance_bound D E _ _)).trans (by norm_num)
  exact (le_of_not_ge w).trans (le_add_of_nonneg_right (by positivity))

def loss (l : ℝ) (s : ℝ) (L : Profiles D E) :=
  (optimalScale D E l L - s)^2 + localDistance D E L (waveProfile D E l s)

theorem loss_nonneg (l s : ℝ) (L : Profiles D E) : 0 ≤ loss D E l s L :=
  add_nonneg (sq_nonneg _) (local_nonneg _ _ _ _)

include r in
theorem average_bound {ρ : ℝ} (p : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : Type} [Fintype J] (Q : Law J) (L : J → Profiles D E) (s : ℝ), s ∈ Icc (0:ℝ) 1 →
    Q.mean (fun j => loss D E l s (L j)) ≤ ρ + C *
      (Q.mean (fun j => localDistance D E (L j) (scaledFamily D E L l j)) +
        localDistance D E (mixture D E Q L) (waveProfile D E l s)) := by
  obtain ⟨i,_⟩ := E.branch
  obtain ⟨K,k,u⟩ := gap_modulus D E r p
  have w := penalty_pos D E l i
  refine ⟨1+K*penalty D E l i,by positivity,?_⟩
  intro J _ Q L s hs
  let a := fun j => optimalScale D E l (L j)
  let n := fun j => localDistance D E (L j) (waveProfile D E l (a j))
  let b := localDistance D E (mixture D E Q L) (waveProfile D E l s)
  have x := damping_bound D E Q L a r i s
  have t (j) : loss D E l s (L j) ≤ n j + (ρ + K * (damping (a j) - damping s)^2) := by
    have v := u (a j) (optimal_range _ _ _ _) s hs
    have h : localDistance D E (L j) (waveProfile D E l s) ≤ n j +
        localDistance D E (waveProfile D E l (a j)) (waveProfile D E l s) :=
      (allBalls D E).triangle _ _ _
    change (a j - s)^2 + _ ≤ _
    simp only [gap] at v
    linarith
  have e := Q.mono t
  rw [Q.mean_add,Q.mean_add,Q.avg_const,Q.mean_const_mul] at e
  refine e.trans ?_
  change Q.mean n + (ρ + K * _) ≤ ρ + _ * (Q.mean n + b)
  apply le_trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left x k.le) ρ)
    (Q.mean n))
  unfold b n
  linarith [local_nonneg D E (mixture D E Q L) (waveProfile D E l s)]

end SingleScale
end Types.Parts
end GaussianWave

end

/-! One graph and one window. The same index is used on the entire
cover. Costs and index risks vanish by convention at empty windows. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant
open scoped NNReal ENNReal
open Region
namespace SingleScale
variable (g : Shuffle P.color) (u : P.Modes g) (l h s : ℝ)

def barCost :=
  if q : 0 < P.rankShare g u l h then
    localDistance D E (mixture D E (P.windowWeight g u l h q) (P.modeLaw D E g u))
      (waveProfile D E l s)
  else 0

def commonLoss :=
  if q : 0 < P.rankShare g u l h then
    (P.windowWeight g u l h q).mean (fun j => loss D E l s (P.modeLaw D E g u j))
  else 0

def risk (ε : ℝ) :=
  if q : 0 < P.rankShare g u l h then
    (P.windowWeight g u l h q).prob fun j =>
      ε < |optimalScale D E l (P.modeLaw D E g u j) - s| ∨
      ε < localDistance D E (P.modeLaw D E g u j) (waveProfile D E l s)
  else 0

theorem positive_bar {ε : ℝ} (e : 0 < ε) :
    ε < barCost D E P g u l h s ↔
      ∃ q : 0 < P.rankShare g u l h,
        ε < localDistance D E (mixture D E (P.windowWeight g u l h q) (P.modeLaw D E g u))
          (waveProfile D E l s) := by
  by_cases q : 0 < P.rankShare g u l h
  · rw [barCost,dif_pos q]
    exact ⟨fun w => ⟨q,w⟩,fun ⟨_,w⟩ => w⟩
  simp [barCost,q,e.not_gt]

theorem bar_range : barCost D E P g u l h s ∈ Icc (0:ℝ) 2 := by
  unfold barCost
  split
  · exact ⟨local_nonneg _ _ _ _,distance_bound _ _ _ _⟩
  exact ⟨le_rfl,by norm_num⟩

theorem risk_nonneg (ε : ℝ) : 0 ≤ risk D E P g u l h s ε := by
  unfold risk
  split
  · exact Law.prob_nonneg _ _
  exact le_rfl

theorem risk_le {ε : ℝ} (e : 0 < ε) :
    min (ε^2) ε * risk D E P g u l h s ε ≤ commonLoss D E P g u l h s := by
  unfold risk commonLoss
  split
  · refine Law.markov _ (fun _ => loss_nonneg D E _ _ _) _ ?_
    intro i a
    rcases a with b|b
    · apply (min_le_left _ _).trans
      have v := pow_le_pow_left₀ e.le b.le 2
      rw [sq_abs] at v
      exact v.trans (le_add_of_nonneg_right (local_nonneg _ _ _ _))
    exact (min_le_right _ _).trans (b.le.trans (le_add_of_nonneg_left (sq_nonneg _)))
  simp

theorem graph_bound (r : D.IsRegular l) {ρ : ℝ} (p : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : B.Parts) (g : Shuffle Q.color) (b : Q.Modes g)
        (h s : ℝ), (0 < Q.rankShare g b l h → s ∈ Icc (0:ℝ) 1) →
      commonLoss D E Q g b l h s ≤ ρ + C *
        (Q.nearestCost D E g b l h + barCost D E Q g b l h s) := by
  obtain ⟨C,c,m⟩ := average_bound D E r p
  refine ⟨C,c,fun Q x b h s y => ?_⟩
  unfold commonLoss nearestCost barCost
  split
  next t => exact m _ _ s (y t)
  simp [p.le]

end SingleScale
end Types.Parts
end GaussianWave

end

/-! Conditional transfer from the empirical barycenter to one index.
Width is the outer limit. The hypothesis is made only on positive-rank
windows and is not supplied by the unconditional mixture theorem. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant
namespace Model
open SingleScale
variable (Z : ℕ → B.Parts) (U : Experiment Z) (T : Model Z U)
  (u : ℝ → ∀ n g, (Z n).Modes g) (l : ℝ)
  (s : ℝ → ∀ n, Shuffle (Z n).color → ℝ)

/-- A graph-dependent scale. It may depend on the chosen basis and width
but is fixed before sampling the index. -/
structure CommonScaleHypothesis : Prop where
  range : ∀ h : ℝ, 0 < h → ∀ n g, 0 < (Z n).rankShare g (u h n g) l h →
    s h n g ∈ Icc (0:ℝ) 1
  approaches : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 < t →
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (U n).prob (fun g => ∃ q : 0 < (Z n).rankShare g (u h n g) l h,
        ε < localDistance D E
          (mixture D E ((Z n).windowWeight g (u h n g) l h q) ((Z n).modeLaw D E g (u h n g)))
          (waveProfile D E l (s h n g))) ≤ t

variable (r : D.IsRegular l) (a : CommonScaleHypothesis D E Z U u l s)

include a in
theorem bar_small {ρ : ℝ} (p : 0 < ρ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (U n).mean (fun g => barCost D E (Z n) g (u h n g) l h (s h n g)) ≤ ρ := by
  have e : 0 < ρ/2 := by positivity
  filter_upwards [a.approaches _ e (ρ/4) (by positivity)] with h w
  filter_upwards [w] with n b
  let f := fun g => barCost D E (Z n) g (u h n g) l h (s h n g)
  have v : (U n).prob (fun g => ρ/2 < f g) ≤ ρ/4 := by
    apply le_trans _ b
    exact Law.prob_mono _ fun g t => (positive_bar D E (Z n) g (u h n g) l h (s h n g) e).mp t
  have j : (U n).mean f ≤ ρ/2 + 2 * (U n).prob (fun g => ρ/2 < f g) := by
    rw [← (U n).avg_const (ρ/2),Law.prob,← Law.mean_const_mul,← Law.mean_add]
    apply Law.mono
    intro g
    split
    · rw [mul_one]
      exact (bar_range D E (Z n) g (u h n g) l h (s h n g)).2.trans
        (le_add_of_nonneg_left e.le)
    next m =>
      rw [mul_zero,add_zero]
      rw [Law.avg_const] at m
      exact le_of_not_gt m
  exact j.trans (by linarith)

include T r a in
theorem loss_small {t : ℝ} (p : 0 < t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (U n).mean (fun g => commonLoss D E (Z n) g (u h n g) l h (s h n g)) ≤ t := by
  obtain ⟨C,c,b⟩ := graph_bound D E l r (show 0 < t/2 by positivity)
  have e : 0 < (t/4)/C := by positivity
  filter_upwards [self_mem_nhdsWithin,bar_small D E Z U u l s a e,
    nearest_small D E Z U T r e] with h h₀ y z
  filter_upwards [y,z] with n w j
  have f := (U n).mono fun g => b (Z n) g (u h n g) h (s h n g) (a.range h h₀ n g)
  rw [Law.mean_add,Law.avg_const,Law.mean_const_mul,Law.mean_add] at f
  have v := (le_div_iff₀' c).mp w
  have m := (le_div_iff₀' c).mp (j (u h n))
  exact f.trans (by linarith)

include T r a in
theorem risk_small {ε t : ℝ} (e : 0 < ε) (p : 0 < t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (U n).mean (fun g => SingleScale.risk D E (Z n) g (u h n g) l h (s h n g) ε) ≤ t := by
  have k : 0 < min (ε^2) ε := by positivity
  filter_upwards [loss_small D E Z U T u l s r a (mul_pos k p)] with h y
  filter_upwards [y] with n b
  have f := (U n).mono fun g => risk_le D E (Z n) g (u h n g) l h (s h n g) e
  rw [Law.mean_const_mul] at f
  exact le_of_mul_le_mul_left (f.trans b) k

include T r a in
/-- The empty-window probability, the joint failure risk for a uniform
index, and the probability of an excessive conditional fraction all
vanish. A failure means wrong scale or wrong law in the full local metric. -/
theorem single_scale_transfer {ε α : ℝ} (e : 0 < ε) (y : 0 < α) :
    ∀ t : ℝ, 0 < t → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (U n).prob (fun g => ¬ 0 < (Z n).rankShare g (u h n g) l h) +
      (U n).mean (fun g => SingleScale.risk D E (Z n) g (u h n g) l h (s h n g) ε) +
      (U n).prob (fun g => α < SingleScale.risk D E (Z n) g (u h n g) l h (s h n g) ε) ≤ t := by
  intro t p
  have z : 0 < t/3 := by positivity
  filter_upwards [self_mem_nhdsWithin,risk_small D E Z U T u l s r a e z,
    risk_small D E Z U T u l s r a e (mul_pos y z)] with h h₀ q w
  obtain ⟨c,d,f⟩ := positive_rank D E Z U T r (show 0 < h from h₀)
  filter_upwards [q,w,f.eventually (ge_mem_nhds z)] with n b k m
  let gRisk := fun g => SingleScale.risk D E (Z n) g (u h n g) l h (s h n g) ε
  have j : (U n).prob (fun g => ¬ 0 < (Z n).rankShare g (u h n g) l h) ≤ t/3 :=
    le_trans (Law.prob_mono (U n) (q := fun g => ∃ b : (Z n).Modes g, (Z n).rankShare g b l h < c)
      (fun g v => ⟨u h n g,(le_of_not_gt v).trans_lt d⟩)) m
  have u' : (U n).prob (fun g => α < gRisk g) ≤ t/3 :=
    le_of_mul_le_mul_left (((U n).markov
      (fun g => risk_nonneg D E (Z n) g (u h n g) l h (s h n g) ε)
      (fun g => α < gRisk g) (fun _ v => v.le)).trans k) y
  exact (add_le_add (add_le_add j b) u').trans (by linarith)

end Model
end Types.Parts
end GaussianWave

end

/-! The common-scale input may also be phrased as closeness to the
set of single waves, with no prior choice of a minimizing scale. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant
namespace Model
open SingleScale
variable (Z : ℕ → B.Parts) (U : Experiment Z) (T : Model Z U)
  (u : ℝ → ∀ n g, (Z n).Modes g) (l : ℝ)
  (s : ℝ → ∀ n, Shuffle (Z n).color → ℝ)

def bestCommon (h : ℝ) (n : ℕ) (g : Shuffle (Z n).color) :=
  if q : 0 < (Z n).rankShare g (u h n g) l h then
    optimalScale D E l (mixture D E ((Z n).windowWeight g (u h n g) l h q)
      ((Z n).modeLaw D E g (u h n g)))
  else 0

/-- This assumption concerns the averaged empirical law, with no
concentration assumption on its individual scales. -/
def NearSingle : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 < t →
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (U n).prob (fun g => ∃ q : 0 < (Z n).rankShare g (u h n g) l h,
        ∀ b ∈ Icc (0:ℝ) 1, ε < localDistance D E
          (mixture D E ((Z n).windowWeight g (u h n g) l h q) ((Z n).modeLaw D E g (u h n g)))
          (waveProfile D E l b)) ≤ t

theorem best_hypothesis (a : NearSingle D E Z U u l) :
    CommonScaleHypothesis D E Z U u l (bestCommon D E Z u l) where
  range := by
    intro h _ n g q
    rw [bestCommon,dif_pos q]
    exact optimal_range _ _ _ _
  approaches := by
    intro ε e t p
    filter_upwards [a ε e t p] with h x
    filter_upwards [x] with n w
    apply le_trans _ w
    apply Law.prob_mono
    rintro g ⟨q,m⟩
    rw [bestCommon,dif_pos q] at m
    exact ⟨q,fun b y => m.trans_le ((best_scale D E l _).choose_spec.2 b y)⟩

include T in
theorem near_single_transfer (r : D.IsRegular l) (a : NearSingle D E Z U u l)
    {ε α : ℝ} (e : 0 < ε) (y : 0 < α) :
    ∀ t : ℝ, 0 < t → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      (U n).prob (fun g => ¬ 0 < (Z n).rankShare g (u h n g) l h) +
      (U n).mean (fun g => SingleScale.risk D E (Z n) g (u h n g) l h
        (bestCommon D E Z u l h n g) ε) +
      (U n).prob (fun g => α < SingleScale.risk D E (Z n) g (u h n g) l h
        (bestCommon D E Z u l h n g) ε) ≤ t :=
  single_scale_transfer D E Z U T u l _ r (best_hypothesis D E Z U u l a) e y

theorem common_iff :
    NearSingle D E Z U u l ↔ ∃ v, CommonScaleHypothesis D E Z U u l v := by
  refine ⟨fun a => ⟨_,best_hypothesis D E Z U u l a⟩,?_⟩
  rintro ⟨v,a⟩ ε e t p
  filter_upwards [self_mem_nhdsWithin,a.approaches ε e t p] with h z x
  filter_upwards [x] with n w
  apply le_trans _ w
  apply Law.prob_mono
  rintro g ⟨q,m⟩
  exact ⟨q,m _ (a.range h z n g q)⟩

end Model
end Types.Parts
end GaussianWave

end

/-! The conditional result over all admissible configuration sizes,
without an abstract graph-model assumption. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant

namespace EverySize
variable (u : ℝ → ∀ (Q : B.Parts) g, Q.Modes g) (l : ℝ)
  (s : ℝ → ∀ Q : B.Parts, Shuffle Q.color → ℝ)

set_option maxHeartbeats 700000 in
theorem single_scale_transfer (r : D.IsRegular l)
    (b : ∀ h : ℝ, 0 < h → ∀ (Q : B.Parts) g, 0 < Q.rankShare g (u h Q g) l h →
      s h Q g ∈ Icc (0:ℝ) 1)
    (a : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 < t →
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ Q : B.Parts in large B,
        (draws Q.color).prob (fun g : Shuffle Q.color => ∃ q : 0 < Q.rankShare g (u h Q g) l h,
          ε < localDistance D E
            (mixture D E (Q.windowWeight g (u h Q g) l h q) (Q.modeLaw D E g (u h Q g)))
            (waveProfile D E l (s h Q g))) ≤ t)
    {ε α : ℝ} (e : 0 < ε) (y : 0 < α) :
    ∀ t : ℝ, 0 < t → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ Q : B.Parts in large B,
      (draws Q.color).prob (fun g => ¬ 0 < Q.rankShare g (u h Q g) l h) +
      (draws Q.color).mean (fun g => SingleScale.risk D E Q g (u h Q g) l h (s h Q g) ε) +
      (draws Q.color).prob (fun g => α < SingleScale.risk D E Q g (u h Q g) l h (s h Q g) ε) ≤ t := by
  let Z := enumerate E
  let U : Experiment Z := fun n => draws (Z n).color
  have m : Model Z U := (Ensemble.configuration B).model Z (fun _ => trivial) (increasing E)
  have j : Model.CommonScaleHypothesis D E Z U (fun h n => u h (Z n)) l
      (fun h n => s h (Z n)) := by
    rw [← along_all E] at a
    exact ⟨fun h p n => b h p (Z n),a⟩
  rw [← along_all E]
  exact Model.single_scale_transfer D E Z U m (fun h n => u h (Z n)) l (fun h n => s h (Z n)) r j e y

end EverySize
end Types.Parts
end GaussianWave

end

/-! A scale-zero/scale-one mixture has a positive distance from the
entire one-scale family. The unconditional mixture result cannot by
itself discharge the single-scale hypothesis. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant
open scoped NNReal ENNReal
open Region
namespace SingleScale

def coin : Law Bool := Law.uniform (by decide)
def endpoint (x : Bool) : ℝ := if x then 1 else 0

theorem two_scale_gap {l : ℝ} (r : D.IsRegular l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, δ ≤ localDistance D E
      (mixture D E coin (fun j => waveProfile D E l (endpoint j))) (waveProfile D E l s) := by
  obtain ⟨i,_⟩ := E.branch
  have p := penalty_pos D E l i
  have h : damping 0 ≠ damping 1 := fun t =>
    zero_ne_one (damping_injective ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ t)
  refine ⟨((damping 0 - damping 1)^2 / 4) / penalty D E l i,
    div_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (by norm_num)) p,?_⟩
  intro s
  have t := damping_bound D E coin (fun j => waveProfile D E l (endpoint j))
    endpoint r i s
  have z (X : Profiles D E) : localDistance D E X X = 0 := (allBalls D E).self X
  simp_rw [z,Law.avg_const,zero_add] at t
  rw [div_le_iff₀' p]
  apply le_trans _ t
  rw [coin,Law.mean_uniform,Fintype.sum_bool,card_bool]
  simp only [endpoint,if_true,Bool.false_eq_true,if_false,Nat.cast_ofNat]
  nlinarith [sq_nonneg (damping 0 + damping 1 - 2 * damping s)]

end SingleScale
end Types.Parts
end GaussianWave

end
