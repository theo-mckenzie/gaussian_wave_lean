import GaussianWave.OrderedProfiles

/-!
# Convergence along a common diagonal of all covariance entries
-/

noncomputable section
namespace GaussianWave
open Filter Topology Counting Quant
open scoped Classical

namespace Counting.InProb
variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {P : ∀ n, Law (Ω n)}
    {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {X : ∀ n, Ω n → E} {Y : ∀ n, Ω n → F} {x : E} {y : F}

theorem prod (u : InProb P X x) (v : InProb P Y y) :
    InProb P (fun n i => (X n i,Y n i)) (x,y) := by
  intro W w
  obtain ⟨U,a,V,b,r⟩ := mem_nhds_prod_iff.mp w
  have t := (u _ a).add (v _ b)
  rw [add_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
  · exact fun n => Law.prob_nonneg _ _
  intro n
  dsimp only [Law.prob]
  rw [← map_add]
  apply Law.mono
  intro i
  simp only [Pi.add_apply]
  by_cases j : X n i ∈ U
  · by_cases k : Y n i ∈ V
    · simp [j,k,r (show (X n i,Y n i) ∈ U ×ˢ V from ⟨j,k⟩)]
    simp only [if_neg (not_not.mpr j),if_pos k]
    split <;> norm_num
  simp only [if_pos j]
  split <;> split <;> norm_num

theorem eval {ι κ : Type} {Z : ∀ n, Ω n → Matrix ι κ ℝ} {z : Matrix ι κ ℝ}
    (u : InProb P Z z) (i : ι) (j : κ) :
    InProb P (fun n r => Z n r i j) (z i j) :=
  u.comp (f := fun A => A i j) ((continuous_apply j).comp (continuous_apply i)).continuousAt

end Counting.InProb

open Matrix
theorem Late.matrix {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {P : ∀ n, Law (Ω n)}
    {ι : Type} [Fintype ι] {Z : ℕ → ∀ n, Ω n → Matrix ι ι ℝ} {M : ℕ → Matrix ι ι ℝ}
    {K : Matrix ι ι ℝ} (u : ∀ m, InProb P (Z m) (M m))
    (v : ∀ i j, Tendsto (fun m => M m i j) atTop (𝓝 (K i j))) :
    Late (fun φ => InProb (fun m => P (φ m)) (fun m => Z m (φ m)) K) := by
  have t : Late (fun φ => ∀ i j, InProb (fun m => P (φ m))
      (fun m r => Z m (φ m) r i j) (K i j)) := by
    apply Late.all
    intro i
    apply Late.all
    intro j
    exact Late.inProb (P := P) (f := fun m n r => Z m n r i j)
      (y := fun m => M m i j) (x := K i j) (fun m => (u m).eval i j) (v i j)
  exact t.mono (fun φ p => InProb.matrix (Z := fun m => Z m (φ m)) p)

end GaussianWave

end

/-!
# Two neighborhoods for the fixed and boundary heights together
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}

open Warming Matrix
namespace Rows
variable {d : ℕ}
variable (P' : ℕ → B.Parts) (T : ∀ n, Rows (P' n) D x C)
    (grow : Tendsto (fun n => ((P' n).N : ℝ)) atTop atTop)
    (h : 0 ≤ C)

variable (E : Expanding B) {l η s : ℝ} (reg : D.IsRegular l)
    (a : 0 < η) (b : 0 < s) (e : Fin d → V)

def covBlock (D : TypedTree B V) (l η s : ℝ) (e : Fin d → V) (m : ℕ) :=
  s • Matrix.of (fun i j => D.noiseK l η (e i) (e j)) +
  (s * factor s m) • Matrix.of (fun i j => D.noiseK l (height m) (e i) (e j))

def limitBlock (D : TypedTree B V) (l η s : ℝ) (e : Fin d → V) :=
  s • Matrix.of (fun i j => D.noiseK l η (e i) (e j)) +
  ((1:ℝ)/2) • Matrix.of (fun i j => D.covariance l (e i) (e j))

include grow h a in
theorem combined_pair (s : ℝ) (m : ℕ) :
    let K := covBlock D l η s e m
    InProb (pairDraw P' T) (fun n w =>
      twoCov (orderedK ((P' n).combined l η s m w.1) s) ((T n).indices e w.1) w.2)
      (fromBlocks K 0 0 K) := by
  have t := ((pair_limit P' T grow h l a s e).prod
    (pair_limit P' T grow h l (pos m) (s * factor s m) e)).comp
      (f := fun z => z.1 + z.2) (continuous_fst.add continuous_snd).continuousAt
  dsimp only at t ⊢
  rw [fromBlocks_add,zero_add] at t
  have eq (n) (w : Shuffle (P' n).color × ((T n).R × (T n).R)) :
      twoCov (orderedK ((P' n).combined l η s m w.1) s) ((T n).indices e w.1) w.2 =
      twoCov (orderedK ((P' n).noiseMatrix l η w.1) s) ((T n).indices e w.1) w.2 +
      twoCov (orderedK ((P' n).noiseMatrix l (height m) w.1) (s * factor s m))
        ((T n).indices e w.1) w.2 := by
    ext i j
    simp only [twoCov,orderedK,combined,submatrix_apply,smul_apply,Matrix.add_apply,smul_eq_mul,
      mul_add,mul_assoc]
  simp_rw [eq]
  exact t

include reg E b in
theorem cov_limit (η : ℝ) (i j : Fin d) :
    Tendsto (fun m => covBlock D l η s e m i j) atTop (𝓝 (limitBlock D l η s e i j)) := by
  have v : Tendsto (fun m => D.imEntry l (height m) (e i) (e j)) atTop
      (𝓝 (D.covariance l (e i) (e j))) :=
    (reg.2.data.covariance_limit E (e i) (e j)).comp down
  simp only [covBlock,limitBlock,Matrix.add_apply,smul_apply,of_apply,smul_eq_mul,
    TypedTree.noiseK,mul_assoc s (factor _ _),Warming.cancel b]
  exact (v.const_mul _).const_add _

include reg E grow h a b in
theorem boundary_pair :
    let K := limitBlock D l η s e
    Late (fun φ => InProb (fun m => pairDraw P' T (φ m)) (fun m w =>
      twoCov (orderedK ((P' (φ m)).combined l η s m w.1) s) ((T (φ m)).indices e w.1) w.2)
      (fromBlocks K 0 0 K)) := by
  dsimp only
  refine Late.matrix (P := pairDraw P' T)
    (Z := fun m n w => twoCov (orderedK ((P' n).combined l η s m w.1) s)
      ((T n).indices e w.1) w.2)
    (K := fromBlocks (limitBlock D l η s e) 0 0 (limitBlock D l η s e))
    (M := fun m => fromBlocks (covBlock D l η s e m) 0 0 (covBlock D l η s e m)) ?_ ?_
  · exact fun m => combined_pair P' T grow h a e s m
  intro i j
  cases i <;> cases j
  · exact cov_limit E reg b e η _ _
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact cov_limit E reg b e η _ _

end Rows
end Types.Parts
end GaussianWave

end

/-!
# Mean second moment cost stays finite at a regular boundary energy

The second covariance is not bounded in operator norm uniformly in
the height. Its average trace per vertex has a finite iterated limit.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}

open Warming

def budget (P : B.Parts) (l s : ℝ) (m : ℕ) (g : Shuffle P.color) :=
  s + s * factor s m * P.spectralAverage g (window l (height m))

def meanBudget (P : B.Parts) (l s : ℝ) (m : ℕ) :=
  (draws P.color).mean (P.budget l s m)

def limitBudget (D : TypedTree B V) (E : Expanding B) (l s : ℝ) :=
  s + ∑ i, B.w i * ((1/2) * D.covariance l (D.root E i) (D.root E i))

variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts) {l η s : ℝ}

theorem budget_bound (l : ℝ) (a : 0 < η) (b : 0 < s) (m : ℕ) (g : Shuffle P.color) :
    s * (P.combined l η s m g).trace / (P.N:ℝ) ≤ P.budget l s m g := by
  have h := P.hermitian (P.draw g)
  have q : (P.noiseMatrix l η g).trace ≤ (P.N:ℝ) := by
    simpa only [sites] using noise_trace_bound h l a
  have u : (P.noiseMatrix l (height m) g).trace / (P.N:ℝ) =
      P.spectralAverage g (window l (height m)) := by
    rw [noiseMatrix,finiteNoise_eq h l (pos m),Eigenbasis.trace_apply,
      spectralAverage,roots,Law.mean_uniform,sites]
    rfl
  rw [budget,← u,combined,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
    mul_add,add_div,← mul_assoc s (factor _ _),mul_div_assoc (s * factor _ _)]
  apply add_le_add _ le_rfl
  rw [mul_div_assoc]
  have hn : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  exact mul_le_of_le_one_right b.le ((div_le_one hn).mpr q)

theorem budget_limit (h : D.IsRegular l) (b : 0 < s) :
    Tendsto (fun m => s + s * factor s m * D.spectralValue E (window l (height m)))
    atTop (𝓝 (limitBudget D E l s)) := by
  unfold limitBudget
  have r (m : ℕ) :
      s * factor s m * D.spectralValue E (window l (height m)) =
      ∑ i, B.w i * ((1/2) * (D.fullG l (height m) (D.root E i)).im) := by
    rw [D.window_value E l (pos m),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm,mul_assoc s,Warming.cancel b]
  simp_rw [r]
  apply Tendsto.const_add
  apply tendsto_finset_sum
  intro i _
  have v : Tendsto (fun m => (D.fullG l (height m) (D.root E i)).im) atTop
      (𝓝 (D.covariance l (D.root E i) (D.root E i))) :=
    (h.2.data.covariance_limit E _ _).comp down
  exact (v.const_mul _).const_mul _

theorem choose_budget (h : D.IsRegular l) (b : 0 < s) (Z : ℕ → B.Parts)
    (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop) :
    Late (fun φ => Tendsto (fun m => (Z (φ m)).meanBudget l s m) atTop
      (𝓝 (limitBudget D E l s))) := by
  refine Late.along (f := fun m n => (Z n).meanBudget l s m) ?_ (budget_limit D E h b)
  intro m
  have q := spectral_expectation D E Z grow _ (continuous_window l (pos m))
  dsimp only
  unfold meanBudget budget
  simp only [Law.mean_add,Law.mean_const_mul,Law.avg_const]
  exact (q.const_mul _).const_add _

end Types.Parts
end GaussianWave

end

/-!
# Counting for the two-height Gaussian at the selected graph sizes
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling
def Warming.c : ℝ := (Real.sqrt (1+1))⁻¹
open Warming
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}

variable (P : B.Parts) (l : ℝ) {η s : ℝ}

def heated (η : ℝ) (b : 0 < s) (r m : ℕ) (f : Shuffle P.color → P.Site → ℝ)
    (g : Shuffle P.color) : Law (P.Site → Symbol (bits r)) := by
  letI := Ambient.gaussian_prob (P.combined l η s m g) b
  exact (discrete (Ambient.gaussianLaw (P.combined l η s m g) s) (step r) (bits r)
    (c • (f g ∘ (equivFin P.Site).symm))).recode (fun w => w ∘ equivFin P.Site)

theorem heated_site (a : 0 < η) (b : 0 < s) (r m : ℕ) (f : Shuffle P.color → P.Site → ℝ)
    (g : Shuffle P.color) :
    P.noiseEntropy l η s g + offset r (P.budget l s m g) ≤
      H (P.heated l η b r m f g).p / P.N := by
  let M := P.combined l η s m g
  letI := Ambient.gaussian_prob M b
  have p := P.combined_pos l a b m g
  let x := c • (f g ∘ (equivFin P.Site).symm)
  have e := residue_lower (step_pos r) (bits_good r) x
    (Ambient.gaussian_entropy p b).1 (Ambient.gaussian_second M b)
  have z : (card P.Site : ℝ) = (P.N : ℝ) := congrArg Nat.cast P.sites
  rw [Ambient.gaussian_moment p b,z] at e
  have n : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  have t := (div_le_iff₀ n).mp (P.budget_bound l a b m g)
  have h := mul_le_mul_of_nonneg_left t (inv_pos.mpr (step_pos r)).le
  rw [heated,Law.recode_H _ _ (by
    intro i j u
    funext k
    obtain ⟨v,rfl⟩ := (equivFin P.Site).surjective k
    exact congrFun u v)]
  change entropy (Ambient.gaussianLaw (P.noiseMatrix l η g) s) / (P.N:ℝ) +
    offset r (P.budget l s m g) ≤
    H (discrete (Ambient.gaussianLaw M s) (step r) (bits r) x).p / P.N
  rw [offset,div_add' _ _ _ n.ne',div_le_div_iff_of_pos_right n]
  unfold M at *
  linarith [P.combined_entropy l a b m g]

theorem heated_experiment (a : 0 < η) (b : 0 < s) (r k m : ℕ)
    (f : Shuffle P.color → P.Site → ℝ) :
    P.conditionalNoise l η s + offset r (P.meanBudget l s m) ≤
    (P.experiment k (P.heated l η b r m f)).perVertex := by
  let u := P.heated l η b r m f
  have z := (draws P.color).mono (P.heated_site l a b r m f)
  change (draws P.color).mean (fun g => P.noiseEntropy l η s g + offset r (P.budget l s m g)) ≤
    (draws P.color).mean (fun g => H (u g).p / P.N) at z
  unfold offset at z
  rw [Law.mean_add,Law.mean_sub,Law.avg_const,Law.mean_const_mul] at z
  rw [Trial.conditional_entropy]
  change P.conditionalNoise l η s + offset r (P.meanBudget l s m) ≤
    ((∑ g, H (u g).p) / card (Shuffle P.color)) / card P.Site
  rw [P.sites]
  apply z.trans
  rw [draws,Law.mean_uniform,← Finset.sum_div,div_right_comm]

variable (D : TypedTree B V) (E : Expanding B) (P' : ℕ → B.Parts) (r k : ℕ)
    (f : ∀ n, Shuffle (P' n).color → (P' n).Site → ℝ)

def diagonalLabels (η : ℝ) (b : 0 < s) (m : ℕ) := (P' m).heated l η b r m (f m)

theorem heated_bound (a : 0 < η) (b : 0 < s)
    (p : I → B.StarWord (Symbol (bits r)) k → ℝ)
    (q : I × I → B.EdgeWord (Symbol (bits r)) k → ℝ)
    (grow : Tendsto (fun n => ((P' n).N : ℝ)) atTop atTop)
    (cost : Tendsto (fun n => (P' n).meanBudget l s n) atTop (𝓝 (limitBudget D E l s)))
    (converges : Profile (trials P' k (diagonalLabels l P' r f η b)) p q) :
    D.L E k (D.noiseH l η s) + offset r (limitBudget D E l s) ≤
      contrast B (fun i => H (p i)) (fun i j => H (q (i,B.dst i j))) := by
  rw [← B.discrete_eq p q]
  have w : Continuous (offset r) := by unfold offset; fun_prop
  have u := (noise_entropy D E l P' grow a b k).add ((w.tendsto _).comp cost)
  apply Trial.Converges.lower (M := trials P' k (diagonalLabels l P' r f η b)) _ u
    (Eventually.of_forall (fun n => (P' n).heated_experiment l a b r k n (f n)))
  refine ⟨?_,?_,?_,converges.stars,converges.edges⟩
  · change Tendsto (fun n => (card (P' n).Site : ℝ)) atTop atTop
    simp only [sites]
    exact grow
  · intro i
    change Tendsto (fun n => (Counting.count (P' n).ty i : ℝ) / card (P' n).Site) _ _
    simp only [v_ratio]
    exact tendsto_const_nhds
  · intro j
    change Tendsto (fun n => (Counting.count (P' n).color j : ℝ) / card (P' n).Site) _ _
    simp only [e_ratio]
    exact tendsto_const_nhds

end Types.Parts
end GaussianWave

end

/-!
# The covariance of independent Gaussian sums, including singular summands
-/

noncomputable section
namespace GaussianWave
open Filter Topology Counting Quant
open scoped Classical
open MeasureTheory ProbabilityTheory Matrix
variable {d : ℕ} {μ ν : Measure (Vec d)} {M N : Cov d}

theorem CenteredCov.conv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (u : CenteredCov μ M) (v : CenteredCov ν N) :
    CenteredCov (μ ∗ ν) (M+N) := by
  have a (i) : MemLp (fun x => x.1 i) 2 (μ.prod ν) := (u.square i).comp_fst ν
  have b (i) : MemLp (fun x => x.2 i) 2 (μ.prod ν) := (v.square i).comp_snd μ
  have m := (show Measurable (fun x : Vec d × Vec d => x.1 + x.2) by fun_prop).aemeasurable
    (μ := μ.prod ν)
  refine ⟨fun i => ?_,fun i => ?_,fun i j => ?_⟩
  · exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable m).mpr ((a i).add (b i))
  · rw [Measure.conv,integral_map m (measurable_pi_apply i).aestronglyMeasurable]
    change (∫ x, x.1 i + x.2 i ∂μ.prod ν) = _
    rw [integral_add ((a i).integrable (by norm_num)) ((b i).integrable (by norm_num)),
      integral_fun_fst (fun x : Vec d => x i),integral_fun_snd (fun x : Vec d => x i),
      u.mean,v.mean]
    simp
  · rw [Measure.conv,integral_map m ((measurable_pi_apply i).mul
      (measurable_pi_apply j)).aestronglyMeasurable]
    change (∫ x, (x.1 i + x.2 i) * (x.1 j + x.2 j) ∂μ.prod ν) = _
    have switch (x : Vec d × Vec d) := mul_comm (x.2 i) (x.1 j)
    simp_rw [add_mul,mul_add,switch]
    have aa : Integrable (fun x => x.1 i * x.1 j) (μ.prod ν) := (a i).integrable_mul (a j)
    have ab : Integrable (fun x => x.1 i * x.2 j) (μ.prod ν) := (a i).integrable_mul (b j)
    have ba : Integrable (fun x => x.1 j * x.2 i) (μ.prod ν) := (a j).integrable_mul (b i)
    have bb : Integrable (fun x => x.2 i * x.2 j) (μ.prod ν) := (b i).integrable_mul (b j)
    have h : Integrable (fun x => x.1 i * x.1 j + x.1 i * x.2 j) (μ.prod ν) := aa.add ab
    have k : Integrable (fun x => x.1 j * x.2 i + x.2 i * x.2 j) (μ.prod ν) := ba.add bb
    rw [integral_add h k,integral_add aa ab,integral_add ba bb,
      integral_fun_fst (fun x : Vec d => x i * x j),
      integral_fun_snd (fun x : Vec d => x i * x j),
      integral_prod_mul (fun x : Vec d => x i) (fun x : Vec d => x j),
      integral_prod_mul (fun x : Vec d => x j) (fun x : Vec d => x i),u.pair,v.pair,u.mean,u.mean]
    simp

open Warming

theorem CenteredCov.damp [IsProbabilityMeasure μ] (u : CenteredCov μ M) :
    CenteredCov (scaleLaw μ c) (((1:ℝ)/2) • M) := by
  have a : c*c = 1/2 := by
    unfold c
    rw [← mul_inv,Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [scale_matrix]
  have e := u.map (c • (1 : Cov d))
  rw [transpose_smul,transpose_one,Matrix.smul_mul,one_mul,Matrix.smul_mul,
    Matrix.mul_smul,mul_one,smul_smul,a] at e
  exact e

theorem damp_gaussian [IsGaussian μ] : IsGaussian (scaleLaw μ c) := by
  rw [scale_matrix]
  exact gaussian_matrix _

end GaussianWave

end

/-!
# Regional law after both independent smoothings
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory ProbabilityTheory Region Warming
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}

variable (X Y : Process D) (E : Expanding B) {l η s : ℝ}
    (h : D.IsRegular l) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
    (a : 0 < η) (b : 0 < s) (S : Set V) [Fintype S]

def regionLaw (X : Process D) (S : Set V) [Fintype S] :=
  Ambient.ordered (law X.μ S)

instance reg_prob : IsProbabilityMeasure (regionLaw X S) :=
  Measure.isProbabilityMeasure_map (μ := law X.μ S)
    (measurable_restrictLabels (equivFin S).symm).aemeasurable

theorem reg_eq : regionLaw X S = X.μ.map (restrictLabels (orderOfSet S)) := by
  unfold regionLaw Ambient.ordered law
  rw [Measure.map_map (show Measurable (fun u : S → ℝ => u ∘ (equivFin S).symm) by fun_prop)
    (measurable_restrictLabels _)]
  rfl

theorem warmed_region :
    regionLaw (X.warm Y 1) S = scaleLaw (regionLaw X S) c ∗ scaleLaw (regionLaw Y S) c := by
  rw [reg_eq,reg_eq,reg_eq]
  change ((X.μ.prod Y.μ).map (mixFields 1)).map _ = _
  rw [X.restrict_mix Y,Measure.conv,scaleLaw,scaleLaw,Measure.map_prod_map _ _
    (measurable_const_smul _) (measurable_const_smul _),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [mixFields,c,smul_add]

def jointNoise (Y : Process D) (l η s : ℝ) (S : Set V) [Fintype S] :=
  Ambient.gaussianLaw (covMat (D.noiseK l η) S) s ∗ scaleLaw (regionLaw Y S) c

include G b in
theorem joint_gaussian (l η : ℝ) : IsGaussian (jointNoise Y l η s S) := by
  haveI : IsGaussian (law Y.μ S) := Y.gaussian_restriction G _
  haveI : IsGaussian (regionLaw Y S) := gaussian_coords (μ := law Y.μ S) (equivFin S).symm
  haveI := damp_gaussian (μ := regionLaw Y S)
  haveI := Ambient.raw_gaussian (covMat (D.noiseK l η) S) b
  unfold jointNoise
  infer_instance

include E h N a b in
theorem joint_centered :
    CenteredCov (jointNoise Y l η s S) (Rows.limitBlock D l η s (orderOfSet S)) ∧
      (Rows.limitBlock D l η s (orderOfSet S)).PosDef := by
  have v : CenteredCov (regionLaw Y S) (Matrix.of fun i j =>
      D.covariance l (orderOfSet S i) (orderOfSet S j)) :=
    (Y.region_moments E h N S).coords (equivFin S).symm
  have r := v.damp
  have p := D.noise_strict l a S
  haveI := Ambient.gaussian_prob (covMat (D.noiseK l η) S) b
  exact ⟨(Ambient.raw_centered p b).conv r,
    (Ambient.ordered_pos p b).add_posSemidef r.positive⟩

include b in
theorem joint_mixture (l η : ℝ) :
    D.mixedLaw (X.warm Y 1).μ l η s S = scaleLaw (regionLaw X S) c ∗ jointNoise Y l η s S := by
  haveI := Ambient.gaussian_prob (covMat (D.noiseK l η) S) b
  rw [TypedTree.mixedLaw,Ambient.mix_conv _ _ b]
  change regionLaw (X.warm Y 1) S ∗ _ = _
  rw [warmed_region,Measure.conv_assoc,Measure.conv_comm (scaleLaw (regionLaw Y S) c)]
  rfl

end Types.Parts

theorem Sampling.WeakRows.along {d : ℕ} {Ω R : ℕ → Type}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (R n)] {P : ∀ n, Law (Ω n)} {U : ∀ n, Law (R n)}
    {X : ∀ n, Ω n → R n → Vec d} {μ : Measure (Vec d)}
    (u : WeakRows P U X μ) {φ : ℕ → ℕ} (e : Tendsto φ atTop atTop) :
    WeakRows (fun m => P (φ m)) (fun m => U (φ m)) (fun m => X (φ m)) μ :=
  fun F h p A t => (u F h p A t).comp e

theorem Sampling.WeakRows.map {d k : ℕ} {Ω R : ℕ → Type}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (R n)] {P : ∀ n, Law (Ω n)} {U : ∀ n, Law (R n)}
    {X : ∀ n, Ω n → R n → Vec d} {μ : Measure (Vec d)}
    (u : WeakRows P U X μ) {f : Vec d → Vec k} (e : Continuous f) :
    WeakRows P U (fun n g j => f (X n g j)) (μ.map f) := by
  intro G h p
  rw [integral_map e.measurable.aemeasurable h.aestronglyMeasurable]
  exact u (G ∘ f) (h.comp e) (fun x => p _)

end GaussianWave

end

/-!
# Noisy frequencies for a warmed process from samples of the original signal

This uses the fixed positive height for absolute continuity. The
vanishing height may have a singular limiting regional covariance.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory ProbabilityTheory Region Warming
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}

variable {P' : ℕ → B.Parts} {f : ∀ n, Shuffle (P' n).color → (P' n).Site → ℝ}
    {r : ℕ} {W : Type} [Fintype W] {S : {S : Set V // S.Finite}} {F : Statistic P' r W}
    (X Y : Process D) (E : Expanding B) {l η s : ℝ}

include E in
theorem Reads.boundary (h : D.IsRegular l) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
    (o : Reads P' f X.μ r D x S F)
    (grow : Tendsto (fun n => ((P' n).N : ℝ)) atTop atTop) (a : 0 < η) (b : 0 < s) :
    Late (fun φ => Tendsto φ atTop atTop →
      ∃ p, D.Records (X.warm Y 1).μ l r η s S p ∧
      HasFrequency (P' ∘ φ) r (diagonalLabels l (P' ∘ φ) r (fun m => f (φ m)) η b)
        (fun m => F (φ m)) p) := by
  letI := S.property.fintype
  obtain ⟨C,t,T,e,inj,read,weak⟩ := o
  apply (Rows.boundary_pair P' T grow t E h a b (orderOfSet S.val)).mono
  intro φ pairs limit
  let J := fun m => (P' (φ m)).Site
  let M (m) := (P' (φ m)).combined l η s m
  let ν := fun m (g : Shuffle (P' (φ m)).color) => Ambient.gaussianLaw (M m g) s
  letI v (m) (g) : IsGaussian (ν m g) := Ambient.raw_gaussian _ b
  letI := joint_gaussian Y G b S.val l η
  obtain ⟨u,p⟩ := joint_centered Y E h N a b S.val
  let A (m) (g : Shuffle (P' (φ m)).color) := c • (f (φ m) g ∘ (equivFin (J m)).symm)
  let Z (m) (g : Shuffle (P' (φ m)).color) := (T (φ m)).indices (orderOfSet S.val) g
  have wh : WeakRows (fun m => draws (P' (φ m)).color) (fun m => (T (φ m)).law)
      (fun m g j => A m g ∘ Z m g j) (scaleLaw (regionLaw X S.val) c) := by
    have q := (weak.along limit).map (f := fun z => c • z) (by fun_prop)
    simpa only [A,J,Z,Rows.indices,Function.comp_def,Equiv.symm_apply_apply,
      Pi.smul_def,regionLaw,scaleLaw] using q
  let Q := (discrete (D.mixedLaw (X.warm Y 1).μ l η s S.val) (step r) (bits r) 0).recode e
  refine ⟨Q.p,⟨e,inj,rfl⟩,?_⟩
  have w := word_convergence (fun m => (T (φ m)).law) ν (step r) e
    (Y := fun m => (J m → Symbol (bits r))) (fun m z => z ∘ equivFin (J m))
    A Z (fun m g y j => e (y ∘ (T (φ m)).site g j ∘ orderOfSet S.val))
    (fun _ _ _ _ => rfl)
    u p (u.gaussian_entropy p).1.1
    (fun m g => Ambient.raw_centered ((P' (φ m)).combined_pos l a b m g) b)
    pairs wh
  simp only [← joint_mixture X Y b S.val l η] at w
  have ee := funext fun n => funext fun g => funext fun y => funext (read n g y)
  rw [ee]
  exact w

end Types.Parts
end GaussianWave

end

/-!
# Identification directly from the ordered samples of X
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {l : ℝ}

namespace Process
variable (X Y : Process D) (E : Expanding B) (h : D.IsRegular l)

open Types.Parts

variable (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian) (o : X.Ordered E)

include h N G o in
theorem warmed_bins (k : ℕ) {η s : ℝ} (a : 0 < η) (b : 0 < s) :
    ∀ᶠ r in atTop, D.L E k (D.noiseH l η s) + offset r (limitBudget D E l s) ≤
      D.L E k (D.binStat (X.warm Y 1).μ l η s r) := by
  filter_upwards [o k] with r z
  obtain ⟨P,f,grow,stars,edges⟩ := z
  have v := Late.all (fun i => (stars i).boundary X Y E h N G grow a b)
  have w := Late.all (fun i => Late.all (fun j => (edges i j).boundary X Y E h N G grow a b))
  obtain ⟨φ,t,cost,vs,ve⟩ := ((choose_budget D E h b P grow).and (v.and w)).pick
  choose p ps pv using fun i => vs i t
  let u := diagonalLabels l (P ∘ φ) r (fun m => f (φ m)) η b
  obtain ⟨q,qv,qs⟩ := assemble_edges (P ∘ φ) r k u
    (R := fun i j => D.Records (X.warm Y 1).μ l r η s
      ⟨_,D.lens_finite (D.root E i) (D.site (D.root_type E i) (some j)) k⟩)
    (fun i j => ve i j t)
  have bound := heated_bound l D E (P ∘ φ) r k (fun m => f (φ m)) a b p q
    (grow.comp t) cost (profile_of_rows (P ∘ φ) r k u p q pv qv)
  simp_rw [fun i => D.records_H _ l r (ps i),fun i j => D.records_H _ l r (qs i j)] at bound
  exact bound

include N G o in
theorem warmed_noise (M : X.SolutionL2 l) : (X.warm Y 1).NoiseBound E h := by
  have m := (X.heat_solution Y M (N.solution E h) 1).square
  intro k η a s b
  have t := ((tendsto_const_nhds (x := D.L E k (D.noiseH l η s))).sub rate_zero).sub
    (fine.mul_const (limitBudget D E l s))
  rw [sub_zero,zero_mul,sub_zero] at t
  have q : D.L E k (D.noiseH l η s) ≤ D.L E k (D.mixedH (X.warm Y 1).μ l η s) := by
    apply le_of_tendsto_of_tendsto t (D.bin_limit E (X.warm Y 1).μ m a b k)
    filter_upwards [X.warmed_bins Y E h N G o k a b] with r p
    unfold offset base at p
    linarith
  rw [D.mixed_eq _ h m a b,map_add] at q
  linarith

end Process

theorem identification_of_ordered (D : TypedTree B V) (E : Expanding B) (h : D.IsRegular l) :
    ∃ Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧ (Y.unitWave E).rootSecond E = 1 ∧
      ∀ X : Process D, X.Ordered E →
        (X.Eigen (D.covariance l) → X.μ = Y.μ) ∧
        (l ∉ E.excluded → X.CenteredSolution l →
          X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ) := by
  obtain ⟨Y,G,N,u,q⟩ := comparison_of_counting D E h
  refine ⟨Y,G,N,u,?_⟩
  intro X o
  have r (M : X.SolutionL2 l) := q X ⟨1,zero_lt_one,X.warmed_noise Y E h N G o M⟩
  exact ⟨fun m => (r (m.solution E h)).1 m,fun ne m => (r m.toL2).2 ne m⟩

end GaussianWave

end
