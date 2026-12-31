import GaussianWave.BranchExceptions

/-! Forget the four fibers of a lift of the complete graph.
A local covering condition suffices and enforces equal fiber sizes. -/
noncomputable section
namespace GaussianWave.Clique
open Types.Parts Counting Config Config.Numbering Superposition Matrix MeasureTheory
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
variable {V : Type} {B : Types Unit} (D : TypedTree B V) (E : Expanding B)
    {P : B.Parts} {g : Shuffle P.color} {c : P.Site → Fin 4}

/-- Each site has one neighbor of each of the three other colors.
The fibers need not be distinguished in the sampled law. -/
def Cover (P : B.Parts) (g : Shuffle P.color) (c : P.Site → Fin 4) :=
  ∀ v, ∃ e : Option (P.Out v) ≃ Fin 4, e none = c v ∧
    ∀ i, e (some i) = c (P.peer (P.draw g) v i)

variable (C : Cover P g c)
include C

theorem Cover.cubic : B.deg () = 3 := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (P.sites ▸ P.size : 0 < Fintype.card P.Site)
  obtain ⟨e,_⟩ := C v
  have h := Fintype.card_congr e
  rw [Fintype.card_option,P.out_degree,Fintype.card_fin] at h
  rw [Subsingleton.elim v.1 ()] at h
  omega

theorem Cover.summation (f : Fin 4 → ℝ) (v : P.Site) :
    f (c v) + (P.matrix (P.draw g) *ᵥ (f ∘ c)) v = ∑ i, f i := by
  obtain ⟨e,a,b⟩ := C v
  rw [← Equiv.sum_comp e f,Fintype.sum_option, P.action,a]
  simp only [Function.comp_apply,b]

theorem Cover.old (f : Fin 4 → ℝ) (a : ∑ i, f i = 0) :
    P.matrix (P.draw g) *ᵥ (f ∘ c) = (-1:ℝ) • (f ∘ c) := by
  ext v
  have t := (C.summation f v).trans a
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  linarith

theorem Cover.uniform (f : Fin 4 → ℝ) :
    (∑ v, f (c v)) = (P.N:ℝ) * (∑ i, f i) / 4 := by
  have a : P.matrix (P.draw g) *ᵥ (fun _ => (1:ℝ)) = fun _ => 3 := by
    ext v
    simp [P.action,P.out_degree,Subsingleton.elim v.1 (),C.cubic]
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun v _ => C.summation f v)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,P.sites,nsmul_eq_mul] at s
  have m : (∑ v, (P.matrix (P.draw g) *ᵥ (f ∘ c)) v) = 3 * ∑ v, f (c v) := by
    have y := dotProduct_mulVec (fun _ => (1:ℝ)) (P.matrix (P.draw g)) (f ∘ c)
    rw [← mulVec_transpose,(P.symmetric (P.draw g)).eq,a] at y
    simpa [dotProduct,Finset.mul_sum] using y
  linarith

end GaussianWave.Clique

end

/-! A bounded statistic that reads exactly one half on every
centered Gaussian coordinate at every scale, including zero. -/
noncomputable section
namespace GaussianWave.Clique
open Types.Parts Counting Config Config.Numbering Superposition Matrix MeasureTheory
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

open ProbabilityTheory Set

def cut (x : ℝ) := min 1 (max 0 (1/2+x))
def balance : RootTest Unit where
  read _ := cut
  range _ x := ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  diff _ x y := by
    rw [Real.dist_eq,Real.dist_eq,abs_le]
    unfold cut
    have p := le_abs_self (x-y)
    have q := neg_le_abs (x-y)
    grind

theorem reflect (x : ℝ) : cut (-x) = 1 - cut x := by
  unfold cut
  simp only [min_def,max_def]
  split_ifs <;> linarith

variable {V : Type} {B : Types Unit} (D : TypedTree B V) (E : Expanding B)

def EvenAt (X : Process D) (x : V) :=
  (X.μ.map (fun z => z x)).map (fun u => -u) = X.μ.map (fun z => z x)

include E in
theorem even_base {l : ℝ} (r : D.IsRegular l) (X : Process D)
    (u : X.Gaussian) (v : X.Eigen (D.covariance l)) (x : V) : EvenAt D X x := by
  let f : Fin 1 → V := fun _ => x
  haveI := u f
  have h := (X.finite_cov E (r.star_kernel E) v f).gaussian_projection (fun _ => 1)
  rw [Measure.map_map (continuous_label _).measurable (measurable_restrictLabels _)] at h
  have a : label (fun _ : Fin 1 => 1) ∘ restrictLabels f = fun z => z x := by
    ext z
    simp [label,dotProduct,restrictLabels,f]
  rw [a] at h
  unfold EvenAt
  rw [h,gaussianReal_map_neg,neg_zero]

theorem even_scale (X : Process D) (x : V) (e : EvenAt D X x) (t : ℝ) :
    EvenAt D (X.dilate t) x := by
  let μ := X.μ.map (fun z => z x)
  have u : Measurable (fun z : ℝ => t*z) := by fun_prop
  have n : Measurable (fun z : ℝ => -z) := by fun_prop
  have a : (X.dilate t).μ.map (fun z => z x) = μ.map (fun z => t*z) := by
    change (X.μ.map (fun z => t • z)).map _ =
      (X.μ.map (fun z => z x)).map (fun z => t*z)
    rw [Measure.map_map (measurable_pi_apply _) (measurable_const_smul _),
      Measure.map_map u (measurable_pi_apply _)]
    rfl
  unfold EvenAt
  rw [a,Measure.map_map n u]
  have b : μ.map (fun z => -z) = μ := e
  have s := congrArg (Measure.map (fun z => t*z)) b
  rw [Measure.map_map u n] at s
  simpa [Function.comp_def] using s

theorem half (X : Process D) (x : V) (e : EvenAt D X x) :
    (∫ z, cut (z x) ∂X.μ) = 1/2 := by
  let μ := X.μ.map (fun z => z x)
  have m : Continuous cut := by unfold cut; fun_prop
  have b : μ.map (fun z => -z) = μ := e
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (measurable_pi_apply x).aemeasurable
  have i : Integrable cut μ :=
    .of_bound m.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cut z from (balance.range () z).1)]
      exact (balance.range () z).2))
  have y := congrArg (fun ν => ∫ z, cut z ∂ν) b
  dsimp only at y
  rw [integral_map (by fun_prop) m.aestronglyMeasurable] at y
  simp_rw [reflect] at y
  rw [integral_sub (integrable_const _) i,integral_const] at y
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at y
  rw [← integral_map (measurable_pi_apply x).aemeasurable m.aestronglyMeasurable]
  change (∫ z, cut z ∂μ) = _
  linarith

theorem wave_half {l : ℝ} (r : D.IsRegular l) (s : ℝ) (k : ℕ) :
    rootValue D E k balance (waveProfile D E l s) = 1/2 := by
  rw [waveProfile,dif_pos r,root_profile,Fintype.sum_unique]
  let Y := (r.unique_wave E).exists.choose
  have g : Y.Gaussian ∧ Y.Eigen (D.covariance l) := (r.unique_wave E).exists.choose_spec
  have a : B.w default = 1 := by simpa only [Fintype.sum_unique] using B.normalized
  rw [a,one_mul]
  exact half D _ _ (even_scale D _ _ (even_scale D _ _
    (even_base D E r Y g.1 g.2 _) _) _)

end GaussianWave.Clique

end

/-! An old eigenvector and its exact conditional second moments. -/
noncomputable section
namespace GaussianWave.Clique
open Types.Parts Counting Config Config.Numbering Superposition Matrix MeasureTheory
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
variable {V : Type} {B : Types Unit} (D : TypedTree B V) (E : Expanding B)
    {P : B.Parts} {g : Shuffle P.color} {c : P.Site → Fin 4}

def oldValue (j : Fin 4) : ℝ := if j = 0 then 3 else -1
def signal (c : P.Site → Fin 4) := unitDir (oldValue ∘ c)

variable (C : Cover P g c)
include C

theorem Cover.eigen :
    P.matrix (P.draw g) *ᵥ signal c = (-1:ℝ) • signal c := by
  rw [signal,unitDir,mulVec_smul,C.old oldValue,smul_comm]
  norm_num [Fin.sum_univ_succ,oldValue]

theorem Cover.energy :
    Superposition.energy (oldValue ∘ c) = (P.N:ℝ) * 3 := by
  unfold Superposition.energy
  simp only [Function.comp_apply]
  rw [C.uniform (fun i => (oldValue i)^2)]
  norm_num [Fin.sum_univ_succ,oldValue]
  ring

theorem Cover.normalized : length₂ (signal c) = 1 :=
  unit_length (by rw [C.energy]; have h := P.size; positivity)

theorem Cover.read (v : P.Site) :
    P.amplify (signal c) v = oldValue (c v) / Real.sqrt 3 := by
  have h : 0 < (P.N:ℝ) := Nat.cast_pos.mpr P.size
  rw [amplify,signal,unitDir,length₂,C.energy,Real.sqrt_mul h.le]
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  field_simp

theorem Cover.conditional_square (v : P.Site) :
    (P.amplify (signal c) v)^2 = if c v = 0 then 3 else 1/3 := by
  rw [C.read,div_pow,Real.sq_sqrt (by norm_num)]
  unfold oldValue
  split <;> norm_num

theorem Cover.empirical (t : ℝ → ℝ) :
    P.roots.mean (fun v => t (P.amplify (signal c) v)) =
      (t (3 / Real.sqrt 3) + 3 * t (-1 / Real.sqrt 3)) / 4 := by
  simp_rw [C.read]
  rw [roots,Law.mean_uniform,P.sites,C.uniform (fun i => t (oldValue i / Real.sqrt 3))]
  have h : 0 < (P.N:ℝ) := Nat.cast_pos.mpr P.size
  norm_num [Fin.sum_univ_succ,oldValue]
  field_simp

end GaussianWave.Clique

end

/-! Uniform quantitative separation from every wave scale after forgetting fibers. -/
noncomputable section
namespace GaussianWave.Clique
open Types.Parts Counting Config Config.Numbering Superposition Matrix MeasureTheory
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
variable {V : Type} {B : Types Unit} (D : TypedTree B V) (E : Expanding B)
    {P : B.Parts} {g : Shuffle P.color} {c : P.Site → Fin 4}

theorem probes : cut (3 / Real.sqrt 3) = 1 ∧ cut (-1 / Real.sqrt 3) = 0 := by
  have s : 0 < Real.sqrt 3 := by positivity
  have a : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have b : 1/2 ≤ 3 / Real.sqrt 3 := (le_div_iff₀ s).mpr (by linarith)
  have d : -1 / Real.sqrt 3 ≤ -(1/2) := (div_le_iff₀ s).mpr (by linarith)
  rw [cut,min_eq_left (le_max_of_le_right (by linarith)),cut,max_eq_left (by linarith),
    min_eq_right zero_le_one]
  exact ⟨rfl,rfl⟩

variable (C : Cover P g c)
include C

include E in
theorem Cover.regular : D.IsRegular (-1) := by
  rw [Band.regular_band E,Band.forward,C.cubic]
  norm_num

theorem Cover.gap {l : ℝ} (r : D.IsRegular l) (k : ℕ) :
    1/12 ≤ Xi D E k l (P.empirical D E g (P.amplify (signal c))) := by
  apply le_ciInf
  intro s
  have t := root_control D E k balance (P.empirical D E g (P.amplify (signal c)))
    (waveProfile D E l s)
  rw [wave_half D E r,root_empirical] at t
  simp only [balance,C.empirical cut,probes.1,probes.2] at t
  linarith [(abs_le.mp t).1]

theorem Cover.planted :
    D.IsRegular (-1) ∧ ∃ ψ : P.Site → ℝ, length₂ ψ = 1 ∧
    P.matrix (P.draw g) *ᵥ ψ = (-1:ℝ) • ψ ∧
    (∀ v, (P.amplify ψ v)^2 = if c v = 0 then 3 else 1/3) ∧
    ∀ k : ℕ, 1/12 ≤ Xi D E k (-1) (P.empirical D E g (P.amplify ψ)) :=
  ⟨C.regular D E,signal c,C.normalized,C.eigen,C.conditional_square,C.gap D E (C.regular D E)⟩

end GaussianWave.Clique

end
