import GaussianWave.TreeNoise
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dyadic residues of equal-width bins

Choose the period after fixing the resolution. On a sufficiently long
central interval, each residue can represent only one integer, even
after an arbitrary translation of the signal.
-/

noncomputable section
namespace GaussianWave.Quant
open MeasureTheory Filter Topology Set Counting Real
open scoped Classical
variable {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
variable {a : ℝ} {L : ℕ}

abbrev Symbol (L : ℕ) := Fin (2^L)

def bin (a : ℝ) (L : ℕ) (x : ℝ) : Symbol L :=
  (ZMod.finEquiv (2^L)).symm (⌊a*x⌋ : ℤ)

theorem measurable_bin (a : ℝ) (L : ℕ) : Measurable (bin a L) :=
  (measurable_of_countable (fun n : ℤ => (ZMod.finEquiv (2^L)).symm n)).comp
    (measurable_const.mul measurable_id).floor

def code (a : ℝ) (L : ℕ) (f : Vec d) (x : Vec d) := fun i => bin a L (f i + x i)

theorem measurable_code (a : ℝ) (L : ℕ) (f : Vec d) : Measurable (code a L f) :=
  measurable_pi_lambda _ (fun i => (measurable_bin a L).comp
    (measurable_const.add (measurable_pi_apply i)))

theorem unique_floor (ha : 0 < a) {R : ℝ} (h : 2*a*R+1 < (2:ℝ)^L)
    {f x y : ℝ} (p : |x| ≤ R) (q : |y| ≤ R) (e : bin a L (f+x) = bin a L (f+y)) :
    ⌊a*(f+x)⌋ = ⌊a*(f+y)⌋ := by
  have r := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2^L)).mp
    ((ZMod.finEquiv (2^L)).symm.injective e)
  apply Eq.symm
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs r
  rw [Int.natAbs_natCast]
  suffices w : |((⌊a*(f+y)⌋ : ℤ) : ℝ) - (⌊a*(f+x)⌋ : ℤ)| < (2:ℝ)^L by
    rw [← Nat.cast_lt (α := ℝ), Int.cast_natAbs,Int.cast_abs,Int.cast_sub]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using w
  obtain ⟨p₁,p₂⟩ := abs_le.mp p
  obtain ⟨q₁,q₂⟩ := abs_le.mp q
  rw [abs_lt]
  constructor
  · nlinarith [Int.floor_le (a*(f+x)),Int.lt_floor_add_one (a*(f+y))]
  · nlinarith [Int.floor_le (a*(f+y)),Int.lt_floor_add_one (a*(f+x))]

theorem floor_interval (ha : 0 < a) {x : ℝ} {j : ℤ} :
    ⌊a*x⌋ = j ↔ x ∈ Ico ((j:ℝ)/a) ((j+1:ℝ)/a) := by
  rw [Int.floor_eq_iff,mem_Ico,div_le_iff₀ ha,lt_div_iff₀ ha,mul_comm]

def weight (a x : ℝ) := Real.exp (-a⁻¹ * x^2)

theorem weight_integrable (ha : 0 < a) : Integrable (weight a) :=
  integrable_exp_neg_mul_sq (inv_pos.mpr ha)

theorem tail_small (ha : 0 < a) :
    ∃ R : ℝ, (∫ x in {x : ℝ | R < |x|}, weight a x) ≤ a⁻¹ ^ 2 := by
  let S (r : ℝ) := {x : ℝ | r < |x|}
  have h := tendsto_setIntegral_of_antitone (s := S) (fun _ => measurableSet_lt
      measurable_const measurable_id.abs) (fun _ _ b _ e => lt_of_le_of_lt b e)
      ⟨0,(weight_integrable ha).integrableOn⟩
  have p : (⋂ r, S r) = ∅ := eq_empty_iff_forall_notMem.mpr fun x u =>
    (lt_irrefl |x| (mem_iInter.mp u |x|))
  rw [p,setIntegral_empty] at h
  exact (h.eventually (ge_mem_nhds (by positivity : 0 < a⁻¹ ^ 2))).exists

end GaussianWave.Quant

end

/-!
# Finite-output laws and their Shannon entropy
-/

noncomputable section
namespace GaussianWave.Quant
open MeasureTheory Filter Topology Set Counting Real
open scoped Classical
variable {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]

section
variable {Ω F : Type} [MeasurableSpace Ω] [Fintype F] [MeasurableSpace F]
  [MeasurableSingletonClass F] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Ω → F}

def cell (Q : Ω → F) (j : F) := {x | Q x = j}

omit [Fintype F] in
theorem cell_meas (q : Measurable Q) (j) : MeasurableSet (cell Q j) :=
  q (measurableSet_singleton j)

theorem by_cells (q : Measurable Q) (u : F → ℝ) :
    Integrable (fun x => u (Q x)) P ∧
    (∫ x, u (Q x) ∂P) = ∑ j, P.real (cell Q j) * u j := by
  let f (j : F) := (cell Q j).indicator (fun _ => u j)
  have e : (fun x => u (Q x)) = fun x => ∑ j, f j x := by
    funext x
    simp [f,cell,Set.indicator,eq_comm]
  have s (j : F) (_ : j ∈ Finset.univ) : Integrable (f j) P :=
    (integrable_const _).indicator (cell_meas q j)
  rw [e]
  refine ⟨integrable_finset_sum _ s,?_⟩
  rw [integral_finset_sum _ s]
  exact Finset.sum_congr rfl (fun j _ => integral_indicator_const _ (cell_meas q j))

def distribution (P : Measure Ω) [IsProbabilityMeasure P] (q : Measurable Q) : Law F where
  p j := P.real (cell Q j)
  nonneg _ := measureReal_nonneg
  mass := by simpa using (by_cells (P := P) q (fun _ => 1)).2.symm

theorem mass_positive (q : Measurable Q) :
    ∀ᵐ x ∂P, 0 < (distribution P q).p (Q x) := by
  have a : ∀ᵐ x ∂P, ∀ j, Q x = j → 0 < (distribution P q).p j := by
    rw [ae_all_iff]
    intro j
    by_cases p : 0 < (distribution P q).p j
    · exact ae_of_all _ fun _ _ => p
    rw [ae_iff]
    have e : P (cell Q j) = 0 :=
      (measureReal_eq_zero_iff (by finiteness)).mp (le_antisymm (le_of_not_gt p) ((distribution P q).nonneg j))
    exact measure_mono_null (fun x h => by
      change Q x = j
      by_contra b
      exact h (fun a => (b a).elim)) e
  exact a.mono (fun _ h => h _ rfl)

theorem entropy_sum (q : Measurable Q) :
    (∫ x, log ((distribution P q).p (Q x)) ∂P) = -H (distribution P q).p := by
  rw [(by_cells q (fun j => log ((distribution P q).p j))).2,H,neg_neg]
  rfl

end
theorem entropy_lower {F : Type} [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] {Q : Vec d → F} (q : Measurable Q)
    (e : FiniteEntropy μ) {φ : Vec d → ℝ} (i : Integrable φ μ)
    (b : ∀ j, IntegrableOn (fun x => exp (φ x)) (cell Q j) ∧
      (∫ x in cell Q j, exp (φ x)) ≤ 1) :
    entropy μ + (∫ x, φ x ∂μ) ≤ H (distribution μ q).p := by
  let P := distribution μ q
  let w (j : F) := (cell Q j).indicator (fun x => P.p j * exp (φ x))
  have t (j : F) (_ : j ∈ Finset.univ) : Integrable (w j) :=
    (integrable_indicator_iff (cell_meas q j)).mpr ((b j).1.const_mul _)
  have B : (∫ x, ∑ j, w j x) ≤ 1 := by
    rw [integral_finset_sum _ t,← P.mass]
    apply Finset.sum_le_sum
    intro j _
    unfold w
    rw [integral_indicator (cell_meas q j),integral_const_mul]
    exact mul_le_of_le_one_right (P.nonneg j) (b j).2
  let ψ x := log (P.p (Q x)) + φ x
  let u x := ψ x - logDensity μ x + 1
  let v x := if 0 < P.p (Q x) then u x else 0
  have c : u =ᵐ[μ] v := (mass_positive q).mono (fun x hx => (if_pos hx).symm)
  have g := (by_cells (P := μ) q (fun j => log (P.p j))).1
  have j : Integrable ψ μ := g.add i
  have r : Integrable u μ := (j.sub e.2).add (integrable_const (1:ℝ))
  have h := integral_mono ((integrable_rnDeriv_smul_iff e.1).mpr (r.congr c))
    (integrable_finset_sum _ t) (fun x => by
      simp only [w,cell,Set.indicator,mem_setOf_eq,Finset.sum_ite_eq,Finset.mem_univ,
        if_true,smul_eq_mul,v]
      split
      next hx =>
        have a := variational_point (μ.rnDeriv volume x).toReal (ψ x) ENNReal.toReal_nonneg
        rw [show exp (ψ x) = P.p (Q x) * exp (φ x) by
          unfold ψ
          rw [exp_add,exp_log hx]] at a
        exact a
      next => rw [mul_zero]; exact mul_nonneg (P.nonneg _) (exp_pos _).le)
  rw [integral_rnDeriv_smul e.1,← integral_congr_ae c] at h
  have z := h.trans B
  unfold u at z
  rw [integral_add (show Integrable (fun x => ψ x - logDensity μ x) μ from j.sub e.2)
      (integrable_const _),integral_sub j e.2, integral_const,show μ.real univ = 1 by simp,
    one_smul] at z
  unfold ψ P at z
  rw [integral_add g i,entropy_sum q] at z
  unfold entropy
  linarith

end GaussianWave.Quant

end

/-!
# A period with a uniform weighted cell bound

Choose L so each residue captures at most one interval in the center.
The entire weighted tail costs at most a⁻² outside the center.
-/

noncomputable section
namespace GaussianWave.Quant
open MeasureTheory Filter Topology Set Counting Real
open scoped Classical
variable {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
variable {a : ℝ} {L : ℕ}

def part (a : ℝ) (L : ℕ) (f : ℝ) (j : Symbol L) := {x : ℝ | bin a L (f+x) = j}

theorem measurable_part (a : ℝ) (L : ℕ) (f : ℝ) (j : Symbol L) :
    MeasurableSet (part a L f j) :=
  ((measurable_bin a L).comp (measurable_const.add measurable_id)) (measurableSet_singleton j)

theorem central (ha : 0 < a) {R : ℝ} (h : 2*a*R+1 < (2:ℝ)^L) (f : ℝ) (j : Symbol L) :
    (∫ x in part a L f j ∩ {x | |x| ≤ R}, weight a x) ≤ a⁻¹ := by
  let A := part a L f j ∩ {x | |x| ≤ R}
  rcases A.eq_empty_or_nonempty with e | ⟨y,p,q⟩
  · change (∫ x in A, weight a x) ≤ _
    rw [e,setIntegral_empty]
    positivity
  let n := ⌊a*(f+y)⌋
  let U := Ico ((n:ℝ)/a-f) (((n:ℝ)+1)/a-f)
  have sub : A ⊆ U := by
    intro x s
    have t := (floor_interval ha).mp (unique_floor ha h (f := f) (x := x) (y := y)
      s.2 q (s.1.trans p.symm))
    exact ⟨sub_le_iff_le_add'.mpr t.1,lt_sub_iff_add_lt'.mpr t.2⟩
  refine (setIntegral_mono_set (weight_integrable ha).integrableOn
    (ae_of_all _ fun x => (exp_pos _).le) (ae_of_all _ fun x => sub (a := x))).trans ?_
  have r : IntegrableOn (fun _ => (1:ℝ)) U volume :=
    integrableOn_const (by exact measure_Ico_lt_top.ne)
  refine (setIntegral_mono_on (weight_integrable ha).integrableOn r measurableSet_Ico
    (fun x _ => exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (sq_nonneg _)))).trans ?_
  rw [setIntegral_one_eq_measureReal,volume_real_Ico]
  rw [max_le_iff]
  constructor
  · ring_nf; exact le_rfl
  · positivity

def Good (a : ℝ) (L : ℕ) :=
  ∀ f j, (∫ x in part a L f j, weight a x) ≤ a⁻¹ + a⁻¹ ^ 2

theorem good_period (ha : 0 < a) : ∃ L, Good a L := by
  obtain ⟨R,b⟩ := tail_small ha
  obtain ⟨L,h⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).eventually
    (eventually_gt_atTop (2*a*R+1))).exists
  refine ⟨L,fun f j => ?_⟩
  let A := part a L f j
  let S := {x : ℝ | |x| ≤ R}
  have m : MeasurableSet S := measurableSet_le measurable_id.abs measurable_const
  have e : A ∩ S ∪ A \ S = A := by grind
  change (∫ x in A, weight a x) ≤ _
  rw [← e,setIntegral_union (Set.disjoint_left.mpr (fun _ p q => q.2 p.2)) ((measurable_part _ _ _ _).diff m)
    (weight_integrable ha).integrableOn (weight_integrable ha).integrableOn]
  refine add_le_add (central ha h f j) (le_trans ?_ b)
  exact setIntegral_mono_set (weight_integrable ha).integrableOn
    (ae_of_all _ fun x => (exp_pos _).le) (ae_of_all _ fun _ u => lt_of_not_ge u.2)

end GaussianWave.Quant

end

/-!
# A joint entropy estimate uniform in the signal and dimension

The correction per coordinate is at most log(1 + 1/a) plus the
mean square of the noise divided by a. Zero masses are allowed.
-/

noncomputable section
namespace GaussianWave.Quant
open MeasureTheory Filter Topology Set Counting Real
open scoped Classical
variable {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
variable {a : ℝ} {L : ℕ}

def base (a : ℝ) := log a - log (1+a⁻¹)
def penalty (a : ℝ) (x : Vec d) := d * base a - a⁻¹ * (x ⬝ᵥ x)
def piece (a : ℝ) (L : ℕ) (f : ℝ) (j : Symbol L) :=
  (part a L f j).indicator (fun x => exp (base a) * weight a x)

theorem piece_bound (ha : 0 < a) (g : Good a L) (f : ℝ) (j : Symbol L) :
    Integrable (piece a L f j) ∧ 0 ≤ (∫ x, piece a L f j x) ∧
    (∫ x, piece a L f j x) ≤ 1 := by
  refine ⟨((weight_integrable ha).const_mul _).indicator (measurable_part _ _ _ _),
    integral_nonneg (Set.indicator_nonneg (fun _ _ => mul_nonneg (exp_pos _).le (exp_pos _).le)),?_⟩
  unfold piece
  rw [integral_indicator (measurable_part _ _ _ _),integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (g f j) (exp_pos _).le).trans ?_
  rw [base,exp_sub,exp_log ha,exp_log (by positivity)]
  field_simp
  exact le_rfl

theorem piece_product (a : ℝ) (L : ℕ) (f : Vec d) (j : Fin d → Symbol L) :
    (cell (code a L f) j).indicator (fun x => exp (penalty a x)) =
    fun x => ∏ i, piece a L (f i) (j i) (x i) := by
  funext x
  by_cases h : code a L f x = j
  · rw [indicator_of_mem (show x ∈ cell (code a L f) j from h)]
    have t (i : Fin d) : x i ∈ part a L (f i) (j i) := congrFun h i
    simp only [piece,indicator_of_mem (t _),weight,← exp_sum,← exp_add]
    rw [penalty,dotProduct,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    simp only [sq,neg_mul,sub_eq_add_neg]
  · rw [indicator_of_notMem (show x ∉ cell (code a L f) j from h)]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem
      (show x i ∉ part a L (f i) (j i) from hi) _)).symm

theorem cell_bound (ha : 0 < a) (g : Good a L) (f : Vec d) (j : Fin d → Symbol L) :
    IntegrableOn (fun x => exp (penalty a x)) (cell (code a L f) j) ∧
    (∫ x in cell (code a L f) j, exp (penalty a x)) ≤ 1 := by
  let p (i : Fin d) := piece a L (f i) (j i)
  have m := cell_meas (measurable_code a L f) j
  rw [← integrable_indicator_iff m,← integral_indicator m,piece_product]
  refine ⟨Integrable.fintype_prod (μ := fun _ => volume) (f := p)
    (fun i => (piece_bound ha g _ _).1),?_⟩
  rw [integral_fintype_prod_volume_eq_prod p]
  exact Finset.prod_le_one (fun _ _ => (piece_bound ha g _ _).2.1)
      (fun _ _ => (piece_bound ha g _ _).2.2)

def discrete (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (a : ℝ) (L : ℕ) (f : Vec d) :=
  distribution μ (measurable_code a L f)

theorem residue_lower (ha : 0 < a) (g : Good a L) (f : Vec d) (e : FiniteEntropy μ)
    (u : SecondMoment μ) :
    entropy μ + d * base a - a⁻¹ * moment μ ≤ H (discrete μ a L f).p := by
  have b := entropy_lower (measurable_code a L f) e
    (show Integrable (penalty a) μ from (integrable_const _).sub (u.const_mul _))
    (cell_bound ha g f)
  unfold penalty at b
  rw [integral_sub (integrable_const _) (u.const_mul _),integral_const,
    show μ.real univ = 1 by simp,one_smul,integral_const_mul,← add_sub_assoc] at b
  exact b

end GaussianWave.Quant

end

/-!
# The finite-bin upper estimate from one unfolded cube

The chosen cube is always contained in the residue cell, for every
period. Only a lower bound on its probability is needed.
-/

noncomputable section
namespace GaussianWave.Quant
open MeasureTheory Filter Topology Set Counting Real
open scoped Classical
variable {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
variable {a : ℝ} {φ : Vec d → ℝ}

structure Smooth (μ : Measure (Vec d)) (φ : Vec d → ℝ) : Prop where
  finite : FiniteEntropy μ
  second : SecondMoment μ
  continuous : Continuous φ
  density : ∀ᵐ x ∂volume, (μ.rnDeriv volume x).toReal = exp (φ x)
  bound : ∃ g : Vec d → ℝ, Integrable g μ ∧ ∀ x y, ‖y - x‖ ≤ 1 → -φ y ≤ g x

def corner (a : ℝ) (x : Vec d) (i : Fin d) := (⌊a*x i⌋:ℝ)/a
def upper (a : ℝ) (x : Vec d) (i : Fin d) := ((⌊a*x i⌋:ℝ)+1)/a
def cube (a : ℝ) (x : Vec d) := univ.pi (fun i => Ico (corner a x i) (upper a x i))

theorem cube_meas (a : ℝ) (x : Vec d) : MeasurableSet (cube a x) :=
  MeasurableSet.pi (countable_univ) (fun _ _ => measurableSet_Ico)

theorem cube_vol (ha : 0 < a) (x : Vec d) : volume.real (cube a x) = (a⁻¹)^d := by
  have q (i : Fin d) : upper a x i - corner a x i = a⁻¹ := by
    unfold upper corner
    ring
  unfold cube Measure.real
  rw [Real.volume_pi_Ico]
  simp [q,ENNReal.toReal_ofReal (by positivity : 0 ≤ a⁻¹)]

theorem cube_mem (ha : 0 < a) (x : Vec d) : x ∈ cube a x :=
  fun _ _ => (floor_interval ha).mp rfl

theorem cube_close (ha : 0 < a) {x y : Vec d} (z : y ∈ cube a x) :
    ‖y - x‖ ≤ a⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have u := z i (mem_univ i)
  have v := cube_mem ha x i (mem_univ i)
  have r : upper a x i - corner a x i = a⁻¹ := by unfold upper corner; ring
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [u.1,u.2,v.1,v.2]

theorem cube_subset (ha : 0 < a) (L : ℕ) (x : Vec d) :
    cube a x ⊆ cell (code a L 0) (code a L 0 x) := by
  intro y h
  funext i
  have q : ⌊a * y i⌋ = ⌊a * x i⌋ := (floor_interval ha).mpr (h i (mem_univ i))
  simp [code,bin,q]

def price (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (a : ℝ) (L : ℕ) (x : Vec d) :=
  -log ((discrete μ a L 0).p (code a L 0 x)) - d * log a

theorem Smooth.price_le (h : Smooth μ φ) (ha : 0 < a) (L : ℕ) {x : Vec d} {c : ℝ}
    (b : ∀ y, ‖y-x‖ ≤ a⁻¹ → -φ y ≤ c) : price μ a L x ≤ c := by
  have f : volume (cube a x) ≠ ⊤ := by
    intro t
    have u := cube_vol ha x
    rw [Measure.real,t,ENNReal.toReal_top] at u
    exact (by positivity : 0 < (a⁻¹)^d).ne u
  have l : (a⁻¹)^d * exp (-c) ≤ (discrete μ a L 0).p (code a L 0 x) := by
    rw [← cube_vol ha x,← smul_eq_mul,← setIntegral_const]
    apply le_trans _ (measureReal_mono (μ := μ) (cube_subset ha L x))
    rw [← Measure.setIntegral_toReal_rnDeriv h.finite.1]
    have bc : IntegrableOn (fun _ => exp (-c)) (cube a x) volume := integrableOn_const f
    refine integral_mono_ae bc Measure.integrable_toReal_rnDeriv.integrableOn ?_
    filter_upwards [ae_restrict_mem (cube_meas a x),ae_restrict_of_ae h.density] with y z e
    rw [e]
    exact exp_le_exp.mpr (neg_le.mp (b y (cube_close ha z)))
  have e := log_le_log (by positivity) l
  rw [log_mul (by positivity) (exp_pos _).ne',log_pow,log_inv,log_exp] at e
  unfold price
  linarith

end GaussianWave.Quant

end

/-!
# Recovery of differential entropy by a common sequence of finite labelings
-/

noncomputable section
namespace GaussianWave.Quant
open MeasureTheory Filter Topology Set Counting Real
open scoped Classical
variable {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
variable {φ : Vec d → ℝ}

def step (n : ℕ) : ℝ := n + 1
theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
def bits (n : ℕ) := (good_period (step_pos n)).choose
theorem bits_good (n : ℕ) : Good (step n) (bits n) := (good_period (step_pos n)).choose_spec

theorem fine : Tendsto (fun n => (step n)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_mono (fun n => by show (n:ℝ) ≤ step n; unfold step; linarith)
    tendsto_natCast_atTop_atTop

theorem rate_zero : Tendsto (fun n => log (1+(step n)⁻¹)) atTop (𝓝 0) := by
  simpa using (fine.const_add 1).log (by simp)

def excess (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (φ : Vec d → ℝ) (n : ℕ) (x : Vec d) :=
  max (price μ (step n) (bits n) x + φ x) 0

omit [IsProbabilityMeasure μ] in
theorem Smooth.log_ae (h : Smooth μ φ) : logDensity μ =ᵐ[μ] φ := by
  filter_upwards [h.finite.1.ae_le h.density] with x p
  change log ((μ.rnDeriv volume x).toReal) = _
  rw [p,log_exp]

theorem Smooth.excess_zero (h : Smooth μ φ) (x : Vec d) :
    Tendsto (fun n => excess μ φ n x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨δ,b,q⟩ := Metric.continuousAt_iff.mp (h.continuous.continuousAt (x := x))
    (ε/2) (half_pos e)
  filter_upwards [fine.eventually (gt_mem_nhds b)] with n p
  rw [Real.dist_eq,sub_zero,excess,abs_of_nonneg (le_max_right _ _),max_lt_iff]
  refine ⟨lt_of_le_of_lt ?_ (half_lt_self e),e⟩
  rw [← le_sub_iff_add_le]
  refine h.price_le (step_pos n) _ (fun y r => ?_)
  have t := q (show dist y x < δ by rw [dist_eq_norm]; exact r.trans_lt p)
  rw [Real.dist_eq,abs_lt] at t
  linarith

theorem price_integrable (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (a : ℝ) (L : ℕ) :
    Integrable (price μ a L) μ :=
  (by_cells (P := μ) (measurable_code a L 0)
    (fun j => -log ((discrete μ a L 0).p j) - d*log a)).1

theorem Smooth.excess_integrable (h : Smooth μ φ) (n : ℕ) :
    Integrable (excess μ φ n) μ :=
  ((price_integrable μ _ _).add (h.finite.2.congr h.log_ae)).pos_part

theorem Smooth.excess_limit (h : Smooth μ φ) :
    Tendsto (fun n => ∫ x, excess μ φ n x ∂μ) atTop (𝓝 0) := by
  obtain ⟨g,u,p⟩ := h.bound
  have w := (u.add (h.finite.2.congr h.log_ae)).pos_part
  have e := tendsto_integral_of_dominated_convergence (F := excess μ φ) (f := fun _ => 0)
    (fun x => max (g x + φ x) 0)
    (fun n => (h.excess_integrable n).aestronglyMeasurable) w
    (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,excess,abs_of_nonneg (le_max_right _ _)]
      refine max_le_max (add_le_add ?_ le_rfl) le_rfl
      apply h.price_le (step_pos n)
      intro y r
      apply p
      exact r.trans (inv_le_one_of_one_le₀ (by unfold step; simp)))
    (ae_of_all _ (h.excess_zero))
  simpa using e

def adjusted (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (n : ℕ) :=
  H (discrete μ (step n) (bits n) 0).p - d * log (step n)

theorem price_mean (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (n : ℕ) :
    (∫ x, price μ (step n) (bits n) x ∂μ) = adjusted μ n := by
  let q := measurable_code (d := d) (step n) (bits n) 0
  have e := (by_cells (P := μ) q (fun j => log ((distribution μ q).p j))).1
  unfold price discrete
  rw [integral_sub (show Integrable (fun x => -log ((distribution μ q).p (code (step n) (bits n) 0 x))) μ from e.neg) (integrable_const _),integral_neg,entropy_sum q,neg_neg,
    integral_const,show μ.real univ = 1 by simp,one_smul]
  rfl

theorem Smooth.limit (h : Smooth μ φ) :
    Tendsto (adjusted μ) atTop (𝓝 (entropy μ)) := by
  have v := ((tendsto_const_nhds (x := entropy μ)).sub
    (rate_zero.const_mul (d:ℝ))).sub (fine.mul_const (moment μ))
  have u := h.excess_limit.const_add (entropy μ)
  rw [mul_zero,zero_mul,sub_zero,sub_zero] at v
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le v u
  · intro n
    have a := residue_lower (step_pos n) (bits_good n) 0 h.finite h.second
    unfold base at a
    unfold adjusted
    linarith
  · intro n
    have e := integral_mono ((price_integrable μ (step n) (bits n)).add
      (h.finite.2.congr h.log_ae)) (h.excess_integrable n) (fun _ => le_max_left _ _)
    simp only [Pi.add_apply] at e
    rw [integral_add (price_integrable _ _ _) (h.finite.2.congr h.log_ae),
      price_mean,← integral_congr_ae h.log_ae] at e
    unfold entropy
    linarith

end GaussianWave.Quant

end

/-!
# Entropy recovery for every invertible linear image of Gaussian smoothing
-/

noncomputable section
namespace GaussianWave.Quant
open MeasureTheory Filter Topology Set Counting Real
open scoped Classical
variable {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
open Matrix
variable {s : ℝ} {M : Cov d} {γ : Measure (Vec d)} [IsProbabilityMeasure γ]

theorem matrix_density {f : Vec d → ℝ} {u : Vec d → Vec d}
    (p : PositiveDensity μ f u) (h : IsUnit M.det) :
    ∀ᵐ y ∂volume, ((μ.map M.mulVec).rnDeriv volume y).toReal =
      exp (log (f (M⁻¹ *ᵥ y)) - log |M.det|) := by
  let c := ENNReal.ofReal |M.det⁻¹|
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero h.ne_zero))).ne'
  have m : volume ≪ μ.map M.mulVec := by
    have t := p.reverse_ac.map (matrix_embedding h).measurable
    have w : volume.map M.mulVec = c • volume := Real.map_matrix_volume_pi_eq_smul_volume_pi h.ne_zero
    rw [w] at t
    exact (Measure.absolutelyContinuous_smul hc).trans t
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (matrix_embedding h).measurable.aemeasurable
  have r : ∀ᵐ y ∂μ.map M.mulVec, logDensity (μ.map M.mulVec) y =
      log (f (M⁻¹ *ᵥ y)) - log |M.det| := by
    rw [(matrix_embedding h).ae_map_iff]
    filter_upwards [(logDensity_matrix h p.ac).2,p.ac.ae_le p.log_eq] with x a b
    rw [a,b,mulVec_mulVec,nonsing_inv_mul _ h,one_mulVec]
  filter_upwards [m.ae_le r,Measure.rnDeriv_pos' m,
    Measure.rnDeriv_lt_top (μ.map M.mulVec) volume] with y a b t
  rw [← a]
  exact (exp_log (ENNReal.toReal_pos b.ne' t.ne)).symm

theorem local_quadratic (M : Cov d) :
    ∃ C : ℝ, ∀ x y : Vec d, ‖y-x‖ ≤ 1 →
      (M *ᵥ y) ⬝ᵥ (M *ᵥ y) ≤ 2 * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x) + C) := by
  obtain ⟨u,_,b⟩ := (isCompact_closedBall (0:Vec d) 1).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    ((quadratic_cont _).comp (continuous_applyMatrix M)).continuousOn
  refine ⟨(M *ᵥ u) ⬝ᵥ (M *ᵥ u),fun x y p => ?_⟩
  have r := b (show x-y ∈ Metric.closedBall (0:Vec d) 1 by
    rw [Metric.mem_closedBall,dist_zero_right,norm_sub_rev]; exact p)
  change (M *ᵥ (x-y)) ⬝ᵥ (M *ᵥ (x-y)) ≤ _ at r
  rw [mulVec_sub] at r
  have a := quadratic_sub (M *ᵥ x) (M *ᵥ x - M *ᵥ y)
  rw [sub_sub_cancel] at a
  exact a.trans (by dsimp at r; linarith)

theorem smooth_image (u : SecondMoment μ) (N : Spherical γ 1) (hs : 0 < s) (h : IsUnit M.det) :
    ∃ φ, Smooth ((hotLaw μ γ s).map M.mulVec) φ := by
  let P := hotLaw μ γ s
  have e := positive_heat μ N hs
  have z := (u.heat N s).matrix M
  have w := z.matrix M⁻¹
  obtain ⟨C,b⟩ := local_quadratic M⁻¹
  refine ⟨fun y => log (densityAt μ s (M⁻¹ *ᵥ y)) - log |M.det|,⟨
    ((heat_finite u N hs).matrix h).1,z,
    ((e.continuous.comp (continuous_applyMatrix _)).log
      (fun _ => (e.positive _).ne')).sub continuous_const,
    matrix_density e h,?_⟩⟩
  haveI := Measure.isProbabilityMeasure_map (μ := P) (matrix_embedding h).measurable.aemeasurable
  have m : Integrable (fun x => (M⁻¹ *ᵥ x) ⬝ᵥ (M⁻¹ *ᵥ x)) (P.map M.mulVec) :=
    w.comp_measurable (continuous_applyMatrix _).measurable
  refine ⟨fun x => log |M.det| - logHeight d s +
    (2*((M⁻¹ *ᵥ x) ⬝ᵥ (M⁻¹ *ᵥ x)+C) + moment μ)/s,?_,?_⟩
  · exact (integrable_const _).add
      ((((m.add (integrable_const C)).const_mul 2).add (integrable_const _)).div_const s)
  · intro x y r
    have a := height_lower u hs (M⁻¹ *ᵥ y)
    have t := div_le_div_of_nonneg_right (add_le_add (b x y r) (le_refl (moment μ))) hs.le
    linarith

end GaussianWave.Quant

end
