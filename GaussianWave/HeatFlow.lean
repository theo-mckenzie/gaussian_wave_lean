import GaussianWave.StarWeights
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.IdentDistrib
import Mathlib.Topology.Instances.Matrix

/-!
# Conditional variance for a real score vector

The probability space need not be finite or discrete. The conditional score
identity is coordinatewise almost everywhere. Each product is integrable
by the scalar L² hypotheses.
-/

noncomputable section
namespace GaussianWave
open MeasureTheory Filter Matrix
open scoped BigOperators

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

def ScoreL2 (μ : Measure Ω) (u : Ω → ι → ℝ) : Prop :=
  ∀ i, MemLp (fun ω => u ω i) 2 μ

/-- The conditional mean of each coordinate of u is the corresponding
coordinate of v, with respect to the sub-σ-algebra m. -/
structure Projected (μ : Measure Ω) (m : MeasurableSpace Ω)
    (u v : Ω → ι → ℝ) : Prop where
  le : m ≤ m₀
  ae : ∀ i, μ[fun ω => u ω i | m] =ᵐ[μ] fun ω => v ω i

variable {u v : Ω → ι → ℝ}

omit [Fintype ι] in
theorem ScoreL2.sub (hu : ScoreL2 μ u) (hv : ScoreL2 μ v) :
    ScoreL2 μ (fun ω => u ω - v ω) := fun i => (hu i).sub (hv i)

omit [Fintype κ] in
theorem ScoreL2.matrix (hu : ScoreL2 μ u) (M : Matrix κ ι ℝ) :
    ScoreL2 μ (fun ω => M *ᵥ u ω) := by
  intro i
  exact memLp_finset_sum (f := fun j ω => M i j * u ω j) Finset.univ
    (fun j _ => (hu j).const_mul _)

theorem ScoreL2.dot (hu : ScoreL2 μ u) (hv : ScoreL2 μ v) :
    Integrable (fun ω => u ω ⬝ᵥ v ω) μ := by
  exact integrable_finset_sum (f := fun j ω => u ω j * v ω j) Finset.univ
    (fun j _ => (hu j).integrable_mul (hv j))

theorem ScoreL2.quadratic (hu : ScoreL2 μ u) (Q : Matrix ι ι ℝ) :
    Integrable (fun ω => energy Q (u ω)) μ := hu.dot (hu.matrix Q)

omit [Fintype ι] in
theorem Projected.l2 (proj : Projected μ m u v) (hu : ScoreL2 μ u) : ScoreL2 μ v :=
  fun i => (hu i).condExp.ae_eq (proj.ae i)

variable [IsFiniteMeasure μ]

omit [Fintype ι] in
theorem Projected.test (proj : Projected μ m u v) (hu : ScoreL2 μ u)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) (hmeas : AEStronglyMeasurable[m] f μ) (i : ι) :
    (∫ ω, f ω * u ω i ∂μ) = ∫ ω, f ω * v ω i ∂μ := by
  change (∫ ω, (f * (fun w => u w i)) ω ∂μ) = _
  rw [← integral_condExp proj.le]
  exact integral_congr_ae ((condExp_mul_of_aestronglyMeasurable_left hmeas
    (hf.integrable_mul (hu i)) ((hu i).integrable (by norm_num))).trans
    ((EventuallyEq.refl _ _).mul (proj.ae i)))

theorem Projected.cross (proj : Projected μ m u v) (hu : ScoreL2 μ u)
    (Q : Matrix ι ι ℝ) :
    (∫ ω, (Q *ᵥ v ω) ⬝ᵥ u ω ∂μ) = ∫ ω, energy Q (v ω) ∂μ := by
  have hv := proj.l2 hu
  have hq := hv.matrix Q
  have hg (i : ι) : AEStronglyMeasurable[m] (fun ω => (Q *ᵥ v ω) i) μ := by
    have h (j : ι) : AEStronglyMeasurable[m] (fun ω => v ω j) μ :=
      stronglyMeasurable_condExp.aestronglyMeasurable.congr (proj.ae j)
    classical
    change AEStronglyMeasurable[m] (fun ω => ∑ j, Q i j * v ω j) μ
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((h j).const_mul (Q i j)).add ih
  simp_rw [energy, dotProduct_comm (v _) _, dotProduct]
  rw [integral_finset_sum, integral_finset_sum]
  · exact Finset.sum_congr rfl fun i _ => proj.test hu (hq i) (hg i) i
  · exact fun i _ => (hq i).integrable_mul (hv i)
  · exact fun i _ => (hq i).integrable_mul (hu i)

theorem energy_sub (Q : Matrix ι ι ℝ) (hQ : Qᵀ = Q) (x y : ι → ℝ) :
    energy Q (x - y) = energy Q x + energy Q y - 2 * ((Q *ᵥ y) ⬝ᵥ x) := by
  have he : y ⬝ᵥ Q *ᵥ x = (Q *ᵥ y) ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ]
  simp only [energy, mulVec_sub, sub_dotProduct, dotProduct_sub, he, dotProduct_comm x (Q *ᵥ y)]
  ring

/-- Matrix-weighted conditional variance, including the cross-term calculation. -/
theorem Projected.variance (proj : Projected μ m u v) (hu : ScoreL2 μ u)
    (Q : Matrix ι ι ℝ) (hQ : Qᵀ = Q) :
    (∫ ω, energy Q (u ω - v ω) ∂μ) =
      (∫ ω, energy Q (u ω) ∂μ) - ∫ ω, energy Q (v ω) ∂μ := by
  have hv := proj.l2 hu
  simp_rw [energy_sub Q hQ]
  have hi : Integrable (fun ω => energy Q (u ω) + energy Q (v ω)) μ :=
    (hu.quadratic Q).add (hv.quadratic Q)
  rw [integral_sub hi (((hv.matrix Q).dot hu).const_mul 2),
    integral_add (hu.quadratic Q) (hv.quadratic Q), integral_const_mul, proj.cross hu]
  ring

omit [IsFiniteMeasure μ] in
theorem integral_energy_eq_zero_iff (hu : ScoreL2 μ u) (hv : ScoreL2 μ v)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    (∫ ω, energy Q (u ω - v ω) ∂μ) = 0 ↔ u =ᵐ[μ] v := by
  have hnn : 0 ≤ fun ω => energy Q (u ω - v ω) := by
    intro ω
    simpa only [star_trivial] using hQ.posSemidef.2 (u ω - v ω)
  rw [integral_eq_zero_iff_of_nonneg hnn ((hu.sub hv).quadratic Q)]
  simp only [EventuallyEq, Pi.zero_apply, posDef_energy_zero_iff hQ, sub_eq_zero]

end GaussianWave

end

/-!
# The local Fisher comparison on a real star

At a fixed positive time only the conditional score identity and square
integrability are used. The probability space is the standardized star itself.
-/

noncomputable section
namespace GaussianWave

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder

abbrev Vec (d : ℕ) := Fin d → ℝ

/-- The additional relation for the reverse cavity is the diagonal
deletion formula at the other end. All edge equations are then derived. -/
structure Star (d : ℕ) where
  a : Vec d
  b : Fin d → Vec d
  h : Fin d → ℂ
  k : Fin d → ℂ
  g : ℂ
  green : StarGreen a b h g
  rev_pos : ∀ i, 0 < (k i).im
  rev_delete : ∀ i, g + k i * (-g * h i) = k i

variable {d d' : ℕ}

namespace Star

variable (S : Star d)

def K (i : Fin d) := edgeK S.a (S.b i)
def J (i : Fin d) := edgeJ S.a (S.b i)
def Q (i : Fin d) := weight S.a (S.b i) (S.h i)
def q (i : Fin d) := edgeWeight (S.K i) (S.h i)

theorem edge (i : Fin d) :
    EdgeGreen S.a (S.b i) (S.h i) (S.k i) S.g
      (S.h i + S.g * S.h i * S.h i) (-S.g * S.h i) := by
  refine ⟨S.green.pos i, S.rev_pos i, S.green.root, ?_, S.green.edge i, ?_, ?_, ?_,
    S.rev_delete i⟩
  · simpa using S.green.leaves i i
  · ring
  · calc
      _ = -(S.h i) * (S.g + S.k i * (-S.g * S.h i) - S.k i) := by ring
      _ = 0 := by rw [S.rev_delete i, sub_self, mul_zero]
  · ring

theorem coisometry (i : Fin d) : S.J i * (S.J i)ᵀ = 1 := (S.edge i).coisometry

theorem q_posDef (i : Fin d) : (S.q i).PosDef := (S.edge i).q_posDef

theorem q_symm (i : Fin d) : (S.q i)ᵀ = S.q i := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (S.q_posDef i).isHermitian.eq

theorem sum_energy (s : Vec d) : ∑ i, energy (S.Q i) s = s ⬝ᵥ s := by
  rw [energy_sum, show ∑ i, S.Q i = 1 from S.green.sum_weights, energy_one]

end Star

theorem continuous_applyMatrix {n m : Type*} [Fintype n] (A : Matrix m n ℝ) :
    Continuous (fun x => A *ᵥ x) := by
  apply continuous_pi
  intro i
  simp only [mulVec, dotProduct]
  fun_prop

theorem continuous_energy {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    Continuous (energy A) := by
  unfold energy
  have h := continuous_applyMatrix A
  simp only [dotProduct]
  fun_prop

/-- Analytic data for one heated star. The `conditional` field is exactly
E[J s_star | J Z] = s_edge(J Z), in the canonical probability space. -/
structure Scores (S : Star d) where
  μ : Measure (Vec d)
  prob : IsProbabilityMeasure μ
  score : Vec d → Vec d
  edge : Fin d → EdgeVec → EdgeVec
  l2 : ScoreL2 μ score
  conditional : ∀ i, Projected μ (MeasurableSpace.comap (S.J i).mulVec inferInstance)
    (fun z => S.J i *ᵥ score z) (fun z => edge i (S.J i *ᵥ z))

namespace Scores

attribute [instance] prob
variable {S : Star d} (F : Scores S)

def observed (i : Fin d) (z : Vec d) := F.edge i (S.J i *ᵥ z)
def projected (i : Fin d) (z : Vec d) := S.J i *ᵥ F.score z
def starInfo := ∫ z, F.score z ⬝ᵥ F.score z ∂F.μ
def edgeInfo (i : Fin d) := ∫ z, F.observed i z ⬝ᵥ F.observed i z ∂F.μ
def weighted (i : Fin d) := ∫ z, energy (S.q i) (F.observed i z) ∂F.μ
def residual (i : Fin d) :=
  ∫ z, energy (S.Q i) (F.score z - (S.J i)ᵀ *ᵥ F.observed i z) ∂F.μ

theorem observedL2 (i : Fin d) : ScoreL2 F.μ (F.observed i) :=
  (F.conditional i).l2 (F.l2.matrix _)

theorem projectedL2 (i : Fin d) : ScoreL2 F.μ (F.projected i) := F.l2.matrix _

theorem residual_edge (i : Fin d) :
    F.residual i = ∫ z, energy (S.q i) (F.projected i z - F.observed i z) ∂F.μ := by
  unfold residual
  exact integral_congr_ae (Eventually.of_forall fun z => (S.edge i).score_energy _ _)

theorem residual_nonneg (i : Fin d) : 0 ≤ F.residual i :=
  integral_nonneg (fun _ => weight_nonneg _ _ _ (S.green.pos i))

theorem residual_zero_iff (i : Fin d) :
    F.residual i = 0 ↔ F.projected i =ᵐ[F.μ] F.observed i := by
  rw [F.residual_edge]
  exact integral_energy_eq_zero_iff (F.projectedL2 i) (F.observedL2 i) (S.q_posDef i)

theorem residual_zero_everywhere (i : Fin d) (hs : Continuous F.score)
    (he : Continuous (F.edge i)) [F.μ.IsOpenPosMeasure] :
    F.residual i = 0 ↔ F.projected i = F.observed i := by
  rw [F.residual_zero_iff]
  exact Continuous.ae_eq_iff_eq F.μ ((continuous_applyMatrix _).comp hs)
    (he.comp (continuous_applyMatrix _))

theorem residual_identity (i : Fin d) :
    F.residual i = (∫ z, energy (S.Q i) (F.score z) ∂F.μ) - F.weighted i := by
  rw [F.residual_edge]
  have hv := (F.conditional i).variance (F.projectedL2 i) (S.q i) (S.q_symm i)
  refine hv.trans (congrArg (fun w => w - F.weighted i) ?_)
  exact integral_congr_ae (Eventually.of_forall fun z =>
    ((S.edge i).projected_energy (F.score z)).symm)

theorem local_fisher :
    ∑ i, F.residual i = F.starInfo - ∑ i, F.weighted i := by
  simp_rw [F.residual_identity]
  rw [Finset.sum_sub_distrib, ← integral_finset_sum _ (fun i _ => F.l2.quadratic (S.Q i))]
  simp_rw [S.sum_energy]
  rfl

/-- Expected energies of opposite orientations add to the full edge information.
The transported law is a law of real two-component scores. -/
theorem pair_info {S' : Star d'} (G : Scores S') (i : Fin d) (j : Fin d')
    (hc : S'.K j = swap * S.K i * swap) (hk : S'.h j = S.k i)
    (hlaw : IdentDistrib (fun z => swap *ᵥ F.observed i z) (G.observed j) F.μ G.μ) :
    F.weighted i + G.weighted j = F.edgeInfo i := by
  have h := (hlaw.comp (continuous_energy (S'.q j)).measurable).integral_eq
  simp only [Function.comp_apply] at h
  unfold weighted
  rw [← h, ← integral_add ((F.observedL2 i).quadratic _) (((F.observedL2 i).matrix swap).quadratic _)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Star.q, hk]
  exact (S.edge i).pair_energy hc _

end Scores

end GaussianWave

end

/-!
# Balance of directed types and the full Fisher identity

The neighbor slots at a root type a are indexed by Fin (deg a). The
orientations of a type pair need not have equal multiplicity. The only
balance equation is w_a d_ab = w_b d_ba as in the manuscript.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter

variable {T : Type*} [Fintype T] [DecidableEq T]

structure Types (T : Type*) [Fintype T] [DecidableEq T] where
  deg : T → ℕ
  dst : (a : T) → Fin (deg a) → T
  w : T → ℝ
  positive : ∀ a, 0 < w a
  normalized : ∑ a, w a = 1
  balance : ∀ a b, w a * (Finset.univ.filter (fun i => dst a i = b)).card =
    w b * (Finset.univ.filter (fun j => dst b j = a)).card

namespace Types
variable (B : Types T)

def slots (a b : T) := Finset.univ.filter (fun i => B.dst a i = b)

def total (f : (a : T) → Fin (B.deg a) → ℝ) := ∑ a, B.w a * ∑ i, f a i

theorem mem_slots (a b : T) (i : Fin (B.deg a)) :
    i ∈ B.slots a b ↔ B.dst a i = b := by simp [slots]

theorem block_nonempty (a b : T) (h : (B.slots a b).Nonempty) :
    (B.slots b a).Nonempty := by
  have hp : 0 < B.w a * (B.slots a b).card :=
    mul_pos (B.positive a) (by exact_mod_cast Finset.card_pos.mpr h)
  have he : B.w a * (B.slots a b).card = B.w b * (B.slots b a).card := B.balance a b
  rw [he] at hp
  have hq := pos_of_mul_pos_right hp (B.positive b).le
  exact Finset.card_pos.mp (by exact_mod_cast hq)

theorem balanced_block (f : (a : T) → Fin (B.deg a) → ℝ)
    (h : ∀ a i b j, B.dst a i = b → B.dst b j = a → f a i + f b j = 0)
    (a b : T) :
    B.w a * (∑ i ∈ B.slots a b, f a i) = -(B.w b * ∑ j ∈ B.slots b a, f b j) := by
  by_cases hn : (B.slots a b).Nonempty
  · obtain ⟨i, hi⟩ := hn
    obtain ⟨j, hj⟩ := B.block_nonempty a b ⟨i, hi⟩
    have left : (∑ u ∈ B.slots a b, f a u) = (B.slots a b).card * (-f b j) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun u hu =>
        eq_neg_of_add_eq_zero_left (h a u b j ((B.mem_slots _ _ _).mp hu) ((B.mem_slots _ _ _).mp hj))
    have right : (∑ v ∈ B.slots b a, f b v) = (B.slots b a).card * f b j := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hi' := (B.mem_slots _ _ _).mp hi
      exact add_left_cancel ((h a i b v hi' ((B.mem_slots _ _ _).mp hv)).trans
        (h a i b j hi' ((B.mem_slots _ _ _).mp hj)).symm)
    have he : B.w a * (B.slots a b).card = B.w b * (B.slots b a).card := B.balance a b
    rw [left, right, ← mul_assoc, he]
    ring
  · have hr : ¬ (B.slots b a).Nonempty := fun hb => hn (B.block_nonempty b a hb)
    simp [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.not_nonempty_iff_eq_empty.mp hr]

theorem total_antisymm (f : (a : T) → Fin (B.deg a) → ℝ)
    (h : ∀ a i b j, B.dst a i = b → B.dst b j = a → f a i + f b j = 0) :
    B.total f = 0 := by
  let G := fun a b => B.w a * ∑ i ∈ B.slots a b, f a i
  have ht : B.total f = ∑ a, ∑ b, G a b := by
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [G, slots]
    rw [← Finset.mul_sum, Finset.sum_fiberwise]
  have eq : B.total f = -(B.total f) := by
    rw [ht, ← Finset.sum_neg_distrib, Finset.sum_comm (f := G)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => B.balanced_block f h a b
  linarith

theorem average_pair (f g : (a : T) → Fin (B.deg a) → ℝ)
    (h : ∀ a i b j, B.dst a i = b → B.dst b j = a → f a i + f b j = g a i) :
    B.total f = B.total g / 2 := by
  have hz : B.total (fun a i => 2 * f a i - g a i) = 0 := by
    apply B.total_antisymm
    intro a i b j hij hji
    linarith [h a i b j hij hji, h b j a i hji hij]
  have hf : B.total (fun a i => 2 * f a i - g a i) = 2 * B.total f - B.total g := by
    unfold total
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  linarith

theorem total_nonneg {f : (a : T) → Fin (B.deg a) → ℝ} (hf : ∀ a i, 0 ≤ f a i) :
    0 ≤ B.total f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (B.positive a).le (Finset.sum_nonneg fun i _ => hf a i)

theorem total_zero_iff {f : (a : T) → Fin (B.deg a) → ℝ} (hf : ∀ a i, 0 ≤ f a i) :
    B.total f = 0 ↔ ∀ a i, f a i = 0 := by
  constructor
  · intro hz a i
    have hsum (b : T) := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hf b j)
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => mul_nonneg (B.positive b).le (hsum b))).mp hz a (Finset.mem_univ _)
    have hai := (mul_eq_zero.mp ha).resolve_left (B.positive a).ne'
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf a j)).mp hai i (Finset.mem_univ _)
  · intro he
    simp [total, he]

end Types
/-- Geometry is fixed while the laws and scores vary with the heat time. -/
structure StarSystem (B : Types T) where
  star : (a : T) → Star (B.deg a)
  swapK : ∀ a i b j, B.dst a i = b → B.dst b j = a →
    (star b).K j = swap * (star a).K i * swap
  reverse : ∀ a i b j, B.dst a i = b → B.dst b j = a → (star b).h j = (star a).k i

variable {B : Types T} {G : StarSystem B}

structure Snapshot (G : StarSystem B) where
  f : (a : T) → Scores (G.star a)
  swapLaw : ∀ a i b j, B.dst a i = b → B.dst b j = a →
    IdentDistrib (fun z => swap *ᵥ (f a).observed i z) ((f b).observed j) (f a).μ (f b).μ

namespace Snapshot
variable (F : Snapshot G)

/-- The first integrand in (5.2), averaged over the root type. -/
def fisher := ∑ a, B.w a * ((F.f a).starInfo - (∑ i, (F.f a).edgeInfo i) / 2)

/-- The second integrand, in the original star coordinates. -/
def defect := B.total fun a i => (F.f a).residual i

theorem edge_average :
    B.total (fun a => (F.f a).weighted) = B.total (fun a => (F.f a).edgeInfo) / 2 := by
  apply B.average_pair
  intro a i b j hij hji
  exact (F.f a).pair_info (F.f b) i j (G.swapK a i b j hij hji)
    (G.reverse a i b j hij hji) (F.swapLaw a i b j hij hji)

theorem fisher_eq_defect : F.fisher = F.defect := by
  have hd : F.defect = (∑ a, B.w a * (F.f a).starInfo) -
      B.total (fun a => (F.f a).weighted) := by
    unfold defect Types.total
    simp_rw [Scores.local_fisher, mul_sub, Finset.sum_sub_distrib]
  rw [hd, F.edge_average, fisher, Types.total, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem fisher_nonneg : 0 ≤ F.fisher := by
  rw [F.fisher_eq_defect]
  exact B.total_nonneg (fun a i => (F.f a).residual_nonneg i)

theorem fisher_zero_iff :
    F.fisher = 0 ↔ ∀ a i, (F.f a).projected i =ᵐ[(F.f a).μ] (F.f a).observed i := by
  rw [F.fisher_eq_defect, defect, B.total_zero_iff (fun a i => (F.f a).residual_nonneg i)]
  simp only [Scores.residual_zero_iff]

theorem fisher_zero_iff_everywhere (hs : ∀ a, Continuous (F.f a).score)
    (he : ∀ a i, Continuous ((F.f a).edge i)) (hm : ∀ a, (F.f a).μ.IsOpenPosMeasure) :
    F.fisher = 0 ↔ ∀ a i, (F.f a).projected i = (F.f a).observed i := by
  rw [F.fisher_eq_defect, defect, B.total_zero_iff (fun a i => (F.f a).residual_nonneg i)]
  exact forall_congr' fun a => forall_congr' fun i =>
    (F.f a).residual_zero_everywhere i (hs a) (he a i)

end Snapshot
end GaussianWave

end

noncomputable section
open MeasureTheory Filter Set Topology Matrix
open scoped BigOperators

/-!
# Heating and the common equality time

The analytic input is the regional integrated de Bruijn formula. We do
not assume monotonicity, the global Fisher comparison, or zero residuals.
Time integrals are Lebesgue integrals over (a,b], which equal integrals
over [a,b] for the functions here.
-/

namespace GaussianWave

def DeBruijn (H I : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → IntegrableOn I (Ioc a b) ∧
    2 * (H b - H a) = ∫ t in Ioc a b, I t

namespace DeBruijn

variable {H I R J : ℝ → ℝ}

theorem smul (h : DeBruijn H I) (c : ℝ) :
    DeBruijn (fun t => c * H t) (fun t => c * I t) := by
  intro a b ha hab
  obtain ⟨hi, he⟩ := h a b ha hab
  refine ⟨hi.integrable.const_mul _, ?_⟩
  rw [integral_const_mul, ← he]
  ring

theorem sub (h : DeBruijn H I) (g : DeBruijn R J) :
    DeBruijn (fun t => H t - R t) (fun t => I t - J t) := by
  intro a b ha hab
  obtain ⟨hi, he⟩ := h a b ha hab
  obtain ⟨hj, hd⟩ := g a b ha hab
  refine ⟨hi.integrable.sub hj, ?_⟩
  rw [integral_sub hi hj, ← he, ← hd]
  ring

theorem half (h : DeBruijn H I) : DeBruijn (fun t => H t / 2) (fun t => I t / 2) := by
  intro a b ha hab
  obtain ⟨hi, he⟩ := h a b ha hab
  refine ⟨hi.integrable.div_const 2, ?_⟩
  rw [integral_div, ← he]
  ring

theorem sum {ι : Type*} [Fintype ι] {f g : ι → ℝ → ℝ}
    (h : ∀ i, DeBruijn (f i) (g i)) :
    DeBruijn (fun t => ∑ i, f i t) (fun t => ∑ i, g i t) := by
  intro a b ha hab
  have hi := fun i (_ : i ∈ Finset.univ) => (h i a b ha hab).1.integrable
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  rw [integral_finset_sum _ hi, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => (h i a b ha hab).2)

theorem monotone (h : DeBruijn H I) (hn : ∀ t, 0 ≤ I t) :
    MonotoneOn H (Ioi 0) := by
  intro a ha b _ hab
  rcases hab.eq_or_lt with e | lt
  · exact le_of_eq (congrArg H e)
  have he := (h a b ha lt).2
  have hnn : 0 ≤ ∫ t in Ioc a b, I t := integral_nonneg hn
  linarith

theorem equality_ae (h : DeBruijn H I) (hn : ∀ t, 0 ≤ I t)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (heq : H a = H b) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), I t = 0 := by
  obtain ⟨hi, he⟩ := h a b ha hab
  have hz : (∫ t in Ioc a b, I t) = 0 := by rw [← he, heq, sub_self, mul_zero]
  exact (integral_eq_zero_iff_of_nonneg hn hi).mp hz

theorem common_time (h : DeBruijn H I) (hn : ∀ t, 0 ≤ I t)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (heq : H a = H b) :
    ∃ t ∈ Ioc a b, I t = 0 := by
  have ne : (volume.restrict (Ioc a b) : Measure ℝ) ≠ 0 := by
    intro hh
    have ht := congrArg (fun μ : Measure ℝ => μ Set.univ) hh
    simp [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at ht
    linarith
  haveI : NeBot (ae (volume.restrict (Ioc a b))) := ae_neBot.mpr ne
  exact ((ae_restrict_mem measurableSet_Ioc).and (h.equality_ae hn ha hab heq)).exists

end DeBruijn

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}

/-- The paper's root-averaged star minus half-edge functional. -/
def contrast (B : Types T) (s : T → ℝ) (e : (a : T) → Fin (B.deg a) → ℝ) :=
  ∑ a, B.w a * (s a - (∑ i, e a i) / 2)

/-- Scaling or subtracting a reference entropy per coordinate cancels. -/
theorem contrast_shift (s : T → ℝ) (e : (a : T) → Fin (B.deg a) → ℝ) (c : ℝ) :
    contrast B (fun a => s a - (B.deg a : ℝ) * c) (fun a i => e a i - 2 * c) =
      contrast B s e := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Regional entropies of the *unnormalized* heat in wave-standardized
coordinates. All conditions on actual heat only concern positive times. -/
structure Heat (G : StarSystem B) where
  atTime : ℝ → Snapshot G
  starH : T → ℝ → ℝ
  edgeH : (a : T) → Fin (B.deg a) → ℝ → ℝ
  star_db : ∀ a, DeBruijn (starH a) (fun t => ((atTime t).f a).starInfo)
  edge_db : ∀ a i, DeBruijn (edgeH a i) (fun t => ((atTime t).f a).edgeInfo i)

namespace Heat

variable (A : Heat G)

def gap (t : ℝ) := contrast B (fun a => A.starH a t) (fun a i => A.edgeH a i t)

theorem global_db : DeBruijn A.gap (fun t => (A.atTime t).fisher) :=
  DeBruijn.sum fun a =>
    ((A.star_db a).sub (DeBruijn.sum (A.edge_db a)).half).smul (B.w a)

/-- Integrated form of both equalities and the inequality in (5.2). -/
theorem heating {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 * (A.gap b - A.gap a) = (∫ t in Ioc a b, (A.atTime t).fisher) ∧
    (∫ t in Ioc a b, (A.atTime t).fisher) = (∫ t in Ioc a b, (A.atTime t).defect) ∧
    0 ≤ (∫ t in Ioc a b, (A.atTime t).defect) := by
  refine ⟨(A.global_db a b ha hab).2, ?_, ?_⟩
  · simp_rw [Snapshot.fisher_eq_defect]
  · exact integral_nonneg (fun t =>
      (A.atTime t).fisher_eq_defect ▸ (A.atTime t).fisher_nonneg)

theorem monotone : MonotoneOn A.gap (Ioi 0) :=
  A.global_db.monotone (fun t => (A.atTime t).fisher_nonneg)

theorem nonpos (hInf : Tendsto A.gap atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    A.gap t ≤ 0 := by
  apply ge_of_tendsto hInf
  filter_upwards [eventually_gt_atTop t] with b hb
  exact A.monotone ht (ht.trans hb) hb.le

theorem upper_bound {D : ℝ} (hInf : Tendsto A.gap atTop (𝓝 0))
    (h₀ : Tendsto A.gap (𝓝[>] 0) (𝓝 D)) : D ≤ 0 := by
  apply le_of_tendsto h₀
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact A.nonpos hInf ht

theorem saturated (hInf : Tendsto A.gap atTop (𝓝 0))
    (h₀ : Tendsto A.gap (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : 0 < t) : A.gap t = 0 := by
  refine le_antisymm (A.nonpos hInf ht) (le_of_tendsto h₀ ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds ht)]
    with a ha hat
  exact A.monotone ha ht (le_of_lt hat)

/-- One time for all root types and all edges, with no separate choice
of times for the individual score identities. -/
theorem common_scores (heq : A.gap 1 = A.gap 2) :
    ∃ t ∈ Ioc (1 : ℝ) 2, ∀ a i, ((A.atTime t).f a).projected i
      =ᵐ[((A.atTime t).f a).μ] ((A.atTime t).f a).observed i := by
  obtain ⟨t, ht, h⟩ := A.global_db.common_time (fun t => (A.atTime t).fisher_nonneg)
    (by norm_num) (by norm_num) heq
  exact ⟨t, ht, (A.atTime t).fisher_zero_iff.mp h⟩

end Heat
end GaussianWave

end

noncomputable section
open MeasureTheory Set Filter Topology Matrix

/-!
# Plane factorizations at a common time (Lemma 5.4)

Use the one-dimensional mean value theorem along *all* lines in a plane.
Positivity of a density with respect to Lebesgue measure supplies full
support, so that continuous scores which agree a.e. agree everywhere.
-/

namespace GaussianWave

variable {d : ℕ}

/-- The score is specified by its derivative along every affine line.
This avoids imposing any choice of norm on the Pi type in the statement. -/
structure PositiveDensity (μ : Measure (Vec d)) (f : Vec d → ℝ)
    (s : Vec d → Vec d) : Prop where
  law : μ = volume.withDensity (fun z => ENNReal.ofReal (f z))
  positive : ∀ z, 0 < f z
  continuous : Continuous f
  continuous_score : Continuous s
  line : ∀ x v : Vec d, ∀ t : ℝ, HasDerivAt
    (fun r : ℝ => Real.log (f (x + r • v))) (s (x + t • v) ⬝ᵥ v) t

theorem PositiveDensity.full_support {μ : Measure (Vec d)} {f : Vec d → ℝ}
    {s : Vec d → Vec d} (H : PositiveDensity μ f s) : μ.IsOpenPosMeasure := by
  rw [H.law]
  have hm : Measurable (fun z => ENNReal.ofReal (f z)) := H.continuous.measurable.ennreal_ofReal
  exact (withDensity_absolutelyContinuous' (μ := volume) hm.aemeasurable
    (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (H.positive z)).ne')).isOpenPosMeasure

/-- The complement coordinate is w in ker J; the plane coordinate is y. -/
def Factors (J : Matrix (Fin 2) (Fin d) ℝ) (f : Vec d → ℝ) (g : EdgeVec → ℝ) :=
  ∃ p : Vec d → ℝ, ∀ w, J *ᵥ w = 0 → ∀ y, f (w + Jᵀ *ᵥ y) = g y * p w

theorem factor_of_scores {J : Matrix (Fin 2) (Fin d) ℝ} (hJ : J * Jᵀ = 1)
    {μ : Measure (Vec d)} {ν : Measure EdgeVec}
    {f : Vec d → ℝ} {g : EdgeVec → ℝ} {s : Vec d → Vec d} {r : EdgeVec → EdgeVec}
    (A : PositiveDensity μ f s) (B : PositiveDensity ν g r)
    (he : ∀ z, J *ᵥ s z = r (J *ᵥ z)) : Factors J f g := by
  refine ⟨fun w => f w / g 0, ?_⟩
  intro w hw y
  let L := fun t : ℝ =>
    Real.log (f (w + t • (Jᵀ *ᵥ y))) - Real.log (g (0 + t • y))
  have hd (t : ℝ) : HasDerivAt L 0 t := by
    have h := (A.line w (Jᵀ *ᵥ y) t).sub (B.line 0 y t)
    rw [dotProduct_mulVec, vecMul_transpose, he, mulVec_add, hw, mulVec_smul,
      mulVec_mulVec, hJ, one_mulVec, sub_self] at h
    exact h
  have hlog := is_const_of_deriv_eq_zero (f := L) (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simp only [L, one_smul, zero_smul, zero_add, add_zero] at hlog
  have hr : f (w + Jᵀ *ᵥ y) / g y = f w / g 0 := by
    apply Real.log_injOn_pos (div_pos (A.positive _) (B.positive _))
      (div_pos (A.positive _) (B.positive _))
    rwa [Real.log_div (A.positive _).ne' (B.positive _).ne',
      Real.log_div (A.positive _).ne' (B.positive _).ne']
  rw [mul_comm]
  exact (div_eq_iff (B.positive y).ne').mp hr

/-- Density rescaling for X/c in dimension d, c positive. -/
def rescale (c : ℝ) (f : Vec d → ℝ) (z : Vec d) := c ^ d * f (c • z)

theorem Factors.rescale_by {J : Matrix (Fin 2) (Fin d) ℝ} {f : Vec d → ℝ}
    {g : EdgeVec → ℝ} (h : Factors J f g) {c : ℝ} (hc : 0 < c) :
    Factors J (rescale c f) (rescale c g) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨fun w => c ^ d / c ^ 2 * p (c • w), ?_⟩
  intro w hw y
  have hcw : J *ᵥ (c • w) = 0 := by rw [mulVec_smul, hw, smul_zero]
  rw [rescale, rescale, smul_add, ← mulVec_smul, hp _ hcw]
  field_simp

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}

/-- Density data link the score functions of a snapshot to the laws of
the star and its actual projected edges. -/
structure Densities (F : Snapshot G) where
  star : (a : T) → Vec (B.deg a) → ℝ
  edge : (a : T) → Fin (B.deg a) → EdgeVec → ℝ
  star_spec : ∀ a, PositiveDensity (F.f a).μ (star a) (F.f a).score
  edge_spec : ∀ a i, PositiveDensity ((F.f a).μ.map ((G.star a).J i).mulVec)
    (edge a i) ((F.f a).edge i)

namespace Densities

variable {F : Snapshot G} (D : Densities F)

include D in
theorem scores_of_zero (hz : F.fisher = 0) :
    ∀ a i z, (G.star a).J i *ᵥ (F.f a).score z =
      (F.f a).edge i ((G.star a).J i *ᵥ z) := by
  have h := (F.fisher_zero_iff_everywhere (fun a => (D.star_spec a).continuous_score)
    (fun a i => (D.edge_spec a i).continuous_score)
    (fun a => (D.star_spec a).full_support)).mp hz
  exact fun a i => congrFun (h a i)

theorem planes_of_zero (hz : F.fisher = 0) :
    ∀ a i, Factors ((G.star a).J i) (D.star a) (D.edge a i) :=
  fun a i => factor_of_scores ((G.star a).coisometry i) (D.star_spec a)
    (D.edge_spec a i) (D.scores_of_zero hz a i)

end Densities

namespace Heat

variable (A : Heat G)

theorem common_planes (dens : ∀ t, 0 < t → Densities (A.atTime t))
    (heq : A.gap 1 = A.gap 2) :
    ∃ t ∈ Ioc (1 : ℝ) 2, ∃ h : 0 < t, ∀ a i,
      Factors ((G.star a).J i) (rescale (Real.sqrt (1+t)) ((dens t h).star a))
        (rescale (Real.sqrt (1+t)) ((dens t h).edge a i)) := by
  obtain ⟨t, ht, hz⟩ := A.global_db.common_time (fun t => (A.atTime t).fisher_nonneg)
    (by norm_num) (by norm_num) heq
  have hp : 0 < t := lt_trans zero_lt_one ht.1
  exact ⟨t, ht, hp, fun a i =>
    ((dens t hp).planes_of_zero hz a i).rescale_by (Real.sqrt_pos.mpr (by linarith))⟩

theorem equality_planes (dens : ∀ t, 0 < t → Densities (A.atTime t))
    (hInf : Tendsto A.gap atTop (𝓝 0)) (h₀ : Tendsto A.gap (𝓝[>] 0) (𝓝 0)) :
    ∃ t ∈ Ioc (1 : ℝ) 2, ∃ h : 0 < t, ∀ a i,
      Factors ((G.star a).J i) (rescale (Real.sqrt (1+t)) ((dens t h).star a))
        (rescale (Real.sqrt (1+t)) ((dens t h).edge a i)) := by
  apply A.common_planes dens
  rw [A.saturated hInf h₀ (show (0:ℝ) < 1 by norm_num),
    A.saturated hInf h₀ (show (0:ℝ) < 2 by norm_num)]

end Heat
end GaussianWave

end

noncomputable section
open MeasureTheory Filter Set Topology Matrix

/-!
# Two endpoint passages from regional analytic inequalities

At high noise we prove the determinant limit and squeeze. At low noise
we isolate the precise two scalar inequalities supplied by data processing
and lower semicontinuity, without postulating convergence of the contrast.
-/

namespace GaussianWave

abbrev Cov (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ}

def hotCov (C : Cov d) (t : ℝ) : Cov d :=
  (1+t)⁻¹ • C + (t / (1+t)) • (1 : Cov d)

theorem hotCov_formula (C : Cov d) (t : ℝ) :
    hotCov C t = (1+t)⁻¹ • (C + t • (1 : Cov d)) := by
  rw [hotCov, smul_add, smul_smul, div_eq_mul_inv, mul_comm t]

theorem noise_fraction :
    Tendsto (fun t : ℝ => t / (1+t)) atTop (𝓝 1) := by
  have h := (tendsto_atTop_add_const_left atTop 1
    (tendsto_id (α := ℝ))).const_div_atTop 1
  have g := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [id]
  field_simp
  ring

theorem hotCov_tendsto (C : Cov d) : Tendsto (hotCov C) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => (1+t)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left atTop 1 tendsto_id).inv_tendsto_atTop
  have h' := (h.smul (tendsto_const_nhds (x := C))).add
    (noise_fraction.smul (tendsto_const_nhds (x := (1 : Cov d))))
  simpa only [zero_smul, one_smul, zero_add] using h'

theorem hot_logdet (C : Cov d) :
    Tendsto (fun t => Real.log (hotCov C t).det / 2) atTop (𝓝 0) := by
  have hd : Continuous (fun M : Cov d => M.det) := continuous_id.matrix_det
  have hh := hd.continuousAt.tendsto.comp (hotCov_tendsto C)
  have hh' : Tendsto (fun t => (hotCov C t).det) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Matrix.det_one] using hh
  simpa using (hh'.log one_ne_zero).div_const 2

/-- The per-coordinate value subtracted in the manuscript. -/
def reference (t : ℝ) : ℝ := Real.log (2 * Real.pi * Real.exp 1 * (1+t)) / 2

def relativeH (d : ℕ) (H : ℝ → ℝ) (t : ℝ) := H t - d * reference t

/-- Bounds from conditioning on the input and Gaussian maximality, respectively. -/
structure HotBounds (d : ℕ) (H : ℝ → ℝ) (C : Cov d) : Prop where
  lower : ∀ t, 0 < t → (d : ℝ)/2 * Real.log (t / (1+t)) ≤ relativeH d H t
  upper : ∀ t, 0 < t → relativeH d H t ≤ Real.log (hotCov C t).det / 2

theorem HotBounds.limit {H : ℝ → ℝ} {C : Cov d} (h : HotBounds d H C) :
    Tendsto (relativeH d H) atTop (𝓝 0) := by
  have low : Tendsto (fun t : ℝ => (d : ℝ)/2 * Real.log (t / (1+t))) atTop (𝓝 0) := by
    simpa using (noise_fraction.log one_ne_zero).const_mul ((d : ℝ)/2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low (hot_logdet C)
    ((eventually_gt_atTop (0:ℝ)).mono h.lower)
    ((eventually_gt_atTop (0:ℝ)).mono h.upper)

/-- K is the finite initial relative entropy. Under covariance matching the
heated relative entropy is minus relativeH. These are precisely the upper
bound from the channel and the strict-sublevel formulation of lower
semicontinuity along the positive-time approach to zero. -/
structure ColdBounds (d : ℕ) (H : ℝ → ℝ) (K : ℝ) : Prop where
  channel : ∀ t, 0 < t → -relativeH d H t ≤ K
  lsc : ∀ r < K, ∀ᶠ t in 𝓝[>] (0:ℝ), r < -relativeH d H t

theorem ColdBounds.limit {H : ℝ → ℝ} {K : ℝ} (h : ColdBounds d H K) :
    Tendsto (relativeH d H) (𝓝[>] 0) (𝓝 (-K)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    linarith [h.channel t ht]
  · intro b hb
    filter_upwards [h.lsc (-b) (by linarith)] with t ht
    linarith

variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T} {G : StarSystem B}

namespace Heat
variable (A : Heat G)

theorem limit_contrast {l : Filter ℝ} {s : T → ℝ} {e : (a : T) → Fin (B.deg a) → ℝ}
    (hs : ∀ a, Tendsto (relativeH (B.deg a) (A.starH a)) l (𝓝 (s a)))
    (he : ∀ a i, Tendsto (relativeH 2 (A.edgeH a i)) l (𝓝 (e a i))) :
    Tendsto A.gap l (𝓝 (contrast B s e)) := by
  have h := tendsto_finset_sum Finset.univ (fun a _ =>
    ((hs a).sub ((tendsto_finset_sum Finset.univ (fun i _ => he a i)).div_const 2)).const_mul
      (B.w a))
  apply h.congr
  intro t
  simpa only [relativeH, Nat.cast_ofNat, contrast, gap] using
    contrast_shift (B := B) (fun a => A.starH a t) (fun a i => A.edgeH a i t) (reference t)

theorem at_infinity
    (hs : ∀ a, ∃ C, HotBounds (B.deg a) (A.starH a) C)
    (he : ∀ a i, ∃ C, HotBounds 2 (A.edgeH a i) C) :
    Tendsto A.gap atTop (𝓝 0) := by
  have h := A.limit_contrast (l := atTop) (s := fun _ => 0) (e := fun _ _ => 0)
    (fun a => (hs a).choose_spec.limit) (fun a i => (he a i).choose_spec.limit)
  simpa [contrast] using h

theorem at_zero {s : T → ℝ} {e : (a : T) → Fin (B.deg a) → ℝ}
    (hs : ∀ a, ColdBounds (B.deg a) (A.starH a) (s a))
    (he : ∀ a i, ColdBounds 2 (A.edgeH a i) (e a i)) :
    Tendsto A.gap (𝓝[>] 0) (𝓝 (contrast B (fun a => -s a) (fun a i => -e a i))) :=
  A.limit_contrast (fun a => (hs a).limit) (fun a i => (he a i).limit)

end Heat
end GaussianWave

end
