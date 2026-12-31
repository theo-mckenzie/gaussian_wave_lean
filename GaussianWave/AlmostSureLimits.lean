import GaussianWave.BallLaws
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Pairings with a common adjacency matrix differ only by local orders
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

theorem perm_of_counts {A J : Type} [Fintype A] (f g : A → J)
    (h : ∀ j, Counting.count f j = Counting.count g j) :
    ∃ p : Equiv.Perm A, ∀ i, g (p i) = f i := by
  let u (j : J) : {i // f i = j} ≃ {i // g i = j} := Fintype.equivOfCardEq (h j)
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight u).trans (Equiv.sigmaFiberEquiv g)),fun i => (u _ ⟨i,rfl⟩).property⟩

variable (P : B.Parts)

def endpoints (Q : Pairing P.Port) (i : P.Port) := (i.1,(Q.mate i).1)

theorem endpoint_count (Q : Pairing P.Port) (i j : P.Site) :
    (Counting.count (P.endpoints Q) (i,j) : ℝ) = P.matrix Q i j := by
  rw [matrix_entry,Finset.sum_boole]
  rw [show Counting.count (P.endpoints Q) (i,j) =
      card {l // P.endpoints Q l = (i,j)} from same_card]
  simp only [endpoints,Prod.mk.injEq,Fintype.card_subtype]

theorem endpoint_typed (Q : Pairing P.Port) :
    Q.Respects (P.endpoints Q) (Equiv.prodComm _ _) := by
  intro i
  simp [endpoints,Q.back i]

theorem move_ports (Q R : Pairing P.Port) (h : P.matrix Q = P.matrix R) :
    ∃ p : Equiv.Perm P.Port, Q.shifted p = R ∧ ∀ i, P.endpoints R (p i) = P.endpoints Q i := by
  have t : ∀ j, Counting.count (P.endpoints Q) j = Counting.count (P.endpoints R) j := by
    rintro ⟨i,j⟩
    apply Nat.cast_injective (R := ℝ)
    rw [P.endpoint_count,P.endpoint_count,h]
  obtain ⟨p,w⟩ := perm_of_counts _ _ t
  have e : (Q.shifted p).Respects (P.endpoints R) (Equiv.prodComm _ _) := by
    intro i
    obtain ⟨i,rfl⟩ := p.surjective i
    rw [Q.shifted_apply,w,w,P.endpoint_typed Q i]
  obtain ⟨z,u⟩ := (Q.shifted p).transitive R e (P.endpoint_typed R)
  exact ⟨p.trans z.val,u,fun i => (z.property _).trans (w i)⟩

theorem rotation_of_perm (p : Equiv.Perm P.Port)
    (h : ∀ i, (p i).1 = i.1) (w : ∀ i, (p i).2.1 = i.2.1) :
    ∃ s : P.Orders, P.rotate s = p := by
  have r (v : P.Site) (b : I) (k : Fin (B.degTo v.1 b)) :
      ∃ l, p ⟨v,b,k⟩ = ⟨v,b,l⟩ := by
    generalize u : p ⟨v,b,k⟩ = j
    have a := h ⟨v,b,k⟩
    have d := w ⟨v,b,k⟩
    rw [u] at a d
    obtain ⟨⟨i,n⟩,b',m⟩ := j
    change (⟨i,n⟩ : P.Site) = v at a
    change b' = b at d
    subst v b'
    exact ⟨_,rfl⟩
  choose f q using r
  have u (v b) : Function.Injective (f v b) := by
    intro j k t
    have m := q v b j
    rw [t,← q] at m
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (p.injective m)).2)).2
  refine ⟨fun v b => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (u v b)),?_⟩
  apply Equiv.ext
  rintro ⟨v,b,k⟩
  exact (q v b k).symm

theorem transitive_orders (g h : Shuffle P.color) (u : P.matrix (P.draw g) = P.matrix (P.draw h)) :
    ∃ s : P.Orders, P.draw (P.shuffleBy s g) = P.draw h := by
  obtain ⟨p,t,w⟩ := P.move_ports _ _ u
  have m (i : P.Port) : (p i).2.1 = i.2.1 := by
    have a : ((P.draw h).mate (p i)).1 = ((P.draw g).mate i).1 := congrArg Prod.snd (w i)
    exact (congrArg Prod.fst (P.typed h (p i))).symm.trans
      ((congrArg Sigma.fst a).trans (congrArg Prod.fst (P.typed g i)))
  obtain ⟨s,rfl⟩ := P.rotation_of_perm p (fun i => congrArg Prod.fst (w i)) m
  exact ⟨s,t⟩

end Types.Parts
end GaussianWave

end

/-!
# Empirical measures and weak neighborhood tests
-/

noncomputable section
namespace GaussianWave
open Filter Topology Counting Quant
open scoped Classical
open MeasureTheory Fintype
namespace Sampling
variable {A Z : Type} [Fintype A] [MeasurableSpace Z] [MeasurableSingletonClass Z]

def uniformImage (h : 0 < card A) (f : A → Z) : ProbabilityMeasure Z :=
  ⟨(card A : ENNReal)⁻¹ • ∑ i, Measure.dirac (f i), by
    constructor
    rw [Measure.smul_apply,Measure.finset_sum_apply]
    simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr h.ne') (ENNReal.natCast_ne_top _)]⟩

theorem uniform_integral (h : 0 < card A) (f : A → Z) (g : Z → ℝ) :
    (∫ y, g y ∂(uniformImage h f : Measure Z)) =
      (Law.uniform h).mean (fun i => g (f i)) := by
  change (∫ y, g y ∂((card A : ENNReal)⁻¹ • ∑ i, Measure.dirac (f i))) = _
  rw [integral_smul_measure,integral_finset_sum_measure (μ := fun i => Measure.dirac (f i)) (f := g)
    (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
    Law.mean_uniform,div_eq_inv_mul]

omit [MeasurableSingletonClass Z] in
theorem image_perm (h : 0 < card A) (f g : A → Z) (e : Equiv.Perm A)
    (t : ∀ i, f (e i) = g i) : uniformImage h f = uniformImage h g := by
  have s := Equiv.sum_comp e (fun j => Measure.dirac (f j))
  simp_rw [t] at s
  exact Subtype.ext (congrArg ((card A : ENNReal)⁻¹ • ·) s.symm)

variable [TopologicalSpace Z] [OpensMeasurableSpace Z]

omit [MeasurableSingletonClass Z] in
theorem integral_test (u : Z → ℝ) (c : Continuous u) (h : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) :
    Continuous (fun μ : ProbabilityMeasure Z => ∫ x, u x ∂(μ : Measure Z)) := by
  let g : BoundedContinuousFunction Z ℝ := BoundedContinuousFunction.mkOfBound ⟨u,c⟩ 1 (by
    intro x y
    change dist (u x) (u y) ≤ 1
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(h x).1,(h x).2,(h y).1,(h y).2])
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_id (x := 𝓝 μ)) g

end Sampling
end GaussianWave

end

/-!
# The type-indexed empirical ball law and its presentation independence
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory Region
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}

variable (D : TypedTree B V) (E : Expanding B) (k : ℕ) (i : I)

def region := D.ball (D.root E i) k
instance regionFinite : Fintype (region D E k i) := (D.ball_finite (D.root E i) k).fintype

abbrev Obs := ∀ i, ProbabilityMeasure (Vec (card (region D E k i)))

def target (X : Process D) : Obs D E k :=
  fun i => ⟨regionLaw X (region D E k i),inferInstance⟩

variable (P : B.Parts)

theorem samples_pos : 0 < card (Fin (P.n i) × P.Orders) := by
  rw [card_prod]
  exact Nat.mul_pos (P.root_pos i) P.orders_pos

def sampleBall (g : Shuffle P.color) (f : P.Site → ℝ) (z : Fin (P.n i) × P.Orders) :=
  f ∘ (P.starRows D E i).site (P.shuffleBy z.2 g) z.1 ∘ orderOfSet (region D E k i)

def observed (g : Shuffle P.color) (f : P.Site → ℝ) : Obs D E k :=
  fun i => uniformImage (P.samples_pos i) (P.sampleBall D E k i g f)

theorem observed_test (g : Shuffle P.color) (f : P.GraphSignal)
    (w : Vec (card (region D E k i)) → ℝ) :
    (∫ x, w x ∂(P.observed D E k g (P.signal f g) i : Measure _)) =
      (P.starRows D E i).averaged f (fun y => w (y ∘ orderOfSet (region D E k i))) g := by
  rw [observed,uniform_integral,LawUniform_prod (P.root_pos i) P.orders_pos]
  unfold Rows.averaged Rows.value Rows.test signal
  simp only [matrix_rotation]
  rfl

def followOrders (u : P.Orders) : Equiv.Perm P.Orders where
  toFun t v i := (u v i).trans (t v i)
  invFun t v i := (u v i).symm.trans (t v i)
  left_inv := by intro t; funext v i; apply Equiv.ext; intro j; simp
  right_inv := by intro t; funext v i; apply Equiv.ext; intro j; simp

theorem after_order {g h : Shuffle P.color} {u : P.Orders}
    (e : P.draw (P.shuffleBy u g) = P.draw h) (z : P.Orders) :
    P.draw (P.shuffleBy (P.followOrders u z) g) = P.draw (P.shuffleBy z h) := by
  change (P.draw (P.shuffleBy u g)).shifted (P.rotate z) = (P.draw h).shifted (P.rotate z)
  rw [e]

theorem observed_eq {g h : Shuffle P.color} (u : P.matrix (P.draw g) = P.matrix (P.draw h))
    (f : P.Site → ℝ) : P.observed D E k g f = P.observed D E k h f := by
  obtain ⟨s,t⟩ := P.transitive_orders g h u
  funext i
  apply image_perm _ _ _ (Equiv.prodCongr (Equiv.refl _) (P.followOrders s))
  rintro ⟨a,z⟩
  have p := P.after_order t z
  have w := congrArg (fun Q => P.numbering.walk Q f k (P.sitesOf i a).val) p
  dsimp only at w
  rw [P.star_read D E i,P.star_read D E i,rooted_iff] at w
  funext j
  exact w (orderOfSet (region D E k i) j)
    ⟨((equivFin (region D E k i)).symm j).property,by simp⟩

end Types.Parts
end GaussianWave

end

/-!
# Choosing one labeling for each graph from almost-sure approximation

No measurability or consistency across outcomes is imposed on the
witness labelings. Only the random graphs must be measurable.
-/

noncomputable section
namespace GaussianWave
open Filter Topology Counting Quant
open scoped Classical
open MeasureTheory
namespace Sampling
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ → Type} [∀ n, Fintype (J n)]
    {U : ∀ n, Law (J n)} {G : ∀ n, Ω → J n}

def DrawsAs (μ : Measure Ω) (G : ∀ n, Ω → J n) (U : ∀ n, Law (J n)) :=
  ∀ n (A : J n → Prop), MeasurableSet {ω | A (G n ω)} ∧
    μ.real {ω | A (G n ω)} = (U n).prob A

theorem inProb_of_ae {Z : Type} [TopologicalSpace Z] (a : DrawsAs μ G U)
    {f : ∀ n, J n → Z} {z : Z}
    (t : ∀ᵐ ω ∂μ, Tendsto (fun n => f n (G n ω)) atTop (𝓝 z)) : InProb U f z := by
  intro W h
  let S (n) := {ω | f n (G n ω) ∉ W}
  have m (n) : MeasurableSet (S n) := (a n (fun j => f n j ∉ W)).1
  have p : ∀ᵐ ω ∂μ, Tendsto (fun n => (S n).indicator (1 : Ω → ℝ) ω) atTop (𝓝 0) := by
    filter_upwards [t] with ω u
    apply tendsto_const_nhds.congr'
    filter_upwards [u.eventually h] with n y
    exact (Set.indicator_of_notMem (show ω ∉ S n from not_not.mpr y) _).symm
  have d := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n => (S n).indicator (1 : Ω → ℝ)) (f := fun _ => 0) (fun _ => 1)
    (fun n => (stronglyMeasurable_const.indicator (m n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (fun ω => by
      by_cases q : ω ∈ S n <;> simp [q])) p
  simp only [fun n => integral_indicator_one (μ := μ) (m n),integral_zero] at d
  exact d.congr' (Eventually.of_forall fun n => (a n (fun j => f n j ∉ W)).2)

theorem near_min {A : Type} [Nonempty A] (f : A → ℝ) (p : ∀ v, 0 ≤ f v)
    {ε : ℝ} (a : 0 < ε) : ∃ v, ∀ w, f v ≤ f w + ε := by
  obtain ⟨_,⟨v,rfl⟩,t⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f)
    (lt_add_of_pos_right _ a)
  exact ⟨v,fun w => t.le.trans (add_le_add
    (csInf_le (s := Set.range f) ⟨(0:ℝ),by rintro _ ⟨y,rfl⟩; exact p y⟩ (Set.mem_range_self w)) le_rfl)⟩

variable {M A : ℕ → Type} [∀ n, Nonempty (A n)]
    {Z : Type} [PseudoMetricSpace Z] {z : Z}

theorem choose_labels (a : DrawsAs μ G U) (π : ∀ n, J n → M n)
    (f : ∀ n, J n → A n → Z)
    (invar : ∀ n i j, π n i = π n j → ∀ v, f n i v = f n j v)
    (h : ∀ᵐ ω ∂μ, ∃ v : ∀ n, A n, Tendsto (fun n => f n (G n ω) (v n)) atTop (𝓝 z)) :
    ∃ F : ∀ n, M n → A n, InProb U (fun n j => f n j (F n (π n j))) z := by
  have e (n) (m : M n) : ∃ u : A n, ∀ j, π n j = m → ∀ v,
      dist (f n j u) z ≤ dist (f n j v) z + (step n)⁻¹ := by
    by_cases p : ∃ i, π n i = m
    · obtain ⟨i,rfl⟩ := p
      obtain ⟨w,t⟩ := near_min (fun v => dist (f n i v) z) (fun _ => dist_nonneg)
        (inv_pos.mpr (step_pos n))
      exact ⟨w,fun j r v => by rw [invar n j i r,invar n j i r]; exact t v⟩
    exact ⟨Classical.arbitrary _,fun j r => (p ⟨j,r⟩).elim⟩
  choose F q using e
  refine ⟨F,inProb_of_ae a ?_⟩
  filter_upwards [h] with ω u
  obtain ⟨v,w⟩ := u
  apply tendsto_iff_dist_tendsto_zero.mpr
  have r := (tendsto_iff_dist_tendsto_zero.mp w).add fine
  rw [add_zero] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
    (fun _ => dist_nonneg) (fun n => q n _ (G n ω) rfl (v n))

end Sampling
end GaussianWave

end

/-!
# Almost-sure weak approximation by empirical balls

The law here averages random port orderings at each graph vertex.
The probability space can carry arbitrary couplings of the given
uniform shuffle marginals. One sequence of labelings per outcome
must work at all radii.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory Region

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {l : ℝ}

namespace Process
variable (X Y : Process D) (E : Expanding B) (h : D.IsRegular l)

open Types.Parts

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ℕ → B.Parts) (G : ∀ n, Ω → Shuffle (P n).color)

def AlongOrders (μ : Measure Ω) :=
  ∀ᵐ ω ∂μ, ∃ f : ∀ n, (P n).Site → ℝ, ∀ k,
    Tendsto (fun n => (P n).observed D E k (G n ω) (f n)) atTop (𝓝 (target D E k X))

def OrderApproximation :=
  ∃ (P : ℕ → B.Parts) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (G : ∀ n, Ω → Shuffle (P n).color),
    Tendsto (fun n => ((P n).N : ℝ)) atTop atTop ∧
    DrawsAs μ G (fun n => draws (P n).color) ∧ X.AlongOrders E P G μ

theorem from_ball_measures (k : ℕ) (f : ∀ n, (P n).GraphSignal)
    (v : InProb (fun n => draws (P n).color)
      (fun n g => (P n).observed D E k g ((P n).signal (f n) g)) (target D E k X)) (i : I) :
    Marked P f (fun n => (P n).starRows D E i) X.μ
      ⟨_,D.ball_finite (D.root E i) k⟩ := by
  intro F c p
  change Vec (card (region D E k i)) → ℝ at F
  have u := (integral_test F c p).comp (show Continuous (fun w : Obs D E k => w i)
    from continuous_apply i)
  have w := v.comp u.continuousAt
  simp only [Function.comp_apply,observed_test] at w
  exact w

theorem orders_balls (v : X.OrderApproximation E) : X.BallLimit E := by
  obtain ⟨P,Ω,m,μ,a,G,grow,t,b⟩ := v
  intro k
  letI := TopologicalSpace.metrizableSpaceMetric (Obs D E (k+1))
  have w : ∀ᵐ ω ∂μ, ∃ f : ∀ n, (P n).Site → ℝ,
      Tendsto (fun n => (P n).observed D E (k+1) (G n ω) (f n)) atTop
        (𝓝 (target D E (k+1) X)) := by
    filter_upwards [b] with ω h
    obtain ⟨f,hf⟩ := h
    exact ⟨f,hf (k+1)⟩
  obtain ⟨f,u⟩ := choose_labels t (fun n g => (P n).matrix ((P n).draw g))
    (fun n => (P n).observed D E (k+1))
    (fun n _ _ h => (P n).observed_eq D E (k+1) h) w
  exact ⟨P,f,grow,X.from_ball_measures E P (k+1) f u⟩

end Process

theorem identification_of_order_approximation (D : TypedTree B V) (E : Expanding B) (h : D.IsRegular l) :
    ∃ Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧ (Y.unitWave E).rootSecond E = 1 ∧
      ∀ X : Process D, X.OrderApproximation E →
        (X.Eigen (D.covariance l) → X.μ = Y.μ) ∧
        (l ∉ E.excluded → X.CenteredSolution l →
          X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ) := by
  obtain ⟨Y,G,N,u,q⟩ := identification_of_balls D E h
  exact ⟨Y,G,N,u,fun X p => q X (X.orders_balls E p)⟩

end GaussianWave

end
