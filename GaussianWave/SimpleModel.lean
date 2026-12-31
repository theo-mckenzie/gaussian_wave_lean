import GaussianWave.Invariance
import GaussianWave.PairingConcentration
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.Independence.InfinitePi

/-! The simple sample space consists of all symmetric irreflexive relations
with the specified number of neighbors in every class. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

variable {P} (g : Shuffle P.color)

abbrev Relations (P : B.Parts) := Set (P.Site × P.Site)
abbrev Neigh (R : P.Relations) (v : P.Site) (j : I) := {w : P.Site // (v,w) ∈ R ∧ w.1 = j}

structure Prescribed (R : P.Relations) : Prop where
  sym : ∀ v w, (v,w) ∈ R → (w,v) ∈ R
  irref : ∀ v, (v,v) ∉ R
  counts : ∀ v j, card (Neigh R v j) = B.degTo v.1 j

abbrev SimpleGraphs (P : B.Parts) := {R : P.Relations // Prescribed R}

def relation (P : B.Parts) (g : Shuffle P.color) : P.Relations :=
  Set.range (P.endpoints (P.draw g))

theorem incident {v w : P.Site} : (v,w) ∈ P.relation g ↔
    ∃ a : P.Port, a.1 = v ∧ (P.partner g a).1 = w := by
  simp [relation,Set.mem_range,endpoints,partner]

def point (v : P.Site) (j : I) (i : Fin (B.degTo v.1 j)) : Neigh (P.relation g) v j :=
  ⟨(P.partner g ⟨v,j,i⟩).1,(incident g).mpr ⟨⟨v,j,i⟩,rfl,rfl⟩,
    congrArg Prod.fst (P.typed g ⟨v,j,i⟩)⟩

theorem point_onto (v : P.Site) (j : I) : Function.Surjective (point g v j) := by
  rintro ⟨w,s,h⟩
  obtain ⟨⟨u,b,i⟩,rfl,rfl⟩ := (incident g).mp s
  have q : (P.partner g ⟨u,b,i⟩).1.1 = b := congrArg Prod.fst (P.typed g ⟨u,b,i⟩)
  have e : j = b := h.symm.trans q
  subst e
  exact ⟨i,rfl⟩

theorem point_one (t : SimpleDraw g) (v : P.Site) (j : I) :
    Function.Injective (point g v j) := by
  intro i l e
  have w := t.2 ⟨v,j,l⟩ ⟨v,j,i⟩ rfl (congrArg Subtype.val e)
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj w).2)).2

theorem prescribed_draw (t : SimpleDraw g) : Prescribed (P.relation g) := by
  constructor
  · intro v w s
    obtain ⟨x,rfl,rfl⟩ := (incident g).mp s
    exact (incident g).mpr ⟨P.partner g x,rfl,by rw [twice]⟩
  · intro v s
    obtain ⟨x,rfl,r⟩ := (incident g).mp s
    exact t.1 x r
  · intro v j
    exact (card_congr (Equiv.ofBijective _ ⟨point_one g t v j,point_onto g v j⟩)).symm.trans
      (card_fin _)

def adjacency (R : P.Relations) : Matrix P.Site P.Site ℝ :=
  Matrix.of (fun v w => if (v,w) ∈ R then 1 else 0)

theorem matrix_simple (t : SimpleDraw g) : P.matrix (P.draw g) = adjacency (P.relation g) := by
  ext v w
  rw [matrix_entry,adjacency,Matrix.of_apply]
  split
  · next u =>
    obtain ⟨a,rfl,rfl⟩ := (incident g).mp u
    rw [Finset.sum_eq_single a]
    · exact if_pos ⟨rfl,rfl⟩
    · intro b _ h
      exact if_neg fun e => h (t.2 a b e.1 e.2)
    · simp
  · next u =>
    exact Finset.sum_eq_zero fun a _ => if_neg fun e => u ((incident g).mpr ⟨a,e⟩)

end Types.Parts
end GaussianWave
end

/-! Any prescribed relation is realized. No existence hypothesis on its
configuration or on a simple graph realization enters the theorem. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

variable {P} (g : Shuffle P.color)

variable (R : P.SimpleGraphs)
def lookupSlot (v : P.Site) (j : I) : Fin (B.degTo v.1 j) ≃ Neigh R.val v j :=
  Fintype.equivOfCardEq ((card_fin _).trans (R.property.counts v j).symm)

def goalSite (a : P.Port) : P.Site := (lookupSlot R a.1 a.2.1 a.2.2).val
theorem slot_edge (a : P.Port) : (a.1,goalSite R a) ∈ R.val :=
  (lookupSlot R a.1 a.2.1 a.2.2).property.1
theorem slot_type (a : P.Port) : (goalSite R a).1 = a.2.1 :=
  (lookupSlot R a.1 a.2.1 a.2.2).property.2

theorem slot_exists {v w : P.Site} (h : (v,w) ∈ R.val) :
    ∃ b : P.Port, b.1 = v ∧ goalSite R b = w := by
  obtain ⟨x,u⟩ := (lookupSlot R v w.1).surjective ⟨w,h,rfl⟩
  exact ⟨⟨v,w.1,x⟩,rfl,congrArg Subtype.val u⟩

theorem slot_unique {a b : P.Port} (u : a.1 = b.1) (v : goalSite R a = goalSite R b) :
    a = b := by
  have l := (slot_type R a).symm.trans ((congrArg Sigma.fst v).trans (slot_type R b))
  obtain ⟨p,i,x⟩ := a
  obtain ⟨q,j,y⟩ := b
  change p = q at u
  change i = j at l
  subst q j
  have e : x = y := (lookupSlot R p i).injective (Subtype.ext v)
  subst y
  rfl

def pickOpp (a : P.Port) := (slot_exists R (R.property.sym _ _ (slot_edge R a))).choose

theorem opp_slot (a : P.Port) : (pickOpp R a).1 = goalSite R a ∧ goalSite R (pickOpp R a) = a.1 :=
  (slot_exists R (R.property.sym _ _ (slot_edge R a))).choose_spec

def realization : Pairing P.Port where
  mate := pickOpp R
  back a := slot_unique R ((opp_slot R _).1.trans (opp_slot R a).2)
    ((opp_slot R _).2.trans (opp_slot R a).1)
  free a h := R.property.irref a.1 (by
    have q := (opp_slot R a).1
    rw [h] at q
    exact q.symm ▸ slot_edge R a)

theorem realization_typed :
    (realization R).Respects P.color (Equiv.prodComm I I) := by
  intro a
  exact Prod.ext ((congrArg Sigma.fst (opp_slot R a).1).trans (slot_type R a))
    ((slot_type R _).symm.trans (congrArg Sigma.fst (opp_slot R a).2))

theorem simple_exists :
    ∃ g : Shuffle P.color, SimpleDraw g ∧ P.relation g = R.val := by
  obtain ⟨g,r⟩ := P.template.transitive (realization R) P.balanced.respects (realization_typed R)
  have w (a : P.Port) : (P.partner g a).1 = goalSite R a := by
    change P.draw g = realization R at r
    rw [partner,r]
    exact (opp_slot R a).1
  refine ⟨g,⟨fun a u => R.property.irref a.1 ?_,fun a y t q => slot_unique R t ?_⟩,?_⟩
  · have k := (w a).symm.trans u
    exact k ▸ slot_edge R a
  · exact (w y).symm.trans (q.trans (w a))
  · ext ⟨v,x⟩
    rw [incident]
    simp_rw [w]
    exact ⟨by rintro ⟨a,rfl,rfl⟩;exact slot_edge R a,slot_exists R⟩

end Types.Parts
end GaussianWave
end

/-! The local order action on presentations of a simple graph is free. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

variable {P} (g : Shuffle P.color)

theorem reorder_draw (s : P.Orders) :
    P.draw (P.shuffleBy s g) = (P.draw g).shifted (P.rotate s) := rfl

theorem reorder_simple (t : SimpleDraw g) (s : P.Orders) : SimpleDraw (P.shuffleBy s g) := by
  constructor
  · intro a
    obtain ⟨p,rfl⟩ := (P.rotate s).surjective a
    unfold NoLoop partner
    rw [P.draw_rotated]
    exact t.1 p
  · intro a y
    obtain ⟨p,rfl⟩ := (P.rotate s).surjective a
    obtain ⟨q,rfl⟩ := (P.rotate s).surjective y
    unfold partner
    rw [P.draw_rotated,P.draw_rotated]
    exact fun u v => congrArg (P.rotate s) (t.2 p q u v)

theorem reorder_relation (s : P.Orders) :
    P.relation (P.shuffleBy s g) = P.relation g := by
  ext ⟨v,w⟩
  rw [incident,incident]
  constructor
  · rintro ⟨p,d,u⟩
    obtain ⟨q,rfl⟩ := (P.rotate s).surjective p
    rw [partner,P.draw_rotated] at u
    exact ⟨q,d,u⟩
  · rintro ⟨p,d,u⟩
    exact ⟨P.rotate s p,d,by rw [partner,P.draw_rotated]; exact u⟩

theorem order_free (t : SimpleDraw g) :
    Function.Injective (fun s => P.draw (P.shuffleBy s g)) := by
  intro s z q
  change P.draw (P.shuffleBy s g) = P.draw (P.shuffleBy z g) at q
  have w (p : P.Port) : P.rotate s p = P.rotate z p := by
    refine (reorder_simple g t z).2 _ _ rfl ?_
    rw [partner,←q,P.draw_rotated,q,P.draw_rotated]
    rfl
  funext v b
  apply Equiv.ext
  intro i
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (w ⟨v,b,i⟩)).2)).2

abbrev ShufflesOf (g : Shuffle P.color) := {h : Shuffle P.color // P.draw h = P.draw g}
abbrev ShufflesFor (R : P.Relations) :=
  {h : Shuffle P.color // SimpleDraw h ∧ P.relation h = R}

def present (t : SimpleDraw g) (m : P.Orders × ShufflesOf g) : ShufflesFor (P.relation g) := by
  have u : SimpleDraw m.2.val := by
    unfold SimpleDraw NoLoop Single partner
    rw [m.2.property]
    exact t
  exact ⟨P.shuffleBy m.1 m.2.val,reorder_simple _ u _,(reorder_relation _ _).trans
    (by unfold relation; rw [m.2.property])⟩

theorem present_bijective (t : SimpleDraw g) : Function.Bijective (present g t) := by
  constructor
  · rintro ⟨s,u⟩ ⟨z,v⟩ h
    have e : P.shuffleBy s u.val = P.shuffleBy z v.val := congrArg Subtype.val h
    have w := congrArg P.draw e
    rw [reorder_draw,reorder_draw,u.property,v.property] at w
    have k := order_free g t (a₁ := s) (a₂ := z) w
    subst z
    exact Prod.ext rfl (Subtype.ext ((P.shuffleBy s).injective e))
  · rintro ⟨h,b,w⟩
    have q : P.matrix (P.draw g) = P.matrix (P.draw h) := by
      rw [matrix_simple g t,matrix_simple h b,w]
    obtain ⟨s,u⟩ := P.transitive_orders g h q
    let k := (P.shuffleBy s).symm h
    have z : P.shuffleBy s k = h := (P.shuffleBy s).apply_symm_apply h
    have r : P.draw k = P.draw g := by
      apply Pairing.shift_cancel _ _ (P.rotate s)
      rw [←reorder_draw,←reorder_draw,z,u]
    exact ⟨(s,⟨k,r⟩),Subtype.ext z⟩

theorem orders_count (P : B.Parts) :
    card P.Orders = ∏ i, (∏ j, (B.degTo i j).factorial) ^ P.n i := by
  unfold Orders OrderingAt
  rw [card_pi]
  simp only [card_pi,Fintype.card_perm,Fintype.card_fin]
  rw [Fintype.prod_sigma]
  simp

end Types.Parts
end GaussianWave
end

/-! Uniformity after conditioning and transfer of vanishing test means.
We set averages over the empty set to zero. Beyond the simplicity
threshold this convention is immaterial. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

variable {P} (g : Shuffle P.color)

variable (P)

def multiplicity := card P.Orders *
  card {p : Shuffle P.color // P.draw p = P.template}

theorem simple_count (R : P.SimpleGraphs) :
    card (ShufflesFor R.val) = P.multiplicity := by
  obtain ⟨p,t,r⟩ := simple_exists R
  rw [← r,← card_congr (Equiv.ofBijective _ (present_bijective p t)),card_prod]
  unfold multiplicity
  congr 1
  exact P.template.equal_fibers (P.draw p) P.template
    (P.template.shifted_respects P.balanced.respects p) P.balanced.respects

def asGraph (p : {p : Shuffle P.color // SimpleDraw p}) : P.SimpleGraphs :=
  ⟨P.relation p.val,prescribed_draw _ p.property⟩

theorem asGraph_count (R : P.SimpleGraphs) :
    card {p // P.asGraph p = R} = P.multiplicity := by
  rw [← P.simple_count R]
  apply card_congr
  exact { toFun := fun z => ⟨z.val.val,z.val.property,congrArg Subtype.val z.property⟩
          invFun := fun z => ⟨⟨z.val,z.property.1⟩,Subtype.ext z.property.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

abbrev MatrixTest (P : B.Parts) := Matrix P.Site P.Site ℝ → ℝ

def simpleMean (f : P.MatrixTest) : ℝ :=
  (∑ R : P.SimpleGraphs, f (adjacency R.val)) / card P.SimpleGraphs

def simplePart (f : P.MatrixTest) :=
  (draws P.color).mean fun g => if SimpleDraw g then f (P.matrix (P.draw g)) else 0

set_option maxHeartbeats 600000 in
theorem simplePart_eval (f : P.MatrixTest) :
    P.simplePart f = (P.multiplicity : ℝ) * (∑ R : P.SimpleGraphs, f (adjacency R.val)) /
      card (Shuffle P.color) := by
  unfold simplePart draws
  rw [Law.mean_uniform,← Finset.sum_filter,Finset.sum_subtype _ (p := SimpleDraw)
    (by intro x; simp),← Fintype.sum_fiberwise P.asGraph,Finset.mul_sum]
  apply congrArg (fun x : ℝ => x / card (Shuffle P.color))
  apply Finset.sum_congr rfl
  intro R _
  refine (Finset.sum_congr rfl (g := fun _ => f (adjacency R.val)) ?_).trans ?_
  · intro p _
    have q : P.relation p.val.val = R.val := congrArg Subtype.val p.property
    rw [matrix_simple _ p.val.property,q]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,P.asGraph_count]

theorem prob_simple :
    (draws P.color).prob SimpleDraw = (P.multiplicity : ℝ) * card P.SimpleGraphs /
      card (Shuffle P.color) := by
  have w := P.simplePart_eval (fun _ => 1)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at w
  exact w

theorem simple_uniform (f : P.MatrixTest) :
    P.simplePart f = (draws P.color).prob SimpleDraw * P.simpleMean f := by
  rw [P.simplePart_eval,P.prob_simple,simpleMean]
  by_cases h : card P.SimpleGraphs = 0
  · haveI := Fintype.card_eq_zero_iff.mp h
    simp
  have u : (card P.SimpleGraphs : ℝ) ≠ 0 := by exact_mod_cast h
  have v := (Nat.cast_pos (α := ℝ)).mpr (shuffle_pos P.color)
  field_simp

def plainMean (f : P.MatrixTest) := (draws P.color).mean fun g => f (P.matrix (P.draw g))

theorem simple_domination (f : P.MatrixTest) (u : ∀ M, 0 ≤ f M) (c : ℝ)
    (a : c ≤ (draws P.color).prob SimpleDraw) : c * P.simpleMean f ≤ P.plainMean f := by
  have z : 0 ≤ P.simpleMean f := div_nonneg
    (Finset.sum_nonneg fun _ _ => u _) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right a z).trans ?_
  rw [← simple_uniform]
  apply Law.mono
  intro g
  split
  · exact le_rfl
  · exact u _

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)
include grow
theorem simple_transfer (f : ∀ n, (Z n).MatrixTest) (u : ∀ n M, 0 ≤ f n M)
    (v : Tendsto (fun n => (Z n).plainMean (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => (Z n).simpleMean (f n)) atTop (𝓝 0) := by
  obtain ⟨c,h,N,p⟩ := simplicity B
  have q := v.div_const c
  rw [zero_div] at q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
  · exact Eventually.of_forall fun n => div_nonneg
      (Finset.sum_nonneg fun _ _ => u n _) (Nat.cast_nonneg _)
  filter_upwards [grow.eventually (eventually_ge_atTop (N:ℝ))] with n t
  exact (le_div_iff₀' h).mpr ((Z n).simple_domination (f n) (u n) c
    (p _ (by exact_mod_cast t)))

end Types.Parts
end GaussianWave
end

/-! Independent finite experiments and conditioning. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
open Sampling
namespace Counting.Law
variable {A : Type} [Fintype A] (Q : Law A)
theorem unit_bound (F : A → Prop) : Q.prob F ≤ 1 :=
  le_trans (Q.mono (fun i => by show (if F i then (1:ℝ) else 0) ≤ 1; split <;> simp))
    (Q.avg_const 1).le

def given (F : A → Prop) : Law A :=
  if u : 0 < Q.prob F then
    { p := fun i => Q.p i * (if F i then 1 else 0) / Q.prob F
      nonneg := fun i => div_nonneg (mul_nonneg (Q.nonneg _) (by split <;> norm_num)) u.le
      mass := by rw [← Finset.sum_div]; exact div_self u.ne' }
  else Q

theorem given_prob {F : A → Prop} (u : 0 < Q.prob F) (A' : A → Prop) :
    (Q.given F).prob A' = Q.prob (fun i => F i ∧ A' i) / Q.prob F := by
  rw [given,dif_pos u]
  simp only [prob,mean,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [div_mul_eq_mul_div]
  split_ifs <;> simp_all

variable [MeasurableSpace A] [MeasurableSingletonClass A]
def measureOf := ∑ i : A, ENNReal.ofReal (Q.p i) • Measure.dirac i

theorem as_measure (F : A → Prop) :
    Q.measureOf {i | F i} = ENNReal.ofReal (Q.prob F) := by
  rw [measureOf,Measure.finset_sum_apply]
  change _ = ENNReal.ofReal (∑ i, Q.p i * if F i then 1 else 0)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Q.nonneg _) (by split <;> simp))]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : F i <;> simp [Measure.smul_apply,Measure.dirac_apply,h]

instance full_mass : IsProbabilityMeasure Q.measureOf := by
  constructor
  have w := Q.as_measure (fun _ => True)
  have e : Q.prob (fun _ => True) = 1 := by simp [prob,Q.avg_const]
  simpa [e] using w

end Counting.Law

namespace Sampling
variable {J : ℕ → Type} [∀ n, Fintype (J n)]
    [∀ n, MeasurableSpace (J n)] [∀ n, MeasurableSingletonClass (J n)]
    (U : ∀ n, Law (J n))

def productLaw := Measure.infinitePi (fun n => (U n).measureOf)
instance product_prob : IsProbabilityMeasure (productLaw U) := by unfold productLaw; infer_instance

theorem independent_draws :
    iIndepFun (fun n => Function.eval (β := J) n) (productLaw U) :=
  iIndepFun_infinitePi (μ := fun n => (U n).measureOf) (X := fun _ => id)
    (fun _ => measurable_id)

theorem product_draws : DrawsAs (productLaw U) (fun n => Function.eval (β := J) n) U := by
  intro n A
  have h : MeasurableSet {i | A i} := Set.toFinite _ |>.measurableSet
  have e := measurePreserving_eval_infinitePi (fun n => (U n).measureOf) n
  refine ⟨(measurable_pi_apply n) h,?_⟩
  exact (congrArg ENNReal.toReal ((e.measure_preimage h.nullMeasurableSet).trans
    ((U n).as_measure A))).trans (ENNReal.toReal_ofReal ((U n).prob_nonneg _))

omit [∀ n, MeasurableSpace (J n)] [∀ n, MeasurableSingletonClass (J n)] in
theorem draws_exist : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
    IsProbabilityMeasure μ ∧ ∃ G : ∀ n, Ω → J n, DrawsAs μ G U := by
  letI : ∀ n, MeasurableSpace (J n) := fun _ => ⊤
  letI : ∀ n, MeasurableSingletonClass (J n) := fun _ => ⟨fun _ => trivial⟩
  exact ⟨_,_,productLaw U,inferInstance,_,product_draws U⟩

end Sampling

namespace Types.Parts
open Config.Numbering
variable (Z : ℕ → B.Parts)

theorem unconditioned : Subexponential Z (fun n => draws (Z n).color) := by
  intro r p
  refine Eventually.of_forall fun n A => ?_
  have t : 1 ≤ Real.exp (r*(Z n).N) := Real.one_le_exp (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (((draws _).unit_bound A).trans t) ((draws _).prob_nonneg A)

theorem condition_allowed (g : StrictMono fun n => (Z n).N)
    (F : ∀ n, Shuffle (Z n).color → Prop)
    {c : ℝ} (h : 0 < c) (b : ∀ᶠ n in atTop, c ≤ (draws (Z n).color).prob (F n)) :
    Subexponential Z (fun n => (draws (Z n).color).given (F n)) := by
  intro r p
  have w := Real.tendsto_exp_atTop.comp ((growing Z g).const_mul_atTop p)
  filter_upwards [b,w.eventually (eventually_ge_atTop c⁻¹)] with n a t A
  let Q := draws (Z n).color
  rw [sq]
  refine ((mul_le_mul_of_nonneg_right ((Q.given (F n)).unit_bound _) ((Q.given (F n)).prob_nonneg _))).trans ?_
  rw [one_mul,Law.given_prob _ (h.trans_le a),div_eq_inv_mul]
  refine mul_le_mul ((inv_anti₀ h a).trans ?_) (Q.prob_mono (fun _ q => q.2))
    (Q.prob_nonneg _) (Real.exp_pos _).le
  simpa only [one_div] using t

def simpleLaw (n : ℕ) := (draws (Z n).color).given SimpleDraw

theorem simple_allowed (g : StrictMono fun n => (Z n).N) : Subexponential Z (simpleLaw Z) := by
  obtain ⟨c,h,M,q⟩ := simplicity B
  exact condition_allowed Z g _ h ((g.tendsto_atTop.eventually (eventually_ge_atTop M)).mono
    fun _ p => q _ p)

end Types.Parts
end GaussianWave
end

/-! A characterization of almost-sure attainability along the very same
sizes. Independence is permitted and is unnecessary for the implication. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling
variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

variable [Nonempty Y] (X : Marginals D E Y) (Z : ℕ → B.Parts)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ∀ n, Ω → Shuffle (Z n).color} {U : Experiment Z}

def Realizable (μ : Measure Ω) (G : ∀ n, Ω → Shuffle (Z n).color) :=
  ∀ᵐ ω ∂μ, ∃ f : ∀ n, (Z n).Site → Y,
    Tendsto (fun n => (Z n).readAll D E (G n ω) (f n)) atTop (𝓝 X)

def meanTarget (n : ℕ) :=
  (draws (Z n).color).mean fun g => (Z n).attainable D E X g

def TypicalSizes (U : Experiment Z) :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (G : ∀ n, Ω → Shuffle (Z n).color),
    DrawsAs μ G U ∧ Realizable D E X Z μ G

variable (g : StrictMono fun n => (Z n).N) (u : Subexponential Z U)

include g u
theorem realizable_iff (a : DrawsAs μ G U) :
    Realizable D E X Z μ G ↔ Tendsto (meanTarget D E X Z) atTop (𝓝 0) := by
  have h := ae_errors Z U g u a (fun n i => (Z n).attainable D E X i)
    (fun n => (Z n).attainable_switch D E X)
  constructor
  · intro b
    obtain ⟨ω,t,⟨f,j⟩⟩ := (h.and b).exists
    have v := ((full_limit D E X).mp j).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (growing Z g))
    rw [zero_add] at v
    have w : Tendsto (fun n => (Z n).attainable D E X (G n ω)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
        (fun _ => attain_nn _ _ _ _ _) (fun n => attain_bound _ _ _ _ _ (f n))
    have p := w.sub t
    simpa only [sub_sub_cancel,sub_zero,meanTarget] using p
  intro b
  filter_upwards [h] with ω t
  refine ⟨fun n => (Z n).realizeAll D E X (G n ω),(full_limit D E X).mpr ?_⟩
  have p := t.add b
  unfold meanTarget at p
  simp only [sub_add_cancel,zero_add] at p
  exact p

theorem typical_sizes_iff :
    TypicalSizes D E X Z U ↔ Tendsto (meanTarget D E X Z) atTop (𝓝 0) := by
  constructor
  · rintro ⟨Ω,m,ν,q,H,a,b⟩
    exact (realizable_iff D E X Z g u a).mp b
  intro b
  obtain ⟨Ω,m,ν,q,H,a⟩ := draws_exist U
  exact ⟨Ω,m,ν,q,H,a,(realizable_iff D E X Z g u a).mpr b⟩

omit u in
theorem simple_typical_iff :
    TypicalSizes D E X Z (simpleLaw Z) ↔ TypicalSizes D E X Z (fun n => draws (Z n).color) :=
  (typical_sizes_iff D E X Z g (simple_allowed Z g)).trans
    (typical_sizes_iff D E X Z g (unconditioned Z)).symm

theorem independent_typical [∀ n, MeasurableSpace (Shuffle (Z n).color)]
    [∀ n, MeasurableSingletonClass (Shuffle (Z n).color)] :
    TypicalSizes D E X Z U ↔ Realizable D E X Z (productLaw U)
      (fun n => Function.eval (β := fun m => Shuffle (Z m).color) n) :=
  (typical_sizes_iff D E X Z g u).trans
    (realizable_iff D E X Z g u (product_draws U)).symm

omit u in
theorem simple_to_fresh (W : Process D) (p : TypicalSizes D E (profile D E W) Z (simpleLaw Z)) :
    W.FreshTypical E := by
  obtain ⟨Ω,m,ν,q,H,a,b⟩ := (simple_typical_iff D E (profile D E W) Z g).mp p
  refine ⟨Z,Ω,m,ν,q,H,growing Z g,a,?_⟩
  filter_upwards [b] with ω t
  obtain ⟨f,h⟩ := t
  exact ⟨f,tendsto_pi_nhds.mp h⟩

end Types.Parts
end GaussianWave
end

noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling
variable (Z : ℕ → B.Parts) (U : Experiment Z)

local instance (priority := 2500) profileSpace : MeasurableSpace (Profiles D E) := borel _
local instance profileBorel : BorelSpace (Profiles D E) := ⟨rfl⟩

theorem profile_metrizable : TopologicalSpace.MetrizableSpace (Profiles D E) :=
  (Homeomorph.piCongrRight (fun k => LPmap D E k)).isEmbedding.metrizableSpace

abbrev LawOfLaws := ProbabilityMeasure (Profiles D E)

def Recorded (ν : ℕ → LawOfLaws D E) : Prop :=
  ∀ n, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (G : Ω → Shuffle (Z n).color) (L : Ω → Profiles D E),
    (∀ A : Shuffle (Z n).color → Prop, μ.real {ω | A (G ω)} = (U n).prob A) ∧
    AEMeasurable L μ ∧ μ.map L = (ν n : Measure _) ∧
    ∀ᵐ ω ∂μ, (Z n).labels D E (G ω) (L ω)

def Supported (π : LawOfLaws D E) (X : Profiles D E) : Prop :=
  ∀ W : Set (Profiles D E), IsOpen W → X ∈ W → 0 < (π : Measure _) W

variable {ν : ℕ → LawOfLaws D E} (m : Recorded D E Z U ν)
include m

theorem recorded_mass (n : ℕ) (W : Set (Profiles D E)) (a : MeasurableSet W) :
    (ν n : Measure _) W ≤ ENNReal.ofReal
      ((U n).prob (hits (fun n => (Z n).labels D E) W n)) := by
  obtain ⟨Ω,σ,μ,p,G,L,h,e,r,t⟩ := m n
  rw [← r,Measure.map_apply_of_aemeasurable e a,← h,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply measure_mono_ae
  filter_upwards [t] with ω i v
  exact ⟨L ω,v,i⟩

theorem recorded_tight :
    IsTightMeasureSet (Set.range (fun n => (ν n : Measure (Profiles D E)))) := by
  haveI := D.countable
  obtain ⟨K,t,c,_⟩ := compact_profiles D E (fun _ g f _ => invariant_realization g f E)
  apply IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε u
  refine ⟨K,t,?_⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨Ω,σ,μ,p,G,L,h,e,r,l⟩ := m n
  change (ν n : Measure (Profiles D E)) Kᶜ ≤ ε
  rw [← r,Measure.map_apply_of_aemeasurable e t.isClosed.measurableSet.compl]
  refine le_trans (le_of_eq (ae_iff.mp (show ∀ᵐ ω ∂μ, L ω ∈ K from ?_))) u.le
  filter_upwards [l] with ω y
  obtain ⟨f,b,w⟩ := y
  exact w.symm ▸ c _ _ _ b

theorem supported_hits {π : LawOfLaws D E} (w : Tendsto ν atTop (𝓝 π))
    {X : Profiles D E} (s : Supported D E π X) {W : Set (Profiles D E)}
    (o : IsOpen W) (x : X ∈ W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ (U n).prob (hits (fun n => (Z n).labels D E) W n) := by
  letI := profile_metrizable D E
  letI := TopologicalSpace.metrizableSpaceMetric (Profiles D E)
  obtain ⟨c,_,p,h⟩ := ENNReal.lt_iff_exists_real_btwn.mp (s W o x)
  refine ⟨c,ENNReal.ofReal_pos.mp p,?_⟩
  have r := ProbabilityMeasure.le_liminf_measure_open_of_tendsto w o
  filter_upwards [eventually_lt_of_lt_liminf (h.trans_le r)] with n v
  exact le_of_not_gt fun q => (v.trans_le (recorded_mass D E Z U m n W o.measurableSet)).not_ge
    (ENNReal.ofReal_le_ofReal q.le)

end Types.Parts
end GaussianWave
end

/-! Tightness and support-to-typicality, along the given strictly
increasing sizes, with random label selection and change of law. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

attribute [local instance 2500] profileSpace
attribute [local instance] profileBorel
open Sampling
variable (Z : ℕ → B.Parts) (U : Experiment Z)
  {ν : ℕ → LawOfLaws D E} {π : LawOfLaws D E} {X : Profiles D E}
  (m : Recorded D E Z U ν) (w : Tendsto ν atTop (𝓝 π)) (s : Supported D E π X)

include m w s
theorem supported_realization :
    ∃ W : Process D, profile D E W = X ∧
      (∀ x, MemLp (fun z => z x) 2 W.μ) ∧ W.rootSecond E ≤ 1 := by
  haveI := D.countable
  have p : Persistent U (fun n => (Z n).labels D E) X := by
    intro A h t
    obtain ⟨W,b,o,y⟩ := mem_nhds_iff.mp h
    obtain ⟨c,u,r⟩ := supported_hits D E Z U m w s o y
    obtain ⟨n,q,v⟩ := (r.and (t.eventually (gt_mem_nhds u))).exists
    exact (lt_of_le_of_lt (q.trans ((U n).prob_mono fun _ ⟨M,j,a⟩ => ⟨M,b j,a⟩)) v).false
  obtain ⟨K,d,f,k⟩ := compact_profiles D E (fun _ g i _ => invariant_realization g i E)
  obtain ⟨n,g,L,t,u⟩ := p.choose
  unfold labels at u
  choose l v r using u
  have a : X ∈ K := d.isClosed.mem_of_tendsto t
    (Eventually.of_forall fun i => (r i).symm ▸ f _ _ _ (v i))
  obtain ⟨W,b⟩ := k X a
  refine ⟨W,b,square_limit D E (Z := Z ∘ n) (g := g) (f := l) ?_ v⟩
  rw [b]
  exact t.congr' (Eventually.of_forall r)

variable (g : StrictMono fun n => (Z n).N) (u : Subexponential Z U)
include g u
theorem supported_mean : Tendsto (meanTarget D E X Z) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε a
  let S := {M : Profiles D E | fullGap D E M X < ε/3}
  have v : IsOpen S := isOpen_lt (full_continuous D E X) continuous_const
  have y : X ∈ S := by show fullGap D E X X < _;rw [full_zero]; positivity
  obtain ⟨c,p,t⟩ := supported_hits D E Z U m w s v y
  have b := (summable_errors Z U g u (fun n i => (Z n).attainable D E X i)
    (fun n => (Z n).attainable_switch D E X) (show 0 < ε/3 by positivity)).tendsto_atTop_zero
  have r := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (growing Z g)
  filter_upwards [t,b.eventually (gt_mem_nhds p),r.eventually (gt_mem_nhds
    (show (0:ℝ) < ε/3 by positivity))] with n h l j
  have nn : 0 ≤ meanTarget D E X Z n :=
    (draws (Z n).color).mean_nonneg (fun _ => attain_nn _ _ _ _ _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
  by_contra! z
  apply l.not_ge
  refine h.trans ((U n).prob_mono ?_)
  rintro i ⟨M,k,f,_,rfl⟩
  change fullGap D E ((Z n).readAll D E i f) X < ε/3 at k
  change 1 / ((Z n).N : ℝ) < ε/3 at j
  change ε/3 ≤ |(Z n).attainable D E X i - meanTarget D E X Z n|
  exact le_abs.mpr (.inr (by linarith [(Z n).attain_bound D E X i f]))

theorem support_typical :
    TypicalSizes D E X Z (fun n => draws (Z n).color) ∧
    ∃ W : Process D, profile D E W = X ∧ W.FreshTypical E ∧
      (∀ x, MemLp (fun z => z x) 2 W.μ) ∧ W.rootSecond E ≤ 1 := by
  have a := (typical_sizes_iff D E X Z g (unconditioned Z)).mpr
    (supported_mean D E Z U m w s g u)
  obtain ⟨W,b,v⟩ := supported_realization D E Z U m w s
  exact ⟨a,W,b,simple_to_fresh D E Z g W ((simple_typical_iff _ _ _ _ g).mpr (b.symm ▸ a)),v⟩

omit s in
theorem single_typical :
    IsTightMeasureSet (Set.range (fun n => (ν n : Measure (Profiles D E)))) ∧
    ∀ X, Supported D E π X → TypicalSizes D E X Z (fun n => draws (Z n).color) :=
  ⟨recorded_tight D E Z U m,fun _ y => (support_typical D E Z U m w y g u).1⟩

omit u s m in
theorem conditioned_single_typical (F : ∀ n, Shuffle (Z n).color → Prop)
    {c : ℝ} (h : 0 < c) (b : ∀ᶠ n in atTop, c ≤ (draws (Z n).color).prob (F n))
    (q : Recorded D E Z (fun n => (draws (Z n).color).given (F n)) ν) :
    IsTightMeasureSet (Set.range (fun n => (ν n : Measure (Profiles D E)))) ∧
    ∀ X, Supported D E π X → TypicalSizes D E X Z (fun n => draws (Z n).color) :=
  single_typical D E Z _ q w g (condition_allowed Z g F h b)

end Types.Parts
end GaussianWave
end
