import GaussianWave.Eigenbases

/-!
# Smoothing a function of a uniform shuffle by a single transposition
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

open Config.Numbering
namespace Config
variable {A C : Type} [Fintype A] {c : A → C}

def SwitchBound (f : Shuffle c → ℝ) (L : ℝ) :=
  ∀ (p : Shuffle c) (x y : A) (h : c x = c y), |f (trans c h p) - f p| ≤ L

def Depends (f : Shuffle c → ℝ) (S : Finset A) :=
  ∀ p q : Shuffle c, (∀ x ∈ S, p.val.symm x = q.val.symm x) → f p = f q

variable (c) (S : Finset A) (x : A)
abbrev Available := {y : A // y ∉ S ∧ c x = c y}

def expose (a : x ∉ S) : Law (Available c S x) :=
  Law.uniform (card_pos_iff.mpr ⟨x,a,rfl⟩)

variable {c S x}

def smooth (a : x ∉ S) (f : Shuffle c → ℝ) (p : Shuffle c) :=
  (expose c S x a).mean fun y => f (trans c y.property.2 p)

omit [Fintype A] in
theorem recolor (p : Shuffle c) (i : A) : c (p.val.symm i) = c i := by
  rw [← p.property (p.val.symm i),Equiv.apply_symm_apply]

def rematch (p q : Shuffle c) (h : ∀ i ∈ S, p.val.symm i = q.val.symm i)
    (y : Available c S x) : Available c S x := by
  refine ⟨q.val (p.val.symm y),?_,by rw [q.property,recolor p]; exact y.property.2⟩
  intro e
  have u := h _ e
  rw [Equiv.symm_apply_apply] at u
  exact y.property.1 ((p.val.symm.injective u) ▸ e)

def matchSlots (p q : Shuffle c) (h : ∀ i ∈ S, p.val.symm i = q.val.symm i) :
    Equiv.Perm (Available c S x) where
  toFun := rematch p q h
  invFun := rematch q p (fun i u => (h i u).symm)
  left_inv := by intro y; apply Subtype.ext; simp [rematch]
  right_inv := by intro y; apply Subtype.ext; simp [rematch]

omit [Fintype A] in
theorem unswap (p : Shuffle c) {x y : A} (h : c x = c y) (i : A) :
    (trans c h p).val.symm i = p.val.symm (Equiv.swap x y i) := by
  change p.val.symm ((Equiv.swap x y).symm i) = _
  rw [Equiv.symm_swap]

theorem Depends.smooth {f : Shuffle c → ℝ} (a : x ∉ S)
    (h : Depends f (insert x S)) : Depends (Config.smooth a f) S := by
  intro p q m
  let σ : Equiv.Perm (Available c S x) := matchSlots p q m
  let G (y : Available c S x) := f (trans c y.property.2 q)
  have u : (expose c S x a).mean (fun y => G (σ y)) = (expose c S x a).mean G :=
    Law.uniform_reindex _ _ _
  apply Eq.trans _ u
  apply congrArg (expose c S x a).mean
  funext y
  apply h
  intro i hi
  rw [unswap,unswap]
  rcases Finset.mem_insert.mp hi with rfl|t
  · rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
    exact (q.val.symm_apply_apply _).symm
  rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem t a)
    (ne_of_mem_of_not_mem t y.property.1),Equiv.swap_apply_of_ne_of_ne
    (ne_of_mem_of_not_mem t a) (ne_of_mem_of_not_mem t (σ y).property.1)]
  exact m _ t

omit [Fintype A] in
theorem SwitchBound.after {f : Shuffle c → ℝ} {L : ℝ} (h : SwitchBound f L)
    (p : Shuffle c) (r : Shuffle c) {x y : A} (e : c x = c y) :
    |f (Pairing.compose r (trans c e p)) - f (Pairing.compose r p)| ≤ L := by
  have t : c (r.val x) = c (r.val y) := by rw [r.property,r.property,e]
  have u : Pairing.compose r (trans c e p) = trans c t (Pairing.compose r p) := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change r.val (Equiv.swap x y (p.val i)) = Equiv.swap (r.val x) (r.val y) (r.val (p.val i))
    simp [Equiv.swap_apply_def,apply_ite r.val]
  rw [u]
  exact h _ _ _ _

theorem SwitchBound.smooth {f : Shuffle c → ℝ} {L : ℝ} (a : x ∉ S) (h : SwitchBound f L) :
    SwitchBound (Config.smooth a f) L := by
  intro p y z e
  unfold Config.smooth
  rw [← map_sub]
  exact Types.Parts.law_abs _ _ (fun i => h.after p (swapPoint c i.property.2) e)

end Config
end GaussianWave

end

/-!
# A bounded differences estimate for multitype shuffles
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

open Config.Numbering
namespace Config
variable {A C : Type} [Fintype A] {c : A → C}

variable {S : Finset A} {x : A}

theorem smooth_mean (a : x ∉ S) (f : Shuffle c → ℝ) :
    (draws c).mean (smooth a f) = (draws c).mean f := by
  unfold smooth
  rw [Law.swap (draws c) (expose c S x a) (fun y p => f (trans c y.property.2 p))]
  exact Eq.trans (congrArg (expose c S x a).mean (funext fun y =>
    Law.uniform_reindex (shuffle_pos c) (trans c y.property.2) f)) (Law.avg_const _ _)

theorem sq_avg (P : Law A) (f : A → ℝ) (d : ℝ) :
    P.mean (fun x => (f x - d)^2) =
      P.mean (fun x => (f x)^2) - (P.mean f)^2 + (P.mean f - d)^2 := by
  have e : (fun x => (f x - d)^2) =
      ((fun x => (f x)^2) - (2*d) • f + (fun _ => d^2) : A → ℝ) := by
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,map_add,map_sub,map_smul,smul_eq_mul,P.avg_const]
  ring

variable {f : Shuffle c → ℝ} {L : ℝ}
theorem smooth_sq (a : x ∉ S) (h : SwitchBound f L) (p : Shuffle c) :
    smooth a (fun i => (f i)^2) p ≤ (smooth a f p)^2 + L^2 := by
  let Q := expose c S x a
  let F := fun y : Available c S x => f (trans c y.property.2 p)
  have d : Q.mean (fun y => (F y - f p)^2) ≤ L^2 := by
    refine le_trans (Q.mono ?_) (Q.avg_const _).le
    intro y
    exact sq_le_sq' (abs_le.mp (h p x y y.property.2)).1 (abs_le.mp (h p x y y.property.2)).2
  rw [sq_avg] at d
  change Q.mean (fun y => (F y)^2) ≤ (Q.mean F)^2 + L^2
  linarith [sq_nonneg (Q.mean F - f p)]

theorem Depends.square (h : Depends f S) (u : SwitchBound f L) :
    (draws c).mean (fun p => (f p)^2) ≤ ((draws c).mean f)^2 + S.card * L^2 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    let q : Shuffle c := ⟨Equiv.refl _,fun _ => rfl⟩
    have r : f = fun _ => f q := funext fun i => h i q (by simp)
    rw [r,Law.avg_const,Law.avg_const]
    simp
  | @insert x S a ih =>
    have d := ih (h.smooth a) (u.smooth a)
    have r := (draws c).mono (smooth_sq a u)
    rw [smooth_mean] at r d
    change _ ≤ (draws c).mean ((fun i => (Config.smooth a f i)^2) + (fun _ => L^2)) at r
    rw [map_add,Law.avg_const] at r
    rw [Finset.card_insert_of_notMem a,Nat.cast_add,Nat.cast_one]
    linarith

theorem SwitchBound.variance (u : SwitchBound f L) :
    (draws c).mean (fun p => (f p - (draws c).mean f)^2) ≤ card A * L^2 := by
  have v : Depends f Finset.univ := by
    intro p q h
    have e : p.val.symm = q.val.symm := Equiv.ext fun i => h i (Finset.mem_univ i)
    exact congrArg f (Subtype.ext (Equiv.symm_bijective.injective e))
  rw [sq_avg,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  have w := v.square u
  rw [Finset.card_univ] at w
  linarith

end Config
end GaussianWave

end

/-!
# Transposing two ports affects only roots reaching an endpoint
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
variable {g : Shuffle P.color} {r : V} {K : ℕ}
    (L : P.Cover D (P.draw g)) (s : P.Orders) {a b : P.Port} (e : P.color a = P.color b)
    (away : ∀ i ∈ L.map '' (D.ball r K), i ≠ a.1 ∧ i ≠ b.1)

theorem trans_mate (g : Shuffle P.color) (p : P.Port)
    (u : p.1 ≠ a.1 ∧ p.1 ≠ b.1)
    (v : ((P.draw g).mate p).1 ≠ a.1 ∧ ((P.draw g).mate p).1 ≠ b.1) :
    (P.draw (trans P.color e g)).mate p = (P.draw g).mate p := by
  have h := next_swap (P := P.template) e (x := p)
    (fun w => u.1 (congrArg Sigma.fst w)) (fun w => u.2 (congrArg Sigma.fst w)) g
  have v1 : Config.next P.template g p ≠ a := fun w => v.1 (congrArg Sigma.fst w)
  have v2 : Config.next P.template g p ≠ b := fun w => v.2 (congrArg Sigma.fst w)
  simp only [Equiv.swap_apply_def,if_neg v1,if_neg v2] at h
  exact h

include away in
theorem switch_walk (n : ℕ) (h : D.depth r x + n ≤ K) :
    P.numbering.walk (P.draw (P.shuffleBy s g)) id n (L.map x) =
      P.numbering.walk (P.draw (P.shuffleBy s (trans P.color e g))) id n (L.map x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext
    · rfl
    funext j
    simp only [walk,ArrayAt.build]
    cases u : P.numbering.get (L.map x) j with
    | none => rfl
    | some p =>
      have f : p.1 = L.map x := (P.read_port u).1
      obtain ⟨q,rfl⟩ := (P.rotate s).surjective p
      obtain ⟨i,rfl⟩ := (L.chart x).realized q f
      have v : D.depth r i.val + n ≤ K := by
        have a := D.depth_move i.property.symm r
        rw [D.depth_comm i.val r,D.depth_comm x r] at a
        omega
      have u1 := away _ ⟨x,by change D.depth r x ≤ K; omega,rfl⟩
      have u2 := away _ ⟨i.val,by change D.depth r i.val ≤ K; omega,rfl⟩
      have eq : ((P.draw g).mate (L.port i.property)).1 ≠ a.1 ∧
          ((P.draw g).mate (L.port i.property)).1 ≠ b.1 := by rw [L.back]; exact u2
      simp only [Option.map_some]
      rw [show (L.chart x).port i.property = L.port i.property from rfl,
        P.draw_rotated,P.draw_rotated,trans_mate e g _ u1 eq,L.back]
      exact congrArg some (congrArg (ArrayAt.cut _ _ n) (ih v))

variable (D : TypedTree B V) (E : Expanding B) (k : ℕ) (i : I)
    (g : Shuffle P.color)

def touched (v : P.Site) (j : Fin (P.n i)) :=
  ∃ y : region D E k i, (P.starRows D E i).site g j y.val = v

theorem touched_rate (v : P.Site) :
    (Law.uniform (P.root_pos i)).prob (touched D E k i g v) ≤ reachCost D E k i / P.N := by
  rw [reachCost,Finset.sum_div]
  let T := P.starRows D E i
  have q (y : region D E k i) := T.hit_point (inv_pos.mpr (B.positive i)).le g y.val v
  refine le_trans ?_ (Finset.sum_le_sum (fun y _ => q y))
  exact T.law.union_bound _ (fun (y : region D E k i) j => T.site g j y.val = v)
    (fun _ h => h)

theorem unaffected (f : P.Site → ℝ) (v : Fin (P.n i)) (u : ¬ touched D E k i g a.1 v)
    (w : ¬ touched D E k i g b.1 v) :
    P.sampleBall D E k i g f (v,s) =
      P.sampleBall D E k i (trans P.color e g) f (v,s) := by
  let L := (P.star_lift D E i g v).choose
  have h : ∀ j ∈ L.map '' D.ball (D.root E i) k, j ≠ a.1 ∧ j ≠ b.1 := by
    rintro _ ⟨z,p,rfl⟩
    exact ⟨fun t => u ⟨⟨z,p⟩,t⟩,fun t => w ⟨⟨z,p⟩,t⟩⟩
  have t := switch_walk L s e h k (x := D.root E i) (by simp)
  have r : L.map (D.root E i) = (P.sitesOf i v).val := (P.star_lift D E i g v).choose_spec.2.1
  rw [r,P.star_read D E i,P.star_read D E i,rooted_iff] at t
  funext j
  exact congrArg f (t (orderOfSet (region D E k i) j)
    ⟨((equivFin (region D E k i)).symm j).property,by simp⟩)

end Types.Parts
end GaussianWave

end

/-!
# Controlling the empirical weak distance uniformly in all labelings
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

open MeasureTheory Sampling Config.Numbering

namespace Sampling
variable {A T : Type} [Fintype A] [MetricSpace T] [MeasurableSpace T] [BorelSpace T]

theorem uniform_set (p : 0 < card A) (u : A → T) {S : Set T} (h : MeasurableSet S) :
    (uniformImage p u : Measure _).real S = (Law.uniform p).prob (fun i => u i ∈ S) := by
  rw [← integral_indicator_one h,uniform_integral,Law.prob]
  apply congrArg (Law.uniform p).mean
  funext i
  by_cases a : u i ∈ S <;> simp [a]

theorem lp_couple (p : 0 < card A) (u v : A → T) {δ : ℝ}
    (h : (Law.uniform p).prob (fun i => u i ≠ v i) ≤ δ) :
    levyProkhorovDist (uniformImage p u : Measure T) (uniformImage p v : Measure T) ≤ δ := by
  have d := ((Law.uniform p).prob_nonneg _).trans h
  apply levyProkhorovDist_le_of_forall_le _ _ d
  intro ε S r m
  let Q := Law.uniform p
  have a : Q.prob (fun i => u i ∈ S) ≤ Q.prob (fun i => v i ∈ S) + Q.prob (fun i => u i ≠ v i) := by
    unfold Law.prob
    rw [← map_add]
    apply Q.mono
    intro i
    simp only [Pi.add_apply]
    split_ifs <;> grind
  have b := (a.trans (add_le_add le_rfl (h.trans r.le)))
  unfold Q at b
  rw [← uniform_set p u m,← uniform_set p v m] at b
  have z := ENNReal.ofReal_le_ofReal b
  rw [ENNReal.ofReal_add measureReal_nonneg (d.trans r.le),Measure.real,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at z
  exact z.trans (add_le_add (measure_mono (Metric.self_subset_thickening (d.trans_lt r) _)) le_rfl)

end Sampling
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) (k : ℕ)
    (P : B.Parts) (g : Shuffle P.color) {a b : P.Port} (e : P.color a = P.color b)

def LPmap : Obs D E k ≃ₜ (∀ i : I,
    LevyProkhorov (ProbabilityMeasure (Vec (card (region D E k i))))) :=
  Homeomorph.piCongrRight fun _ => homeomorph_probabilityMeasure_levyProkhorov

def switchCost := ∑ i, 2 * reachCost D E k i

theorem reach_nonneg (i : I) : 0 ≤ reachCost D E k i :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (inv_pos.mpr (B.positive i)).le (by positivity))

theorem switch_nonneg : 0 ≤ switchCost D E k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (reach_nonneg D E k i)

theorem switch_lp (f : P.Site → ℝ) :
    dist (LPmap D E k (P.observed D E k g f))
      (LPmap D E k (P.observed D E k (trans P.color e g) f)) ≤ switchCost D E k / P.N := by
  apply (dist_pi_le_iff (div_nonneg (switch_nonneg D E k) (by positivity))).mpr
  intro i
  have m : 2 * reachCost D E k i ≤ switchCost D E k :=
    Finset.single_le_sum (f := fun j => 2 * reachCost D E k j)
      (fun j _ => mul_nonneg (by norm_num) (reach_nonneg D E k j)) (Finset.mem_univ i)
  refine le_trans ?_ (div_le_div_of_nonneg_right m (Nat.cast_nonneg _))
  apply lp_couple (P.samples_pos i) (P.sampleBall D E k i g f)
    (P.sampleBall D E k i (trans P.color e g) f)
  let U := Law.uniform (P.root_pos i)
  rw [Law.prob,LawUniform_prod (P.root_pos i) P.orders_pos,two_mul,add_div]
  refine le_trans ?_ ((Law.avg_const (Law.uniform P.orders_pos) _).le)
  apply Law.mono
  intro s
  refine le_trans ?_ (add_le_add (touched_rate D E k i g a.1) (touched_rate D E k i g b.1))
  unfold Law.prob
  rw [← map_add]
  apply U.mono
  intro v
  simp only [Pi.add_apply]
  have u := unaffected s e D E k i g f v
  split_ifs <;> grind

end Types.Parts
end GaussianWave

end

/-!
# Concentration of distance to the attainable empirical laws

A labeling within 1/N of the infimum is chosen as a function of the
adjacency matrix. The Lipschitz bound includes the selection error.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

open Config.Numbering
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) (P : B.Parts)
open Sampling Quant

variable (X : Process D) (k : ℕ)

def gap (g : Shuffle P.color) (f : P.Site → ℝ) :=
  dist (LPmap D E k (P.observed D E k g f)) (LPmap D E k (target D E k X))

theorem approx_signal : ∃ f : P.GraphSignal, ∀ g v,
    P.gap D E X k g (P.signal f g) ≤ P.gap D E X k g v + 1 / P.N := by
  have e (m : Matrix P.Site P.Site ℝ) : ∃ u : P.Site → ℝ, ∀ g, P.matrix (P.draw g) = m →
      ∀ v, P.gap D E X k g u ≤ P.gap D E X k g v + 1 / P.N := by
    by_cases h : ∃ i, P.matrix (P.draw i) = m
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨w,t⟩ := near_min (P.gap D E X k i) (fun _ => dist_nonneg)
        (one_div_pos.mpr (Nat.cast_pos.mpr P.size))
      refine ⟨w,fun g r v => ?_⟩
      unfold gap
      rw [P.observed_eq D E k r w,P.observed_eq D E k r v]
      exact t v
    exact ⟨0,fun g r => (h ⟨g,r⟩).elim⟩
  choose f u using e
  exact ⟨f,fun g => u _ g rfl⟩

def nearSignal := (P.approx_signal D E X k).choose

def best (g : Shuffle P.color) := P.gap D E X k g (P.signal (P.nearSignal D E X k) g)

theorem best_le (g : Shuffle P.color) (v : P.Site → ℝ) :
    P.best D E X k g ≤ P.gap D E X k g v + 1/P.N :=
  (P.approx_signal D E X k).choose_spec g v

theorem best_switch : SwitchBound (P.best D E X k) ((switchCost D E k + 1)/P.N) := by
  intro p x y e
  let q := trans P.color e p
  let f := P.signal (P.nearSignal D E X k)
  have v (z : P.Site → ℝ) :
      |P.gap D E X k p z - P.gap D E X k q z| ≤ switchCost D E k / P.N :=
    (abs_dist_sub_le _ _ _).trans (switch_lp D E k P p e z)
  have a := P.best_le D E X k q (f p)
  have b := P.best_le D E X k p (f q)
  change |P.gap D E X k q (f q) - P.gap D E X k p (f p)| ≤ _
  unfold best at a b
  change P.gap D E X k q (f q) ≤ _ at a
  change P.gap D E X k p (f p) ≤ _ at b
  rw [abs_le,add_div]
  constructor <;> linarith [(abs_le.mp (v (f p))).1,(abs_le.mp (v (f q))).2]

theorem port_bound : card P.Port ≤ P.N * B.maxDegree := by
  calc card P.Port = ∑ v, card (P.Out v) := Fintype.card_sigma
       _ ≤ ∑ _ : P.Site, B.maxDegree := Finset.sum_le_sum fun i _ => by
         rw [P.out_degree]; exact degree_le _
       _ = _ := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,P.sites]

def expectedBest := (draws P.color).mean (P.best D E X k)

def errorSquare (g : Shuffle P.color) := (P.best D E X k g - P.expectedBest D E X k)^2

theorem error_bound :
    (draws P.color).mean (P.errorSquare D E X k) ≤
      B.maxDegree * (switchCost D E k + 1)^2 / P.N := by
  refine (P.best_switch D E X k).variance.trans ?_
  have a : (card P.Port : ℝ) ≤ P.N * (B.maxDegree : ℝ) := by exact_mod_cast P.port_bound
  refine (mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans ?_
  have b : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  apply le_of_eq
  field_simp

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)

include grow in
theorem small_error :
    Tendsto (fun n => (draws (Z n).color).mean ((Z n).errorSquare D E X k)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop grow)
    (fun n => (draws (Z n).color).mean_nonneg fun _ => sq_nonneg _)
    (fun n => (Z n).error_bound D E X k)

end Types.Parts
end GaussianWave

end

/-!
# Selecting witnesses with small collisions and typical optimal distances
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

namespace Sampling
variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    {T : Type} [TopologicalSpace T] [FirstCountableTopology T]
    {U : ∀ n, Law (Ω n)} {R : ∀ n, Ω n → T → Prop} {x : T}

theorem Persistent.small (p : Persistent U R x) {Y : ∀ n, Ω n → ℝ}
    (q : InProb U Y 0) :
    ∃ (n : ℕ → ℕ) (g : ∀ j, Ω (n j)) (z : ℕ → T), Tendsto n atTop atTop ∧
      Tendsto z atTop (𝓝 x) ∧ Tendsto (fun j => Y (n j) (g j)) atTop (𝓝 0) ∧
      ∀ j, R (n j) (g j) (z j) := by
  let S := {v : T × ℝ × ℝ | ∃ n g, R n g v.1 ∧ Y n g = v.2.1 ∧ (Quant.step n)⁻¹ = v.2.2}
  have e : (x,0,0) ∈ _root_.closure S := by
    apply mem_closure_iff_nhds.mpr
    intro W h
    rw [nhds_prod_eq,nhds_prod_eq] at h
    obtain ⟨A,a,B,b,r⟩ := mem_prod_iff.mp h
    obtain ⟨C,c,D,d,s⟩ := mem_prod_iff.mp b
    by_contra u
    apply p A a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (q C c)
      (.of_forall fun _ => Law.prob_nonneg _ _) ?_
    filter_upwards [Quant.fine.eventually d] with n v
    apply Law.prob_mono
    rintro g ⟨y,t,j⟩ w
    exact u ⟨(y,Y n g,(Quant.step n)⁻¹),r ⟨t,s ⟨w,v⟩⟩,n,g,j,rfl,rfl⟩
  obtain ⟨z,h,t⟩ := mem_closure_iff_seq_limit.mp e
  change ∀ j, ∃ n g, R n g (z j).1 ∧ Y n g = (z j).2.1 ∧ (Quant.step n)⁻¹ = (z j).2.2 at h
  choose n g v a b using h
  refine ⟨n,g,fun j => (z j).1,?_,t.fst_nhds,
    t.snd_nhds.fst_nhds.congr' (.of_forall fun j => (a j).symm),v⟩
  apply tendsto_atTop.2
  intro i
  filter_upwards [t.snd_nhds.snd_nhds.eventually
    (gt_mem_nhds (inv_pos.mpr (Quant.step_pos i)))] with j r
  rw [← b j] at r
  by_contra! d
  exact (not_le.mpr r) (inv_anti₀ (Quant.step_pos _) (by unfold Quant.step; gcongr))

end Sampling
end GaussianWave

end

/-!
# Support to typicality for the counting argument

Non-vanishing probabilities of admission to each neighborhood suffice.
Deterministic signals on the adjacency matrices are recovered, after
a subsequence for each radius, in probability under the original model.
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Filter Topology Matrix
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite

open Config.Numbering
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) (P : B.Parts)
open Sampling Quant

variable (X : Process D) (k : ℕ)

variable (Z : ℕ → B.Parts) (grow : Tendsto (fun n => ((Z n).N : ℝ)) atTop atTop)

theorem profile_prob (t : Tendsto (fun n => (Z n).expectedBest D E X k) atTop (𝓝 0)) :
    InProb (lawOfGraphs Z)
      (fun n g => (Z n).observed D E k g ((Z n).signal ((Z n).nearSignal D E X k) g))
      (target D E k X) := by
  have q : InProb (lawOfGraphs Z) (fun n => (Z n).best D E X k) 0 :=
    inProb_of_mean_zero (fun _ _ => dist_nonneg) t
  apply q.pull
  intro S m
  let e := LPmap D E k
  have y := e.symm.continuous.tendsto (e (target D E k X))
  rw [e.symm_apply_apply] at y
  obtain ⟨ε,a,b⟩ := Metric.mem_nhds_iff.mp (y m)
  refine ⟨Set.Iio ε,gt_mem_nhds a,fun n i u => ?_⟩
  have p := b (show e ((Z n).observed D E k i ((Z n).signal ((Z n).nearSignal D E X k) i))
    ∈ Metric.ball (e (target D E k X)) ε from u)
  simpa only [Set.mem_preimage,e.symm_apply_apply] using p

include grow in
theorem optimize {g : ∀ n, Shuffle (Z n).color} {f : ∀ n, (Z n).Site → ℝ}
    (p : Tendsto (fun n => (Z n).observed D E k (g n) (f n)) atTop (𝓝 (target D E k X)))
    (q : Tendsto (fun n => (Z n).errorSquare D E X k (g n)) atTop (𝓝 0)) :
    Tendsto (fun n => (Z n).expectedBest D E X k) atTop (𝓝 0) := by
  have d := tendsto_iff_dist_tendsto_zero.mp (((LPmap D E k).continuous.tendsto _).comp p)
  have t := (d.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop grow)).add q.sqrt
  simp only [zero_add,Real.sqrt_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun n => (draws (Z n).color).mean_nonneg fun _ => dist_nonneg) ?_
  intro n
  have a := (Z n).best_le D E X k (g n) (f n)
  change _ ≤ (Z n).gap D E X k (g n) (f n) + _ + _
  rw [errorSquare,Real.sqrt_sq_eq_abs]
  linarith [neg_le_abs ((Z n).best D E X k (g n) - (Z n).expectedBest D E X k)]

theorem collision_nn (d : ℕ) (g : Shuffle P.color) : 0 ≤ P.collisionRate d g :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

include grow in
theorem support_at (p : Persistent (lawOfGraphs Z) (fun n => (Z n).labels D E) (profile D E X)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun n => (Z (φ n)).expectedBest D E X k) atTop (𝓝 0) := by
  let Y n := (Z n).errorSquare D E X k + (Z n).collisionRate (k+k)
  have m : Tendsto (fun n => (draws (Z n).color).mean (Y n)) atTop (𝓝 0) := by
    simp only [Y,map_add]
    simpa only [add_zero] using (small_error D E X k Z grow).add (mean_local Z grow (k+k))
  have u := inProb_of_mean_zero (X := Y) (P := lawOfGraphs Z)
    (fun n g => add_nonneg (sq_nonneg _) ((Z n).collision_nn _ g)) m
  obtain ⟨φ,g,z,h,t,q,v⟩ := p.small u
  unfold labels at v
  choose f _ e using v
  have a := t.congr' (.of_forall e)
  have b := tendsto_pi_nhds.mp a k
  have j : Tendsto (fun n => (Z (φ n)).collisionRate (k+k) (g n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q
      (fun _ => collision_nn _ _ _) (fun _ => le_add_of_nonneg_left (sq_nonneg _))
  have r : Tendsto (fun n => (Z (φ n)).errorSquare D E X k (g n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q
      (fun _ => sq_nonneg _) (fun _ => le_add_of_nonneg_right (collision_nn _ _ _))
  exact ⟨φ,h,optimize D E X k (Z ∘ φ) (grow.comp h)
    (X.compare_orders E (Z ∘ φ) g f k j b) r⟩

include grow in
theorem support_upgrade : SupportUpgrade D E Z := by
  intro X p k
  obtain ⟨φ,h,t⟩ := support_at D E X (k+1) Z grow p
  let F n := (Z (φ n)).nearSignal D E X (k+1)
  exact ⟨Z ∘ φ,F,grow.comp h,X.from_ball_measures E (Z ∘ φ) (k+1) F
    (profile_prob D E X (k+1) (Z ∘ φ) t)⟩

end Types.Parts
end GaussianWave

end
