import GaussianWave.BoundarySampling
import GaussianWave.CoverCharts

/-!
# Empirical frequencies as sample averages over fixed-type roots
-/

noncomputable section
namespace GaussianWave
open Fintype Config Counting Config.Numbering
open scoped Classical

namespace Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Parts
variable {V : Type} {P : B.Parts} {D : TypedTree B V} {x y z : V}
open Sampling
attribute [local instance 2000] shFinite
variable {A C F R : Type} [Fintype A] [Fintype R]

theorem read_freq (c : A → C) (w : A → F) (b : C) (s : F) (h : 0 < card R)
    (e : R ≃ {i // c i = b}) :
    freq c w b s = (Law.uniform h).mean (fun r => bit (w (e r).val = s)) := by
  let g : {r // w (e r).val = s} ≃ {i // refineBy c w i = (b,s)} :=
    { toFun := fun r => ⟨(e r).val,Prod.ext (e r).property r.property⟩
      invFun := fun i => ⟨e.symm ⟨i,congrArg Prod.fst i.property⟩,by
        rw [Equiv.apply_symm_apply]
        exact congrArg Prod.snd i.property⟩
      left_inv := by intro r; apply Subtype.ext; exact e.symm_apply_apply _
      right_inv := by
        intro i
        apply Subtype.ext
        exact congrArg (fun t : {i // c i = b} => t.val)
          (e.apply_symm_apply ⟨i.val,congrArg Prod.fst i.property⟩) }
  have t : Counting.count c b = card R := same_card.trans (card_congr e).symm
  have u : Counting.count (refineBy c w) (b,s) = card {r // w (e r).val = s} :=
    same_card.trans (card_congr g).symm
  rw [freq,t,u,Law.mean_uniform,Fintype.card_subtype]
  simp only [bit,Finset.sum_boole]

variable (P : B.Parts)

def sitesOf (a : I) : Fin (P.n a) ≃ {v // P.ty v = a} where
  toFun j := ⟨⟨a,j⟩,rfl⟩
  invFun v := Fin.cast (congrArg P.n v.property) v.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨b,j⟩,e⟩
    change b = a at e
    subst b
    rfl

def portsOf (a b : I) : Fin (P.n a) × Fin (B.degTo a b) ≃ {i // P.color i = (a,b)} where
  toFun z := ⟨⟨⟨a,z.1⟩,b,z.2⟩,rfl⟩
  invFun z := (Fin.cast (congrArg (fun t => P.n t.1) z.property) z.val.1.2,
    Fin.cast (congrArg (fun t => B.degTo t.1 t.2) z.property) z.val.2.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨a',j⟩,b',k⟩,e⟩
    change (a',b') = (a,b) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl

theorem root_pos (a : I) : 0 < card (Fin (P.n a)) := by
  rw [card_fin]
  apply Nat.cast_pos (α := ℝ) |>.mp
  rw [P.ratio]
  exact mul_pos (Nat.cast_pos.mpr P.size) (B.positive a)

theorem port_pos (a : I) (j : Fin (B.deg a)) :
    0 < card (Fin (P.n a) × Fin (B.degTo a (B.dst a j))) := by
  rw [card_prod,card_fin (B.degTo _ _),← count_slot]
  exact Nat.mul_pos (P.root_pos a) (card_pos_iff.mpr ⟨⟨j,rfl⟩⟩)

theorem type_bound (a : I) (f : P.Site → ℝ) (h : ∀ i, 0 ≤ f i) :
    (Law.uniform (P.root_pos a)).mean (fun j => f ⟨a,j⟩) ≤
      (B.w a)⁻¹ * P.roots.mean f := by
  have t : (∑ j, f ⟨a,j⟩) ≤ ∑ i, f i := by
    rw [Fintype.sum_sigma]
    exact Finset.single_le_sum (f := fun b => ∑ j, f ⟨b,j⟩)
      (fun _ _ => Finset.sum_nonneg fun _ _ => h _) (Finset.mem_univ a)
  rw [roots,Law.mean_uniform,Law.mean_uniform,P.sites,card_fin,P.ratio,
    ← div_eq_inv_mul,← div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right t (mul_pos (Nat.cast_pos.mpr P.size) (B.positive a)).le

theorem half_bound (a : I) (j : Fin (B.deg a)) (f : P.Site → ℝ) (h : ∀ i, 0 ≤ f i) :
    (Law.uniform (P.port_pos a j)).mean (fun t => f ⟨a,t.1⟩) ≤
      (B.w a)⁻¹ * P.roots.mean f := by
  apply le_trans _ (P.type_bound a f h)
  have t := P.port_pos a j
  rw [card_prod] at t
  have p := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_mul_pos_left t)
  rw [Law.mean_uniform,Law.mean_uniform,Fintype.sum_prod_type,card_prod,Nat.cast_mul]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rw [mul_comm (card (Fin (P.n a)) : ℝ),mul_div_mul_left _ _ p.ne']

end Parts
end Types
end GaussianWave

end

/-!
# Canonical ordered rows for every star and every oriented type slot
-/

noncomputable section
namespace GaussianWave
open Fintype Config Counting Config.Numbering
open scoped Classical

namespace Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Parts
variable {V : Type} {P : B.Parts} {D : TypedTree B V} {x y z : V}
attribute [local instance 2000] shFinite
variable (P : B.Parts) (D : TypedTree B V) (E : Expanding B) (i : I)
    (j : Fin (B.deg i)) (g : Shuffle P.color)

def direction : D.graph.Adj (D.root E i) (D.site (D.root_type E i) (some j)) :=
  (D.slots (D.root_type E i) j).property

theorem star_lift (v : Fin (P.n i)) :
    ∃ L : P.Cover D (P.draw g), L.ForwardOrder (D.root E i) ∧
      L.map (D.root E i) = ⟨i,v⟩ ∧ (L.chart (D.root E i)).Aligned none := by
  obtain ⟨L,t,w⟩ := ordered_extension (P := P) (Q := P.draw g) (P.typed g)
    (P.chart D ⟨i,v⟩ (D.root_type E i))
  refine ⟨L,w,congrArg Chart.atSite t,?_⟩
  rw [t]
  exact chart_root _ _ _ _

theorem edge_lift (v : Fin (P.n i) × Fin (B.degTo i (B.dst i j))) :
    ∃ L : P.Cover D (P.draw g), L.ForwardOrder (D.root E i) ∧
      L.port (direction D E i j) = (P.portsOf i _ v).val ∧
      (L.chart (D.root E i)).Aligned (some (D.slots (D.root_type E i) j)) := by
  obtain ⟨X,e,k⟩ := chart_side P (direction D E i j)
    (P.portsOf i _ v).val (D.root_type E i) (D.slot_type (D.root_type E i) j).symm
  obtain ⟨L,t,w⟩ := ordered_extension (P := P) (Q := P.draw g) (P.typed g) X
  refine ⟨L,w,?_,?_⟩
  · unfold Cover.port
    rw [t,e]
  rw [t]
  exact @k

def starRows : Rows P D (D.root E i) (B.w i)⁻¹ where
  R := Fin (P.n i)
  law := Law.uniform (P.root_pos i)
  lift g v := (P.star_lift D E i g v).choose
  root g f h := by
    simp_rw [fun v => (P.star_lift D E i g v).choose_spec.2.1]
    exact P.type_bound i f h

def edgeRows : Rows P D (D.root E i) (B.w i)⁻¹ where
  R := Fin (P.n i) × Fin (B.degTo i (B.dst i j))
  law := Law.uniform (P.port_pos i j)
  lift g v := (P.edge_lift D E i j g v).choose
  root g f h := by
    have t (v) : (P.edge_lift D E i j g v).choose.map (D.root E i) = ⟨i,v.1⟩ :=
      congrArg Sigma.fst (P.edge_lift D E i j g v).choose_spec.2.1
    simp_rw [t]
    exact P.half_bound i j f h

variable {F : Type} (f : P.Site → F) (k : ℕ)

theorem star_read (v : Fin (P.n i)) :
    P.numbering.walk (P.draw g) f k (P.sitesOf i v).val =
      rooted (f ∘ (P.starRows D E i).site g v) k (none : Around D (D.root E i)) := by
  obtain ⟨u,d,h⟩ := (P.star_lift D E i g v).choose_spec
  change P.numbering.walk _ _ _ ⟨i,v⟩ = _
  rw [← d]
  exact Cover.read_star _ @h u f k

theorem edge_read (v : Fin (P.n i) × Fin (B.degTo i (B.dst i j))) :
    P.numbering.both k (P.numbering.walk (P.draw g) f (k+1)) (P.portsOf i _ v).val =
      fork (f ∘ (P.edgeRows D E i j).site g v) k (direction D E i j) := by
  obtain ⟨u,d,h⟩ := (P.edge_lift D E i j g v).choose_spec
  rw [← d]
  exact Cover.read_edge _ _ @h u f k

end Parts
end Types
end GaussianWave

end

/-!
# Injective encodings of the actual regional labels
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling MeasureTheory ProbabilityTheory Region
namespace Types.Parts
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}

variable (P' : ℕ → B.Parts)
    (f : ∀ n, Shuffle (P' n).color → (P' n).Site → ℝ)
    (μ : Measure (V → ℝ)) [IsProbabilityMeasure μ] (r : ℕ)
    {W : Type} [Fintype W]

def Spatial {x : V} {C : ℝ} (T : ∀ n, Rows (P' n) D x C)
    (S : {S : Set V // S.Finite}) :=
  letI := S.property.fintype
  WeakRows (fun n => draws (P' n).color) (fun n => (T n).law)
    (fun n g j => f n g ∘ (T n).site g j ∘ orderOfSet S.val)
    (Ambient.ordered (law μ S.val))

omit [IsProbabilityMeasure μ] [Fintype W] in
theorem spatial_reads (T : ∀ n, Rows (P' n) D x C) (h : 0 ≤ C)
    (S : {S : Set V // S.Finite}) (F : Statistic P' r W)
    (u : (V → Symbol (bits r)) → W)
    (v : ∀ a b, u a = u b ↔ Set.EqOn a b S.val)
    (read : ∀ n g y w, F n g y w = (T n).law.mean
      (fun j => bit (u (y ∘ (T n).site g j) = w)))
    (weak : Spatial P' f μ T S) :
    Reads P' f μ r D x S F := by
  letI := S.property.fintype
  let ext (z : Fin (card S.val) → Symbol (bits r)) (y : V) :=
    if h : y ∈ S.val then z (equivFin S.val ⟨y,h⟩) else 0
  have t (z) (i) : ext z (orderOfSet S.val i) = z i := by
    simp [ext,orderOfSet]
  refine ⟨C,h,T,u ∘ ext,?_,?_,weak⟩
  · intro z y p
    funext i
    have m := (v _ _).mp p (show orderOfSet S.val i ∈ S.val from
      ((equivFin S.val).symm i).property)
    rwa [t,t] at m
  intro n g y w
  rw [read]
  apply congrArg (T n).law.mean
  funext j
  have u' : u (y ∘ (T n).site g j) =
      u (ext (y ∘ (T n).site g j ∘ orderOfSet S.val)) := by
    apply (v _ _).mpr
    intro z a
    simp only [ext,dif_pos a,Function.comp_apply,orderOfSet,Equiv.symm_apply_apply]
  rw [u']
  rfl

variable (D : TypedTree B V) (E : Expanding B) (k : ℕ) (i : I) (j : Fin (B.deg i))

omit [IsProbabilityMeasure μ] in
theorem spatial_star (w : Spatial P' f μ (fun n => (P' n).starRows D E i)
    ⟨_,D.ball_finite (D.root E i) (k+1)⟩) :
    Reads P' f μ r D (D.root E i) ⟨_,D.ball_finite (D.root E i) (k+1)⟩ (starStat P' r k i) := by
  refine spatial_reads _ _ _ _ _ (inv_pos.mpr (B.positive i)).le _ _
    (fun z => rooted z (k+1) (none : Around D (D.root E i))) ?_ ?_ w
  · intro z y
    rw [rooted_iff]
    exact ⟨fun e _ p => e _ ⟨p,by simp⟩,fun e _ p => e p.1⟩
  intro n g y b
  rw [starStat,read_freq _ _ _ _ ((P' n).root_pos i) ((P' n).sitesOf i)]
  apply congrArg (Law.uniform ((P' n).root_pos i)).mean
  funext v
  rw [star_read _ D E]

omit [IsProbabilityMeasure μ] in
theorem spatial_edge (w : Spatial P' f μ (fun n => (P' n).edgeRows D E i j)
    ⟨_,D.lens_finite (D.root E i) (D.site (D.root_type E i) (some j)) k⟩) :
    Reads P' f μ r D (D.root E i) ⟨_,D.lens_finite (D.root E i)
      (D.site (D.root_type E i) (some j)) k⟩ (edgeStat P' r k (i,B.dst i j)) := by
  refine spatial_reads _ _ _ _ _ (inv_pos.mpr (B.positive i)).le _ _
    (fun z => fork z k (direction D E i j)) (fun _ _ => fork_iff _ _ _) ?_ w
  intro n g y b
  rw [edgeStat,read_freq _ _ _ _ ((P' n).port_pos i j) ((P' n).portsOf i _)]
  apply congrArg (Law.uniform ((P' n).port_pos i j)).mean
  funext v
  rw [edge_read _ D E]

end Types.Parts
end GaussianWave

end

/-!
# Identification from the concrete continuous tests on numbered pairings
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

def NumberedAt (k : ℕ) (P : ℕ → B.Parts)
    (f : ∀ n, Shuffle (P n).color → (P n).Site → ℝ) :=
    Tendsto (fun n => ((P n).N : ℝ)) atTop atTop ∧
    (∀ i, Spatial P f X.μ (fun n => (P n).starRows D E i)
      ⟨_,D.ball_finite (D.root E i) (k+1)⟩) ∧
    (∀ i j, Spatial P f X.μ (fun n => (P n).edgeRows D E i j)
      ⟨_,D.lens_finite (D.root E i) (D.site (D.root_type E i) (some j)) k⟩)

def Numbered := ∀ k, ∃ P f, X.NumberedAt E k P f

theorem numbered_ordered (p : X.Numbered E) : X.Ordered E := by
  intro k
  obtain ⟨P,f,grow,s,t⟩ := p k
  exact Eventually.of_forall fun r => ⟨P,f,grow,fun i => spatial_star _ _ _ _ _ _ _ _ (s i),
    fun i j => spatial_edge _ _ _ _ _ _ _ _ _ (t i j)⟩

end Process

theorem identification_of_numbered (D : TypedTree B V) (E : Expanding B) (h : D.IsRegular l) :
    ∃ Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧ (Y.unitWave E).rootSecond E = 1 ∧
      ∀ X : Process D, X.Numbered E →
        (X.Eigen (D.covariance l) → X.μ = Y.μ) ∧
        (l ∉ E.excluded → X.CenteredSolution l →
          X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ) := by
  obtain ⟨Y,G,N,u,q⟩ := identification_of_ordered D E h
  exact ⟨Y,G,N,u,fun X p => q X (X.numbered_ordered E p)⟩

end GaussianWave

end

/-!
# Local independence and variance for independent finite marks

Swapping two independent fields only on the first support decouples
two tests whose supports are disjoint.
-/

noncomputable section
namespace GaussianWave
open Filter Topology Counting Quant
open scoped Classical
open Fintype
namespace Counting.Law
variable {A : Type} [Fintype A] {B : A → Type} [∀ a, Fintype (B a)]
  {J : Type} [Fintype J]

theorem uniform_reindex (h : 0 < card J) (e : Equiv.Perm J) (f : J → ℝ) :
    (uniform h).mean (fun j => f (e j)) = (uniform h).mean f := by
  rw [mean_uniform,mean_uniform,Equiv.sum_comp]

theorem two_reindex (h : 0 < card J) (e : Equiv.Perm (J × J)) (f : J × J → ℝ) :
    (uniform h).two.mean (fun j => f (e j)) = (uniform h).two.mean f := by
  have t (f : J × J → ℝ) :
      (uniform h).two.mean f = (∑ j, f j) / card J / card J := by
    simp only [two_mean,mean_uniform,← Finset.sum_div,Fintype.sum_prod_type]
  rw [t,t,Equiv.sum_comp]

omit [Fintype A] [∀ a, Fintype (B a)] in
def switchOn (B : A → Type) (S : Set A) : Equiv.Perm ((∀ a, B a) × (∀ a, B a)) :=
  let f := fun z : (∀ a, B a) × (∀ a, B a) =>
    ((fun a => if a ∈ S then z.2 a else z.1 a),(fun a => if a ∈ S then z.1 a else z.2 a))
  have i : Function.Involutive f := by
    intro z
    apply Prod.ext <;> funext a <;> simp only [f] <;> split <;> rfl
  ⟨f,f,i,i⟩

def Uses (f : (∀ a, B a) → ℝ) (S : Set A) :=
  ∀ x y : ∀ a, B a, (∀ i ∈ S, x i = y i) → f x = f y

variable [DecidableEq A]

theorem independent_mean (h : 0 < card (∀ a, B a))
    {S T : Set A} {f g : (∀ a, B a) → ℝ}
    (u : Uses f S) (v : Uses g T) (e : Disjoint S T) :
    (uniform h).mean (fun z => f z * g z) = (uniform h).mean f * (uniform h).mean g := by
  let U := uniform h
  have a (z : (∀ a, B a) × (∀ a, B a)) :
      f ((switchOn B S z).2) * g ((switchOn B S z).2) = f z.1 * g z.2 := by
    rw [u _ z.1 (by intro i hi; simp [switchOn,hi]),
        v _ z.2 (by intro i hi; have t : i ∉ S := fun d => Set.disjoint_left.mp e d hi; simp [switchOn,t])]
  rw [U.mean_product]
  have q := two_reindex h (switchOn B S) (fun z => f z.2 * g z.2)
  simp only [a,two_mean,avg_const] at q
  rw [two_mean]
  exact q.symm

theorem mean_unit (U : Law J) {f : J → ℝ} (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    U.mean f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨U.mean_nonneg (fun i => (h i).1),
    (U.mono (fun i => (h i).2)).trans (U.avg_const _).le⟩

theorem local_variance (U : Law J) (h : 0 < card (∀ a, B a)) (S : J → Set A)
    (f : (∀ a, B a) → J → ℝ) (p : ∀ z i, f z i ∈ Set.Icc (0:ℝ) 1)
    (e : ∀ i, Uses (fun z => f z i) (S i)) :
    (uniform h).mean (fun z => (U.mean (f z) -
      (uniform h).mean (fun t => U.mean (f t)))^2) ≤
      U.two.prob (fun j => ¬Disjoint (S j.1) (S j.2)) := by
  let Q := uniform h
  let m i := Q.mean (fun z => f z i)
  let g i z := f z i - m i
  have b (i) : m i ∈ Set.Icc (0:ℝ) 1 := Q.mean_unit (fun z => p z i)
  have c (i) : Uses (g i) (S i) := fun x y u => congrArg (· - m i) (e i x y u)
  have r (i) : Q.mean (g i) = 0 := by unfold g; rw [mean_sub,avg_const]; exact sub_self _
  have t (z i) : |g i z| ≤ 1 := by
    have a := b i
    have d := p z i
    unfold g
    rw [abs_le]
    constructor <;> linarith [a.1,a.2,d.1,d.2]
  have s : Q.mean (fun t => U.mean (f t)) = U.mean m := Q.swap U (fun i t => f t i)
  rw [s,U.avg_defect Q f]
  apply U.two.mono
  intro j
  change Q.mean (fun z => g j.1 z * g j.2 z) ≤ _
  split
  · refine le_trans (Q.mono ?_) (Q.avg_const 1).le
    intro z
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_one₀ (t _ _) (abs_nonneg _) (t _ _))
  next d =>
    rw [independent_mean h (c _) (c _) (not_not.mp d),r,zero_mul]

end Counting.Law
end GaussianWave

end

/-!
# Uniform control of the chance of overlapping supports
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

namespace Rows
variable (T : Rows P D x C) (h : 0 ≤ C) (g : Shuffle P.color)

def supportSet (S : Set V) (j : T.R) := T.site g j '' S

include h in
theorem hit_point (y : V) (v : P.Site) :
    T.law.prob (fun j => T.site g j y = v) ≤ C * B.maxDegree ^ D.depth y x / P.N := by
  have u := T.spread h g y (fun i => if i = v then (1:ℝ) else 0)
    (by intro; dsimp; split <;> simp)
  rw [roots,Law.mean_uniform,sites,Finset.sum_ite_eq',if_pos (Finset.mem_univ v),
    ← mul_div_assoc,mul_one] at u
  refine le_trans (T.law.mono ?_) u
  intro j
  by_cases p : T.site g j y = v <;> simp [p]

include h in
theorem pair_hit (y z : V) :
    T.law.two.prob (fun p => T.site g p.1 y = T.site g p.2 z) ≤
      C * B.maxDegree ^ D.depth z x / P.N := by
  rw [Law.prob,Law.two_mean]
  refine le_trans (T.law.mono ?_) (T.law.avg_const _).le
  intro i
  refine le_trans (T.law.mono ?_) (T.hit_point h g z (T.site g i y))
  intro j
  by_cases p : T.site g i y = T.site g j z
  · simp [p]
  simp [p,Ne.symm p]

def overlapBound (D : TypedTree B V) (x : V) (C : ℝ) (S : Set V) [Fintype S] :=
  ∑ t : S × S, C * B.maxDegree ^ D.depth t.2.val x

include h in
theorem overlap (S : Set V) [Fintype S] :
    T.law.two.prob (fun p => ¬ Disjoint (T.supportSet g S p.1) (T.supportSet g S p.2)) ≤
      overlapBound D x C S / P.N := by
  rw [overlapBound,Finset.sum_div]
  apply le_trans _ (Finset.sum_le_sum (fun t _ => T.pair_hit h g t.1.val t.2.val))
  apply Law.union_bound
  intro p d
  obtain ⟨_,⟨i,hi,ei⟩,⟨j,hj,ej⟩⟩ := Set.not_disjoint_iff.mp d
  exact ⟨(⟨i,hi⟩,⟨j,hj⟩),ei.trans ej.symm⟩

end Rows
end Types.Parts
end GaussianWave

end

/-!
# Independent port permutations and the induced action on shuffles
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

abbrev OrderingAt (P : B.Parts) (v : P.Site) := ∀ i : I, Equiv.Perm (Fin (B.degTo v.1 i))
abbrev Orders (P : B.Parts) := ∀ v : P.Site, P.OrderingAt v

variable (P : B.Parts)

theorem orders_pos : 0 < card P.Orders :=
  card_pos_iff.mpr ⟨fun _ _ => Equiv.refl _⟩

def orders := Law.uniform P.orders_pos

def rotate (z : P.Orders) : Equiv.Perm P.Port :=
  Equiv.sigmaCongrRight (fun v => Equiv.sigmaCongrRight (z v))

def shuffleBy (z : P.Orders) : Equiv.Perm (Shuffle P.color) where
  toFun g := ⟨g.val.trans (P.rotate z),fun i => g.property i⟩
  invFun g := ⟨g.val.trans (P.rotate z).symm,fun i => g.property i⟩
  left_inv := fun _ => Subtype.ext (Equiv.ext fun _ => Equiv.symm_apply_apply (P.rotate z) _)
  right_inv := fun _ => Subtype.ext (Equiv.ext fun _ => Equiv.apply_symm_apply (P.rotate z) _)

theorem draw_rotated (g : Shuffle P.color) (z : P.Orders) (p : P.Port) :
    (P.draw (P.shuffleBy z g)).mate (P.rotate z p) = P.rotate z ((P.draw g).mate p) :=
  (P.draw g).shifted_apply (P.rotate z) p

theorem same_rotation (z t : P.Orders) (p : P.Port) (h : z p.1 = t p.1) :
    P.rotate z p = P.rotate t p := by
  change (⟨p.1,p.2.1,z p.1 p.2.1 p.2.2⟩ : P.Port) = ⟨p.1,p.2.1,t p.1 p.2.1 p.2.2⟩
  rw [h]

theorem same_mate (g : Shuffle P.color) (z t : P.Orders) (p : P.Port)
    (u : z p.1 = t p.1)
    (v : z ((P.draw g).mate p).1 = t ((P.draw g).mate p).1) :
    (P.draw (P.shuffleBy z g)).mate (P.rotate z p) =
      (P.draw (P.shuffleBy t g)).mate (P.rotate z p) := by
  rw [P.draw_rotated,P.same_rotation z t p u,P.draw_rotated,P.same_rotation z t _ v]

end Types.Parts
end GaussianWave

end

/-!
# The pulled-back coordinates depend only on the local orders

The same proof holds on neighborhoods with repeated vertices.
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
    (L : P.Cover D (P.draw g)) (s t : P.Orders)
    (agree : ∀ i ∈ L.map '' (D.ball r K), s i = t i)

include agree in
theorem ordered_walk (n : ℕ) (h : D.depth r x + n ≤ K) :
    P.numbering.walk (P.draw (P.shuffleBy s g)) id n (L.map x) =
      P.numbering.walk (P.draw (P.shuffleBy t g)) id n (L.map x) := by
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
      have u1 := agree _ ⟨x,by change D.depth r x ≤ K; omega,rfl⟩
      have u2 := agree _ ⟨i.val,by change D.depth r i.val ≤ K; omega,rfl⟩
      have eq : s ((P.draw g).mate (L.port i.property)).1 =
          t ((P.draw g).mate (L.port i.property)).1 := by rw [L.back]; exact u2
      simp only [Option.map_some]
      rw [show (L.chart x).port i.property = L.port i.property from rfl,
        ← P.same_mate g s t (L.port i.property) u1 eq,P.draw_rotated,L.back]
      exact congrArg some (congrArg (ArrayAt.cut _ _ n) (ih v))

end Types.Parts
end GaussianWave

end

/-!
# Locality of the two canonical regional samplers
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

variable (P : B.Parts) (D : TypedTree B V) (E : Expanding B) (i : I)
    (j : Fin (B.deg i)) (k : ℕ)

def Rows.LocalOrders {D : TypedTree B V} (T : Rows P D x C) (k : ℕ) (S : Set V) :=
  ∀ g j (s t : P.Orders), (∀ v ∈ T.supportSet g (D.ball x k) j, s v = t v) →
    Set.EqOn (T.site (P.shuffleBy s g) j) (T.site (P.shuffleBy t g) j) S

theorem star_local : (P.starRows D E i).LocalOrders P (k+1) (D.ball (D.root E i) (k+1)) := by
  intro g v s t e
  let L := (P.star_lift D E i g v).choose
  have a := ordered_walk L s t (r := D.root E i) (K := k+1) e (k+1)
    (x := D.root E i) (by simp)
  have r : L.map (D.root E i) = (P.sitesOf i v).val := (P.star_lift D E i g v).choose_spec.2.1
  rw [r,P.star_read D E i,P.star_read D E i,rooted_iff] at a
  exact fun _ p => a _ ⟨p,by simp⟩

theorem edge_local : (P.edgeRows D E i j).LocalOrders P (k+1)
    (D.lens (D.root E i) (D.site (D.root_type E i) (some j)) k) := by
  intro g v s t e
  let L := (P.edge_lift D E i j g v).choose
  have a := ordered_walk L s t (r := D.root E i) (K := k+1) e (k+1)
    (x := D.root E i) (by simp)
  let p := (P.portsOf i (B.dst i j) v).val
  have r : L.map (D.root E i) = P.numbering.owner p :=
    congrArg Sigma.fst (P.edge_lift D E i j g v).choose_spec.2.1
  rw [r] at a
  have h := congrArg (fun w => P.numbering.both k (fun _ => w) p) a
  change P.numbering.both k (P.numbering.walk (P.draw (P.shuffleBy s g)) id (k+1)) p =
    P.numbering.both k (P.numbering.walk (P.draw (P.shuffleBy t g)) id (k+1)) p at h
  unfold p at h
  rw [P.edge_read D E i j,P.edge_read D E i j,fork_iff] at h
  exact h

end Types.Parts
end GaussianWave

end

/-!
# Uniform concentration over local port orders, conditional on the graph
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

variable (P : B.Parts)

theorem matrix_rotation (g : Shuffle P.color) (s : P.Orders) :
    P.matrix (P.draw (P.shuffleBy s g)) = P.matrix (P.draw g) := by
  ext i j
  rw [matrix_entry,matrix_entry,← Equiv.sum_comp (P.rotate s) (fun p =>
    if p.1 = i ∧ ((P.draw (P.shuffleBy s g)).mate p).1 = j then (1:ℝ) else 0)]
  simp_rw [P.draw_rotated]
  rfl

theorem order_average (f : Shuffle P.color → ℝ) :
    (draws P.color).mean (fun g => P.orders.mean (fun s => f (P.shuffleBy s g))) =
      (draws P.color).mean f := by
  rw [Law.swap _ _ (fun s g => f (P.shuffleBy s g))]
  simp only [draws,Law.uniform_reindex,Law.avg_const]

abbrev GraphSignal (P : B.Parts) :=
  Matrix P.Site P.Site ℝ → P.Site → ℝ

def signal (f : P.GraphSignal) (g : Shuffle P.color) := f (P.matrix (P.draw g))

namespace Rows
variable {P} (T : Rows P D x C)

def test (f : P.GraphSignal) (u : (V → ℝ) → ℝ) (g : Shuffle P.color) (i : T.R) :=
  u (P.signal f g ∘ T.site g i)

def value (f : P.GraphSignal) (u : (V → ℝ) → ℝ) (g : Shuffle P.color) :=
  T.law.mean (T.test f u g)

def averaged (f : P.GraphSignal) (u : (V → ℝ) → ℝ) (g : Shuffle P.color) :=
  P.orders.mean (fun s => T.value f u (P.shuffleBy s g))

theorem variance (f : P.GraphSignal) {u : (V → ℝ) → ℝ} (q : ∀ v, u v ∈ Set.Icc (0:ℝ) 1)
    (h : 0 ≤ C) {k : ℕ} {S : Set V}
    (e : ∀ v w, Set.EqOn v w S → u v = u w) (t : T.LocalOrders P k S)
    (g : Shuffle P.color) [Fintype (D.ball x k)] :
    P.orders.mean (fun s => (T.value f u (P.shuffleBy s g) - T.averaged f u g)^2) ≤
      overlapBound D x C (D.ball x k) / P.N := by
  apply le_trans _ (T.overlap h g (D.ball x k))
  refine T.law.local_variance (B := P.OrderingAt) P.orders_pos (T.supportSet g (D.ball x k))
    (fun z => T.test f u (P.shuffleBy z g)) (fun _ _ => q _) ?_
  intro i z y a
  unfold test signal
  simp only [matrix_rotation]
  apply e
  intro v hv
  exact congrArg _ (t g i z y a hv)

end Rows
end Types.Parts
end GaussianWave

end

/-!
# Passing from averaged tests to one local numbering of the graph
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

open MeasureTheory Region

variable (P' : ℕ → B.Parts) (f : ∀ n, (P' n).GraphSignal)
    (T : ∀ n, Rows (P' n) D x C) (μ : Measure (V → ℝ))

def Marked (S : {S : Set V // S.Finite}) :=
  letI := S.property.fintype
  ∀ u : Vec (card S.val) → ℝ, Continuous u → (∀ v, u v ∈ Set.Icc (0:ℝ) 1) →
  InProb (fun n => draws (P' n).color)
    (fun n => (T n).averaged (f n) (fun y => u (y ∘ orderOfSet S.val)))
    (∫ v, u v ∂Ambient.ordered (law μ S.val))

theorem remove_orders {Z : ∀ n, Shuffle (P' n).color → ℝ} {w : ℝ}
    (u : InProb (fun n => (draws (P' n).color).joint (fun _ => (P' n).orders))
      (fun n p => Z n ((P' n).shuffleBy p.2 p.1)) w) :
    InProb (fun n => draws (P' n).color) Z w := by
  intro A a
  have h := u A a
  simp only [Law.prob,Law.joint_mean] at h ⊢
  apply h.congr'
  filter_upwards with n
  exact (P' n).order_average (fun g => bit (Z n g ∉ A))

theorem order_concentration (grow : Tendsto (fun n => ((P' n).N : ℝ)) atTop atTop)
    (h : 0 ≤ C) {k : ℕ} {S : Set V}
    (t : ∀ n, (T n).LocalOrders (P' n) k S) {u : (V → ℝ) → ℝ}
    (q : ∀ v, u v ∈ Set.Icc (0:ℝ) 1) (e : ∀ v w, Set.EqOn v w S → u v = u w)
    {z : ℝ} (p : InProb (fun n => draws (P' n).color)
      (fun n => (T n).averaged (f n) u) z) :
    InProb (fun n => draws (P' n).color) (fun n => (T n).value (f n) u) z := by
  letI := (D.ball_finite x k).fintype
  have w := (tendsto_const_nhds (x := Rows.overlapBound D x C (D.ball x k))).div_atTop grow
  apply remove_orders P'
  refine combine_sq (Q := fun n _ => (P' n).orders)
    (X := fun n g s => (T n).value (f n) u ((P' n).shuffleBy s g)) ?_ p ?_
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w
    · exact fun n => Law.mean_nonneg _ (fun _ => Law.mean_nonneg _ (fun _ => sq_nonneg _))
    intro n
    exact (Law.mono _ (fun g => (T n).variance (f n) q h e (t n) g)).trans
      ((draws (P' n).color).avg_const _).le
  exact fun _ _ => Law.mean_unit _ (fun _ => Law.mean_unit _ (fun _ => q _))

theorem marked_spatial (grow : Tendsto (fun n => ((P' n).N : ℝ)) atTop atTop)
    (h : 0 ≤ C) {k : ℕ} {S : {S : Set V // S.Finite}}
    (t : ∀ n, (T n).LocalOrders (P' n) k S.val) (p : Marked P' f T μ S) :
    Spatial P' (fun n => (P' n).signal (f n)) μ T S := by
  letI := S.property.fintype
  intro F c b
  exact order_concentration P' f T grow h t (u := fun y => F (y ∘ orderOfSet S.val))
    (fun _ => b _) (fun y z e => congrArg F (funext fun i => e ((equivFin S.val).symm i).property))
    (p F c b)

end Types.Parts
end GaussianWave

end

/-!
# Identification from the averages over independent port orders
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

def MarkedAt (k : ℕ) (P : ℕ → B.Parts)
    (f : ∀ n, (P n).GraphSignal) :=
    Tendsto (fun n => ((P n).N : ℝ)) atTop atTop ∧
    (∀ i, Marked P f (fun n => (P n).starRows D E i) X.μ
      ⟨_,D.ball_finite (D.root E i) (k+1)⟩) ∧
    (∀ i j, Marked P f (fun n => (P n).edgeRows D E i j) X.μ
      ⟨_,D.lens_finite (D.root E i) (D.site (D.root_type E i) (some j)) k⟩)

def MarkedLimit := ∀ k, ∃ P f, X.MarkedAt E k P f

theorem marked_numbered (p : X.MarkedLimit E) : X.Numbered E := by
  intro k
  obtain ⟨P,f,grow,s,t⟩ := p k
  refine ⟨P,fun n => (P n).signal (f n),grow,?_,?_⟩
  · intro i
    exact marked_spatial P f (fun n => (P n).starRows D E i) X.μ grow
      (inv_pos.mpr (B.positive i)).le (fun n => (P n).star_local D E i k) (s i)
  intro i j
  exact marked_spatial P f (fun n => (P n).edgeRows D E i j) X.μ grow
    (inv_pos.mpr (B.positive i)).le (fun n => (P n).edge_local D E i j k) (t i j)

end Process

theorem identification_of_marked (D : TypedTree B V) (E : Expanding B) (h : D.IsRegular l) :
    ∃ Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧ (Y.unitWave E).rootSecond E = 1 ∧
      ∀ X : Process D, X.MarkedLimit E →
        (X.Eigen (D.covariance l) → X.μ = Y.μ) ∧
        (l ∉ E.excluded → X.CenteredSolution l →
          X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ) := by
  obtain ⟨Y,G,N,u,q⟩ := identification_of_numbered D E h
  exact ⟨Y,G,N,u,fun X p => q X (X.marked_numbered E p)⟩

end GaussianWave

end
