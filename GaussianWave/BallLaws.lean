import GaussianWave.MarkedNeighborhoods

/-!
# A compatible change of origin among equivalent neighbors

The incoming edge is prescribed. All other slots retain their
relative order after that edge is deleted.
-/

noncomputable section
namespace GaussianWave
open Fintype Config Counting Config.Numbering
open scoped Classical

namespace Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
theorem Relocate.trans {i j k a b c : B.Address}
    (p : Relocate i j a b) (q : Relocate j k b c) : Relocate i k a c := by
  rcases p with ⟨rfl,rfl⟩|⟨t,h,g⟩
  · exact Or.inl ⟨rfl,(q.unique (Or.inl ⟨rfl,rfl⟩))⟩
  exact Or.inr ⟨t,h,q.step g⟩

namespace Parts
variable {V : Type} {P : B.Parts} {D : TypedTree B V} {x y z : V}

def SortedAt (p : D.MatchAt x) (i : D.graph.neighborSet x) :=
  ∀ a : D.graph.neighborSet x, Relocate (addr i.property) (addr (p.perm i).property)
    (addr a.property) (addr (p.perm a).property)

theorem align_match (e : D.ty y = D.ty x)
    (u : D.graph.neighborSet x) (v : D.graph.neighborSet y)
    (h : D.ty v.val = D.ty u.val) :
    ∃ p : D.MatchAt x, p.image = y ∧ (p.perm u).val = v.val ∧ SortedAt p u := by
  let f : D.graph.neighborSet y ≃ B.Place (D.ty x) :=
    (home D y).trans (Equiv.subtypeEquiv (Equiv.refl _) (by intro; simp [e]))
  have q (j : D.graph.neighborSet y) : (f j).val = addr j.property := rfl
  have t : (home D x u).val.1 = (f v).val.1 :=
    (addr_type u.property).trans (h.symm.trans (addr_type v.property).symm)
  obtain ⟨m,w⟩ := relocate _ _ t
  let r := ((home D x).trans m).trans f.symm
  have b (a : D.graph.neighborSet x) : addr (r a).property = (m (home D x a)).val := by
    exact congrArg Subtype.val (f.apply_symm_apply (m (home D x a)))
  have g : r u = v := by
    have z := (w (home D x u)).unique (Or.inl ⟨rfl,rfl⟩)
    apply f.injective
    exact Subtype.ext ((q _).trans ((b _).trans z))
  have rty (a : D.graph.neighborSet x) : D.ty (r a).val = D.ty a.val := by
    rw [← addr_type (r a).property,b,← (w _).same t]
    exact addr_type _
  refine ⟨⟨y,e,r,rty⟩,rfl,congrArg Subtype.val g,?_⟩
  intro a
  change Relocate _ (addr (r u).property) _ (addr (r a).property)
  rw [g,b]
  exact w _

theorem align_across (a : D.graph.Adj x y) (X : D.MatchAt x) :
    ∃ Y, D.agrees a X Y ∧ SortedAt Y ⟨x,a.symm⟩ := by
  let v := X.perm ⟨y,a⟩
  have hv : D.graph.Adj X.image v.val := v.property
  obtain ⟨Y,b,c,d⟩ := align_match (x := y) (y := v.val) (X.types ⟨y,a⟩)
    ⟨x,a.symm⟩ ⟨X.image,hv.symm⟩ X.same
  exact ⟨Y,⟨b.symm,c⟩,d⟩

end Parts
end Types
end GaussianWave

end

/-!
# Order-compatible rooted automorphisms
-/

noncomputable section
namespace GaussianWave
open Fintype Config Counting Config.Numbering
open scoped Classical

namespace Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Parts
variable {V : Type} {P : B.Parts} {D : TypedTree B V} {x y z : V}

abbrev autoAdj (e : D.graph ≃g D.graph) (a : D.graph.Adj x y) :
    D.graph.Adj (e x) (e y) := e.map_rel_iff.mpr a

def AlignedAuto (e : D.graph ≃g D.graph) (a : D.graph.Adj x y) :=
  ∀ {z} (b : D.graph.Adj x z), Relocate (addr a) (addr (autoAdj e a))
    (addr b) (addr (autoAdj e b))

structure OrderedAuto (D : TypedTree B V) (r : V) where
  iso : D.graph ≃g D.graph
  same : D.Preserves iso
  fixed : iso r = r
  aligned : ∀ {x y} (a : D.graph.Adj x y),
    D.depth x r = D.depth y r + 1 → AlignedAuto iso a

theorem ordered_auto (a : D.graph.Adj x y) (b : D.graph.Adj x z)
    (t : D.ty z = D.ty y) :
    ∃ e : OrderedAuto D x, e.iso y = z ∧ AlignedAuto e.iso a := by
  obtain ⟨A,r,m,s⟩ := align_match (D := D) (x := x) (y := x) rfl
    ⟨y,a⟩ ⟨z,b⟩ t
  let step : ∀ {u v}, D.graph.Adj u v → D.MatchAt u → D.MatchAt v :=
    fun d X => (align_across d X).choose
  let p (u : V) := Tree.follow (X := D.MatchAt) step (D.path u x) A
  have base : p x = A := by unfold p; rw [D.path_self]; rfl
  have g {u v} (d : D.graph.Adj u v) (w : D.depth v x = D.depth u x + 1) :
      D.agrees d (p u) (p v) ∧ SortedAt (p v) ⟨u,d.symm⟩ := by
    have f : p v = step d (p u) := by unfold p; rw [D.depth_next d.symm w]; rfl
    rw [f]
    exact (align_across d (p u)).choose_spec
  have h {u v} (d : D.graph.Adj u v) : D.agrees d (p u) (p v) := by
    rcases D.path_step d (z := x) with e | e
    · exact (g d.symm (by unfold TypedTree.depth; rw [e]; rfl)).1.symm
    exact (g d (by unfold TypedTree.depth; rw [e]; rfl)).1
  let f (v : V) := (p v).image
  have val (v : V) (u : D.graph.neighborSet v) : ((p v).perm u).val = f u.val :=
    (h (show D.graph.Adj v u.val from u.property)).1
  have adj {v w : V} (hw : D.graph.Adj v w) : D.graph.Adj (f v) (f w) := by
    rw [← val v ⟨w, hw⟩]
    exact ((p v).perm ⟨w, hw⟩).property
  have lift (v w : V) (hw : D.graph.Adj (f v) w) : ∃ u, D.graph.Adj v u ∧ f u = w := by
    obtain ⟨u, hu⟩ := (p v).perm.surjective ⟨w, hw⟩
    exact ⟨u.val, u.property, (val v u).symm.trans (congrArg Subtype.val hu)⟩
  have inj {v w z : V} (hw : D.graph.Adj v w) (hz : D.graph.Adj v z) (he : f w = f z) :
      w = z := by
    have eq : (p v).perm ⟨w, hw⟩ = (p v).perm ⟨z, hz⟩ := Subtype.ext
      ((val v ⟨w,hw⟩).trans (he.trans (val v ⟨z,hz⟩).symm))
    exact congrArg Subtype.val ((p v).perm.injective eq)
  obtain ⟨e, he⟩ := Tree.auto_of_local D.tree f adj lift inj
  have q {v w} (d : D.graph.Adj v w) :
      addr (autoAdj e d) = addr ((p v).perm ⟨w,d⟩).property := by
    have aux {i j i' j'} (u : D.graph.Adj i j) (v : D.graph.Adj i' j')
        (u1 : i = i') (u2 : j = j') : addr u = addr v := by subst i; subst j; rfl
    exact aux _ _ (he v) ((he w).trans (val v ⟨w,d⟩).symm)
  have sort {v w} (d : D.graph.Adj v w) (hs : SortedAt (p v) ⟨w,d⟩) : AlignedAuto e d := by
    intro l dl
    rw [q,q]
    exact hs ⟨l,dl⟩
  refine ⟨⟨e,fun v => (congrArg D.ty (he v)).trans (p v).same,?_,?_⟩,?_,?_⟩
  · rw [he]; exact (congrArg TypedTree.MatchAt.image base).trans r
  · intro u v d hu
    exact @sort _ _ d (g d.symm hu).2
  · change e y = z
    rw [he,← val x ⟨y,a⟩,base]
    exact m
  · apply sort
    rw [base]
    exact s

end Parts
end Types
end GaussianWave

end

/-!
# Reordering a covering at its root
-/

noncomputable section
namespace GaussianWave
open Fintype Config Counting Config.Numbering
open scoped Classical

namespace Types
variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Parts
variable {V : Type} {P : B.Parts} {D : TypedTree B V} {x y z : V}
variable {r : V} {Q : Pairing P.Port}

def neighborPerm (e : D.graph ≃g D.graph) (x : V) :
    D.graph.neighborSet x ≃ D.graph.neighborSet (e x) :=
  Equiv.subtypeEquiv e.toEquiv (fun _ => e.map_rel_iff.symm)

namespace Cover
variable (L : P.Cover D Q) (e : OrderedAuto D r)

def rebase : P.Cover D Q where
  chart v := {
    atSite := L.map (e.iso v)
    typed := (e.same v).symm.trans (L.chart _).typed
    ports := (neighborPerm e.iso v).trans (L.chart _).ports
    port_type := fun i => ((L.chart _).port_type (neighborPerm e.iso v i)).trans (e.same i.val) }
  linked a := L.linked (autoAdj e.iso a)

theorem rebase_port (a : D.graph.Adj x y) : (L.rebase e).port a = L.port (autoAdj e.iso a) := rfl

theorem rebase_order (t : L.ForwardOrder r) : (L.rebase e).ForwardOrder r := by
  intro u v a h w b
  have g : D.depth (e.iso v) r = D.depth (e.iso u) r + 1 := by
    have m := D.depth_map e.iso v r
    have n := D.depth_map e.iso u r
    rw [e.fixed] at m n
    rw [m,n,h]
  exact (e.aligned a.symm h b).trans (t (autoAdj e.iso a) g (autoAdj e.iso b))

theorem root_order (t : (L.chart r).Aligned none)
    (a : D.graph.Adj r y) (h : AlignedAuto e.iso a) :
    ((L.rebase e).chart r).Aligned (some ⟨y,a⟩) := by
  have v : (L.chart (e.iso r)).Aligned none := by rw [e.fixed]; exact @t
  intro w b
  change Relocate _ (P.address (L.port (autoAdj e.iso a))) _
    (P.address (L.port (autoAdj e.iso b)))
  unfold port
  rw [v _,v _]
  exact h b

theorem root_addr (t : (L.chart r).Aligned none) (a : D.graph.Adj r y) :
    P.address ((L.rebase e).port a) = addr (autoAdj e.iso a) := by
  have v : (L.chart (e.iso r)).Aligned none := by rw [e.fixed]; exact @t
  exact v _

end Cover

end Parts
end Types
end GaussianWave

end

/-!
# Oriented rows as fixed transforms of the ordinary star sampler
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
variable (D : TypedTree B V) (E : Expanding B) (i : I) (j : Fin (B.deg i))

def requested (d : Fin (B.degTo i (B.dst i j))) : B.Address :=
  (B.dst i j,⟨d.val,d.isLt.trans_le (B.le_bound _ _)⟩)

theorem edge_auto (d : Fin (B.degTo i (B.dst i j))) :
    ∃ e : OrderedAuto D (D.root E i), AlignedAuto e.iso (direction D E i j) ∧
      addr (autoAdj e.iso (direction D E i j)) = requested i j d := by
  let r := D.root E i
  have t : B.Valid (D.ty r) (requested i j d) := by
    rw [show D.ty r = i from D.root_type E i]
    exact d.isLt
  let p : B.Place (D.ty r) := ⟨requested i j d,t⟩
  obtain ⟨z,hz⟩ := (home D r).surjective p
  have u : addr z.property = requested i j d := congrArg Subtype.val hz
  have m : D.ty z.val = B.dst i j :=
    (addr_type z.property).symm.trans (congrArg Prod.fst u)
  obtain ⟨e,h,a⟩ := ordered_auto (direction D E i j) z.property
    (m.trans (D.slot_type (D.root_type E i) j).symm)
  refine ⟨e,@a,?_⟩
  have aux {s w s' w'} (c : D.graph.Adj s w) (b : D.graph.Adj s' w')
      (e1 : s = s') (e2 : w = w') : addr c = addr b := by subst s; subst w; rfl
  exact (aux _ z.property e.fixed h).trans u

variable (P : B.Parts) (g : Shuffle P.color) (v : Fin (P.n i))
  (d : Fin (B.degTo i (B.dst i j)))

theorem port_ext {p q : P.Port} (u : p.1 = q.1) (w : P.address p = P.address q) : p = q := by
  have h := P.port_read p
  rw [u,w,P.port_read] at h
  exact (Option.some.inj h).symm

theorem edge_is_star (k : ℕ) :
    Set.EqOn ((P.edgeRows D E i j).site g (v,d))
      ((P.starRows D E i).site g v ∘ (edge_auto D E i j d).choose.iso)
      (D.lens (D.root E i) (D.site (D.root_type E i) (some j)) k) := by
  let e := (edge_auto D E i j d).choose
  let L := (P.star_lift D E i g v).choose
  have he := (edge_auto D E i j d).choose_spec
  obtain ⟨m,h,t⟩ := (P.star_lift D E i g v).choose_spec
  have q : (L.rebase e).port (direction D E i j) = (P.portsOf i _ (v,d)).val := by
    apply port_ext
    · change L.map (e.iso (D.root E i)) = ⟨i,v⟩
      rw [e.fixed]
      exact h
    exact (L.root_addr e @t _).trans he.2
  have a := (L.rebase e).read_edge (direction D E i j)
    (L.root_order e @t _ (fun {_} => he.1)) (L.rebase_order e m) id k
  rw [q,P.edge_read D E i j,fork_iff] at a
  exact a

end Parts
end Types
end GaussianWave

end

/-!
# Transforming the tests by an automorphism and a finite mixture
-/

noncomputable section
namespace GaussianWave
open Fintype Counting Config Config.Numbering Filter Topology Quant
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
open Sampling

open MeasureTheory

theorem LawUniform_prod {A J : Type} [Fintype A] [Fintype J]
    (a : 0 < card A) (b : 0 < card J) (p : 0 < card (A × J))
    (f : A × J → ℝ) : (Law.uniform p).mean f =
      (Law.uniform b).mean (fun j => (Law.uniform a).mean (fun i => f (i,j))) := by
  simp only [Law.mean_uniform,Fintype.sum_prod_type,← Finset.sum_div,card_prod,Nat.cast_mul]
  rw [Finset.sum_comm,div_mul_eq_div_div]

theorem Sampling.WeakRows.mixture {d : ℕ} {Ω R : ℕ → Type} {J : Type} [Fintype J]
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (R n)] {P : ∀ n, Law (Ω n)}
    {X : ∀ n, Ω n → R n × J → Vec d} {μ : Measure (Vec d)}
    (a : ∀ n, 0 < card (R n)) (b : 0 < card J) (p : ∀ n, 0 < card (R n × J))
    (w : ∀ j, WeakRows P (fun n => Law.uniform (a n))
      (fun n g i => X n g (i,j)) μ) :
    WeakRows P (fun n => Law.uniform (p n)) X μ := by
  intro F c h
  let A := ∫ x, F x ∂μ
  let U := Law.uniform b
  have v : InProb P (fun n g j =>
      (Law.uniform (a n)).mean (fun i => F (X n g (i,j)))) (fun _ : J => A) :=
    InProb.of_finite (fun j => w j F c h)
  have t := v.comp U.mean.continuous_of_finiteDimensional.continuousAt
  rw [U.avg_const] at t
  simp_rw [fun n g => LawUniform_prod (a n) b (p n) (fun ij => F (X n g ij))]
  exact t

namespace Types.Parts

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {P : B.Parts} {D : TypedTree B V} {x y : V} {C : ℝ}

variable {P' : ℕ → B.Parts} {f : ∀ n, Shuffle (P' n).color → (P' n).Site → ℝ}
    {T : ∀ n, Rows (P' n) D x C} {S : {S : Set V // S.Finite}}

theorem Spatial.view (X : Process D) (p : Spatial P' f X.μ T S)
    (e : D.graph ≃g D.graph) (h : D.Preserves e) {d : ℕ}
    (v : Fin d → V) (a : ∀ i, e (v i) ∈ S.val) :
    WeakRows (fun n => draws (P' n).color) (fun n => (T n).law)
      (fun n g j => f n g ∘ (T n).site g j ∘ e ∘ v)
      (X.μ.map (restrictLabels v)) := by
  letI := S.property.fintype
  let u (i : Fin d) := equivFin S.val ⟨e (v i),a i⟩
  have m : Continuous (restrictLabels u) := (takeCoords u).continuous
  have t := WeakRows.map p m
  have k : (regionLaw X S.val).map (restrictLabels u) = X.μ.map (restrictLabels v) := by
    rw [reg_eq,Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _)]
    calc
      _ = (X.μ.map (restrictLabels e)).map (restrictLabels v) := by
        rw [Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _)]
        congr 1
        funext z i
        simp [u,restrictLabels,orderOfSet]
      _ = _ := by rw [X.invariant e h]
  rw [← k]
  simpa only [u,restrictLabels,Function.comp_def,orderOfSet,Equiv.symm_apply_apply,
    regionLaw] using t

end Types.Parts
end GaussianWave

end

/-!
# Ball tests suffice for both identification theorems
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

variable (E : Expanding B) (X : Process D)
    {P' : ℕ → B.Parts} {f : ∀ n, Shuffle (P' n).color → (P' n).Site → ℝ}
    (k : ℕ) (i : I) (j : Fin (B.deg i))

theorem edge_of_star (w : Spatial P' f X.μ (fun n => (P' n).starRows D E i)
    ⟨_,D.ball_finite (D.root E i) (k+1)⟩) :
    Spatial P' f X.μ (fun n => (P' n).edgeRows D E i j)
      ⟨_,D.lens_finite (D.root E i) (D.site (D.root_type E i) (some j)) k⟩ := by
  let y := D.site (D.root_type E i) (some j)
  let x := D.root E i
  let S := D.lens x y k
  letI := (D.lens_finite x y k).fintype
  let M := Fin (B.degTo i (B.dst i j))
  have hm : 0 < card M := by
    unfold M
    rw [card_fin,← count_slot]
    exact card_pos_iff.mpr ⟨⟨j,rfl⟩⟩
  let v := orderOfSet S
  have vm (m) : v m ∈ S := ((equivFin S).symm m).property
  change WeakRows _ _ _ (regionLaw X S)
  rw [reg_eq]
  refine WeakRows.mixture (R := fun n => Fin ((P' n).n i))
    (X := fun n g t => f n g ∘ ((P' n).edgeRows D E i j).site g t ∘ v)
    (fun n => (P' n).root_pos i) hm (fun n => (P' n).port_pos i j) ?_
  intro d
  let e := (edge_auto D E i j d).choose
  have t (m) : e.iso (v m) ∈ D.ball x (k+1) := by
    change D.depth x (e.iso (v m)) ≤ k+1
    have u := D.depth_map e.iso x (v m)
    rw [e.fixed] at u
    rw [u]
    rcases vm m with a|a
    · exact Nat.le.step a
    exact D.ball_move (direction D E i j) k a
  have q := w.view X e.iso e.same v t
  have r (n) (g : Shuffle (P' n).color) (a : Fin ((P' n).n i)) :
      f n g ∘ ((P' n).edgeRows D E i j).site g (a,d) ∘ v =
      f n g ∘ ((P' n).starRows D E i).site g a ∘ e.iso ∘ v :=
    funext fun m => congrArg (f n g) (edge_is_star D E i j (P' n) g a d k (vm m))
  simp_rw [r]
  exact q

end Types.Parts

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {l : ℝ}

namespace Process
variable (X Y : Process D) (E : Expanding B) (h : D.IsRegular l)

open Types.Parts

def BallLimit : Prop :=
  ∀ k, ∃ (P : ℕ → B.Parts) (f : ∀ n, (P n).GraphSignal),
    Tendsto (fun n => ((P n).N : ℝ)) atTop atTop ∧
    ∀ i, Marked P f (fun n => (P n).starRows D E i) X.μ
      ⟨_,D.ball_finite (D.root E i) (k+1)⟩

theorem balls_numbered (p : X.BallLimit E) : X.Numbered E := by
  intro k
  obtain ⟨P,f,grow,s⟩ := p k
  have t (i) := marked_spatial P f (fun n => (P n).starRows D E i) X.μ grow
    (inv_pos.mpr (B.positive i)).le (fun n => (P n).star_local D E i k) (s i)
  exact ⟨P,fun n => (P n).signal (f n),grow,t,fun i j => edge_of_star E X k i j (t i)⟩

end Process

theorem identification_of_balls (D : TypedTree B V) (E : Expanding B) (h : D.IsRegular l) :
    ∃ Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧ (Y.unitWave E).rootSecond E = 1 ∧
      ∀ X : Process D, X.BallLimit E →
        (X.Eigen (D.covariance l) → X.μ = Y.μ) ∧
        (l ∉ E.excluded → X.CenteredSolution l →
          X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ) := by
  obtain ⟨Y,G,N,u,q⟩ := identification_of_numbered D E h
  exact ⟨Y,G,N,u,fun X p => q X (X.balls_numbered E p)⟩

end GaussianWave

end
