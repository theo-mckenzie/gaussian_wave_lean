import GaussianWave.StarHeating
import GaussianWave.EntropyGluing

/-!
# The relative entropy contrast on the typed tree

At level k take vertex balls of radius k+1 and edge unions of radius k.
The sign is cost of the vertex minus half the sum of edge costs.
-/

noncomputable section
namespace GaussianWave.Process
open Region MeasureTheory
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l c : ℝ} {C : Boundary B l} (X Y : Process D) (E : Expanding B)

def LocalFinite := ∀ x k, Region.Finite X.μ Y.μ (D.ball x (k+1))

theorem lens_finite (H : X.LocalFinite Y) {x y} (a : D.graph.Adj x y) (k : ℕ) :
    Region.Finite X.μ Y.μ (D.lens x y k) :=
  ((H x k).mono (Set.union_subset (D.ball_mono _ (Nat.le_succ k)) (D.ball_move a k))).1

def levels : Levels B where
  vertex k a := F X.μ Y.μ (D.ball (D.root E a) (k+1))
  edge k a i := F X.μ Y.μ (D.lens (D.root E a) (D.site (D.root_type E a) (some i)) k)

theorem vertex_eq (H : X.LocalFinite Y) (k : ℕ) (x : V) :
    F X.μ Y.μ (D.ball x (k+1)) = (X.levels Y E).vertex k (D.ty x) := by
  obtain ⟨e,p,r⟩ := D.move_star (x := x) rfl (D.root_type E (D.ty x))
  have u : e x = D.root E (D.ty x) := r none
  refine (X.cost_preserved Y _ _ e p ?_ (H _ k)).2
  intro z
  simp [TypedTree.ball,← u,D.depth_map]

theorem edge_eq (H : X.LocalFinite Y) (k : ℕ) (x : V) (i) :
    F X.μ Y.μ (D.lens x (D.nbr x i) k) = (X.levels Y E).edge k (D.ty x) i := by
  have t := D.root_type E (D.ty x)
  have a : D.graph.Adj (D.root E (D.ty x)) (D.site t (some i)) := (D.slots t i).property
  obtain ⟨e,p,u,v⟩ := D.move_edge (D.nbr_adj x i) a t ((D.slot_type t i).trans (D.nbr_ty x i).symm)
  refine (X.cost_preserved Y _ _ e p ?_ (X.lens_finite Y H a k)).2
  intro z
  simp only [TypedTree.lens,Set.mem_union,TypedTree.ball,Set.mem_setOf_eq]
  rw [← v,← u,D.depth_map,D.depth_map]

theorem levels_nonneg (G : WaveRef D C c Y.μ) (H : X.LocalFinite Y) :
    (X.levels Y E).Nonneg := by
  intro k
  constructor
  · intro a
    obtain ⟨x,rfl⟩ := D.types_onto E a
    have h := vertex_step G x k (H x (k+1))
    simp_rw [X.vertex_eq Y E H, X.edge_eq Y E H] at h
    exact sub_nonneg.mpr h
  · intro a
    obtain ⟨x,rfl⟩ := D.types_onto E a
    intro i
    have h := edge_step G (D.nbr_adj x i) k (X.lens_finite Y H (D.nbr_adj x i) (k+1))
    simp_rw [X.vertex_eq Y E H,X.edge_eq Y E H,D.nbr_ty] at h
    exact sub_nonneg.mpr h

theorem levels_increasing (G : WaveRef D C c Y.μ) (H : X.LocalFinite Y) :
    Monotone (X.levels Y E).value :=
  (X.levels Y E).increasing (X.levels_nonneg Y E G H)

end GaussianWave.Process

end

/-!
# Upgrading equality of stars to equality of the two processes

Star equality is used only at level zero. To identify a larger ball one
needs a bound on the contrast at that larger level. Unboundedly many
such bounds identify the full process.
-/

noncomputable section
namespace GaussianWave.Process
open Region MeasureTheory
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l c : ℝ} {C : Boundary B l} (X Y : Process D) (E : Expanding B)

theorem one_ball_eq (S : X.SameStars Y) (x : V) :
    law X.μ (D.ball x 1) = law Y.μ (D.ball x 1) := by
  refine Region.law_ext (v := D.site (x := x) rfl) ?_ (S x)
  intro z hz
  change D.depth x z ≤ 1 at hz
  rcases Nat.eq_zero_or_pos (D.depth x z) with h|h
  · exact ⟨none,D.depth_zero.mp h⟩
  obtain ⟨i,e⟩ := D.nbr_onto (D.depth_one.mp (Nat.le_antisymm hz h))
  exact ⟨some i,e⟩

theorem initial_cost (H : X.LocalFinite Y) (S : X.SameStars Y) :
    (∀ a, (X.levels Y E).vertex 0 a = 0) ∧ ∀ a i, (X.levels Y E).edge 0 a i = 0 := by
  have z := fun x => (H x 0).zero_iff.mpr (X.one_ball_eq Y S x)
  refine ⟨fun a => z (D.root E a),fun a i => ?_⟩
  have hx : D.graph.Adj (D.root E a) (D.site (D.root_type E a) (some i)) :=
    (D.slots (D.root_type E a) i).property
  have u := (H (D.root E a) 0).mono
    (Set.union_subset (D.ball_mono _ (Nat.le_succ 0)) (D.ball_move hx 0))
  exact le_antisymm (u.2.trans (z _).le) u.1.nonneg

theorem ball_eq_of_cost (G : WaveRef D C c Y.μ) (H : X.LocalFinite Y)
    (S : X.SameStars Y) {k : ℕ} (h : (X.levels Y E).value k ≤ 0) (x : V) :
    law X.μ (D.ball x (k+1)) = law Y.μ (D.ball x (k+1)) := by
  obtain ⟨v,e⟩ := X.initial_cost Y E H S
  have t := (X.levels Y E).zero_through (X.levels_nonneg Y E G H) v e h
  exact (H x k).zero_iff.mp ((X.vertex_eq Y E H k x).trans (t.1 _))

theorem law_eq_of_balls (H : ∀ n, ∃ k ≥ n,
    ∀ x, law X.μ (D.ball x (k+1)) = law Y.μ (D.ball x (k+1))) : X.μ = Y.μ := by
  obtain ⟨x⟩ := D.tree.isConnected.nonempty
  apply GaussianWave.law_ext
  intro n v
  let d := fun i => D.depth x (v i)
  obtain ⟨k,hk,h⟩ := H (Finset.univ.sup d)
  refine Region.congr_law (h x) ?_
  intro i
  exact (Finset.le_sup (f := d) (Finset.mem_univ i)).trans (hk.trans (Nat.le_succ k))

theorem all_radii (G : WaveRef D C c Y.μ) (H : X.LocalFinite Y)
    (S : X.SameStars Y) (h : ∀ n, ∃ k ≥ n, (X.levels Y E).value k ≤ 0) : X.μ = Y.μ := by
  apply X.law_eq_of_balls Y
  intro n
  obtain ⟨k,hk,p⟩ := h n
  exact ⟨k,hk,X.ball_eq_of_cost Y E G H S p⟩

end GaussianWave.Process

end

/-!
# Reversible changes of coordinates in relative entropy
-/

noncomputable section
namespace GaussianWave
open MeasureTheory Matrix

section Recovery
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem FiniteCost.recover (H : FiniteCost μ ν) {f : Ω → A} {g : A → Ω}
    (hf : Measurable f) (hg : Measurable g) (m : (μ.map f).map g = μ)
    (n : (ν.map f).map g = ν) : cost (μ.map f) (ν.map f) = cost μ ν := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hf.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) hf.aemeasurable
  obtain ⟨p,q⟩ := H.map hf
  have u := (p.map hg).2
  rw [m,n] at u
  exact le_antisymm q u

theorem FiniteCost.left_inverse (H : FiniteCost μ ν) {f : Ω → A} {g : A → Ω}
    (hf : Measurable f) (hg : Measurable g) (r : Function.LeftInverse g f) :
    cost (μ.map f) (ν.map f) = cost μ ν := by
  apply H.recover hf hg <;> rw [Measure.map_map hg hf,r.comp_eq_id,Measure.map_id]

end Recovery

theorem FiniteCost.matrix {n} {μ ν : Measure (Vec n)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (H : FiniteCost μ ν) {A : Cov n} (u : IsUnit A.det) :
    cost (μ.map A.mulVec) (ν.map A.mulVec) = cost μ ν := by
  apply H.left_inverse (continuous_applyMatrix _).measurable
    (continuous_applyMatrix A⁻¹).measurable
  intro x
  change A⁻¹ *ᵥ (A *ᵥ x) = x
  rw [mulVec_mulVec,nonsing_inv_mul _ u,one_mulVec]

namespace Region
variable {V ι : Type*} {μ ν : Measure (V → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem cost_enum {S : Set V} {v : ι → V} (H : Finite μ ν S)
    (sub : ∀ i, v i ∈ S) (onto : ∀ z ∈ S, ∃ i, v i = z) :
    F μ ν S = cost (μ.map (restrictLabels v)) (ν.map (restrictLabels v)) := by
  choose u hu using fun z : S => onto z z.property
  let f (i : ι) : S := ⟨v i,sub i⟩
  have g : Function.LeftInverse (restrictLabels u) (restrictLabels f) := by
    intro x
    funext i
    exact congrArg x (Subtype.ext (hu i))
  have t := (FiniteCost.left_inverse H (measurable_restrictLabels _) (measurable_restrictLabels _) g).symm
  rw [law,law,Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _),
    Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _)] at t
  exact t

end Region
end GaussianWave

end

/-!
# Relative entropy of stars and their edges

Use the inverse chart on the solution space, then the whitened projection
on each edge. The resulting difference is in the original frames.
-/

noncomputable section
namespace GaussianWave.RawFamily
open Matrix MeasureTheory
variable {T : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {l : ℝ} (P Q : RawFamily B) (C : Boundary B l) (F : Frames B l)

def costGap := contrast B (fun a => cost (P.μ a) (Q.μ a))
  (fun a i => cost (P.edge a i) (Q.edge a i))

theorem realized_cost (S : StarLaws (C.system F)) (M : ∀ a, Matched (S.μ a) 1)
    (H : ∀ a, FiniteEntropy (S.μ a)) :
    (realize C F S).costGap (wave C F) = (wave C F).delta F - (realize C F S).delta F := by
  let W := StarLaws.wave (C.system F)
  have n : ∀ a, Spherical (W.μ a) 1 := StarLaws.wave_spherical _
  have v (a) : cost ((realize C F S).μ a) ((realize C F W).μ a) =
      entropy (W.μ a) - entropy (S.μ a) := by
    obtain ⟨h,e⟩ := initial_cost (M a) (n a) (H a)
    exact (h.recover (continuous_applyMatrix _).measurable (continuous_applyMatrix _).measurable
      (whiten_realize C F S a) (whiten_realize C F W a)).trans e
  have u (a i) : cost ((realize C F S).edge a i) ((realize C F W).edge a i) =
      entropy (W.edgeLaw a i) - entropy (S.edgeLaw a i) := by
    let D := (C.system F).star a
    have p := D.coisometry i
    have m : Matched (S.edgeLaw a i) 1 := (M a).project p
    have q : Spherical (W.edgeLaw a i) 1 := (n a).project p
    obtain ⟨h,e⟩ := initial_cost m q (projected_entropy (M a) (n a) (H a) p)
    rw [realize_edge,realize_edge]
    exact (h.matrix (D.edge i).sqrt_unit).trans e
  rw [← neg_sub,realize_gap C F S (fun a => (M a).quadratic) H,neg_sub]
  unfold costGap wave
  unfold W at v u
  simp_rw [v,u,contrast_sub]
  rfl

theorem cost_difference (M : P.Eigen C) (H : P.FiniteStars F) :
    P.costGap (wave C F) = (wave C F).delta F - P.delta F := by
  let R := P.standardize C F M
  have h : ∀ a, FiniteEntropy (R.μ a) :=
    (finite_iff C F R).mp (by unfold R; rw [P.recover C F M]; exact H)
  have t := realized_cost C F R (P.matched C F M) h
  unfold R at t
  rwa [P.recover C F M] at t

end GaussianWave.RawFamily

end

/-!
# The first level of the comparison

The KL contrast at k=0 is exactly minus the entropy gap of Section 5
under the moment assumption. This checks the sign and the edge factor
in the passage from Appendix A to the full process.
-/

noncomputable section
namespace GaussianWave.Process
open Region MeasureTheory
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l c : ℝ} {C : Boundary B l} (X Y : Process D) (E : Expanding B)

theorem vertex_cost (H : X.LocalFinite Y) (a : T) :
    (X.levels Y E).vertex 0 a = cost ((X.stars E).μ a) ((Y.stars E).μ a) := by
  let x := D.root E a
  have h := D.root_type E a
  refine cost_enum (v := D.site h) (H x 0) ?_ ?_
  · intro i
    change D.depth x (D.site h i) ≤ 1
    cases i with
    | none => exact (D.depth_self x).le.trans (by decide)
    | some i => exact (D.depth_adj (D.slots h i).property).le
  · intro z hz
    change D.depth x z ≤ 1 at hz
    rcases Nat.eq_zero_or_pos (D.depth x z) with e|e
    · exact ⟨none,D.depth_zero.mp e⟩
    have r : D.graph.Adj x z := D.depth_one.mp (Nat.le_antisymm hz e)
    obtain ⟨i,hi⟩ := (D.slots h).surjective ⟨z,r⟩
    exact ⟨some i,congrArg Subtype.val hi⟩

theorem edge_law (a : T) (i : Fin (B.deg a)) :
    (X.stars E).edge a i =
      X.μ.map (restrictLabels ![D.root E a,D.site (D.root_type E a) (some i)]) := by
  change (X.μ.map (restrictLabels (D.site (D.root_type E a)))).map (toPair ∘ rawPair i) = _
  rw [Measure.map_map (toPair_measurable.comp (measurable_rawPair _)) (measurable_restrictLabels _)]
  congr 1
  funext z j
  fin_cases j <;> rfl

theorem edge_cost (H : X.LocalFinite Y) (a : T) (i) :
    (X.levels Y E).edge 0 a i = cost ((X.stars E).edge a i) ((Y.stars E).edge a i) := by
  rw [X.edge_law,Y.edge_law]
  have h : D.graph.Adj (D.root E a) (D.site (D.root_type E a) (some i)) :=
    (D.slots (D.root_type E a) i).property
  refine cost_enum (X.lens_finite Y H h 0) ?_ ?_
  · intro j
    fin_cases j <;> simp [TypedTree.lens,D.ball_zero]
  · intro z hz
    simp only [TypedTree.lens,D.ball_zero,Set.mem_union,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem first_cost (H : X.LocalFinite Y) :
    (X.levels Y E).value 0 = (X.stars E).costGap (Y.stars E) := by
  unfold Levels.value RawFamily.costGap
  exact congrArg₂ (contrast B) (funext (X.vertex_cost Y E H))
    (funext fun a => funext (X.edge_cost Y E H a))

variable (h : D.IsRegular l) (M : X.Eigen (D.covariance l))
    (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)

include N G in
theorem regular_ref :
    WaveRef D (h.2.data.boundary E) 1 Y.μ := by
  have u := Y.gaussian_ref N G (Y.square E (h.star_kernel E) N)
  have r : D.covariance l = D.kernel (h.2.data.boundary E) := h.2.data.kernel_eq E
  rw [r] at u
  simpa only [WaveRef,one_mul] using u

include h M N G in
theorem signed_first (F : Frames B l) (H : X.LocalFinite Y) (f : X.FiniteStars F) :
    (X.levels Y E).value 0 = Y.delta E F - X.delta E F := by
  rw [X.first_cost Y E H]
  unfold delta
  rw [Y.wave_stars E F (h.star_kernel E) N G]
  exact (X.stars E).cost_difference _ F (X.star_eigen E (h.star_kernel E) M)
    ((X.finite_iff E F).mp f)

include E h M N G in
theorem finite_of_local (F : Frames B l) (H : X.LocalFinite Y) : X.FiniteStars F := by
  let C := h.2.data.boundary E
  let P := X.stars E
  have m : P.Eigen C := X.star_eigen E (h.star_kernel E) M
  rw [X.finite_iff E F]
  change P.FiniteStars F
  rw [← P.recover C F m,RawFamily.finite_iff]
  intro a
  let x := D.root E a
  have hx := D.root_type E a
  have s (i) : D.site hx i ∈ D.ball x 1 := by
    change D.depth x (D.site hx i) ≤ 1
    cases i with
    | none => exact (D.depth_self x).le.trans (by decide)
    | some i => exact (D.depth_adj (D.slots hx i).property).le
  let u (i) : D.ball x 1 := ⟨D.site hx i, s i⟩
  have q := (FiniteCost.map (H x 0) (measurable_restrictLabels u)).1
  rw [law,law,Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _),
    Measure.map_map (measurable_restrictLabels _) (measurable_restrictLabels _)] at q
  change FiniteCost (P.μ a) ((Y.stars E).μ a) at q
  rw [Y.wave_stars E F (h.star_kernel E) N G,RawFamily.wave] at q
  have b := (q.map (continuous_applyMatrix ((C.data a).whiten (F a))).measurable).1
  change FiniteCost ((P.standardize C F m).μ a)
    (((RawFamily.realize C F (StarLaws.wave (C.system F))).μ a).map _) at b
  rw [RawFamily.whiten_realize] at b
  exact ((P.matched C F m a).cost_iff (StarLaws.wave_spherical _ a) zero_lt_one).mp b

include h M N G in
theorem identify (H : X.LocalFinite Y)
    (A : ∀ n, ∃ k ≥ n, (X.levels Y E).value k ≤ 0) : X.μ = Y.μ := by
  let F := E.frames l
  have f := X.finite_of_local Y E h M N G F H
  have g := Y.regular_ref E h N G
  obtain ⟨k,hk,p⟩ := A 0
  have q := (X.levels_increasing Y E g H hk).trans p
  rw [X.signed_first Y E h M N G F H f,sub_nonpos] at q
  obtain ⟨r,s⟩ := h.comparison E X Y F M N G f
  exact X.all_radii Y E g H (s.mp (le_antisymm r q)) A

end GaussianWave.Process

end

/-!
# Removing a single independent wave from an entire process

Only finite-dimensional characteristic functions are used. The covariance
of the Gaussian summand may be singular, including zero on a projection.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

variable {n : ℕ} {μ ν : Measure (Vec n)} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {t : ℝ}

theorem heat_mix (μ ν : Measure (Vec n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    (μ.prod ν).map (mixFields t) = scaleLaw (hotLaw μ ν t) (Real.sqrt (1+t))⁻¹ := by
  have e : hotLaw μ ν t = (μ.prod ν).map (fun p => p.1 + Real.sqrt t • p.2) := by
    have hm := Measure.map_prod_map μ ν measurable_id
      (show Measurable (fun x => Real.sqrt t • x) by fun_prop)
    rw [Measure.map_id] at hm
    rw [hotLaw, Measure.conv,hm,Measure.map_map measurable_add (by fun_prop)]
    rfl
  rw [scaleLaw,e,Measure.map_map (measurable_const_smul _) (by fun_prop)]
  rfl

theorem heat_remove (ht : 0 ≤ t) (g : ∀ v, ∃ r : ℝ≥0, ν.map (label v) = gaussianReal 0 r)
    (h : (μ.prod ν).map (mixFields t) = ν) : μ = ν := by
  let c := Real.sqrt (1+t)
  have hc : 0 < c := by unfold c; positivity
  rw [heat_mix,scaleLaw] at h
  have e : hotLaw μ ν t = ν.map (fun x => c • x) := by
    have a := congrArg (Measure.map (fun x => c • x)) h
    rw [Measure.map_map (measurable_const_smul _) (measurable_const_smul _)] at a
    have b : (fun x : Vec n => c • x) ∘ (fun y => c⁻¹ • y) = id := by
      funext x
      exact smul_inv_smul₀ hc.ne' x
    rw [b,Measure.map_id] at a
    exact a
  apply ext_labels
  intro v
  obtain ⟨r,hr⟩ := g v
  have q := congrArg (Measure.map (labelL v)) e
  rw [hotLaw_map, Measure.map_map (labelL v).measurable (measurable_const_smul _)] at q
  have z : labelL v ∘ (fun x => c • x) = (fun x : ℝ => c*x) ∘ labelL v := by
    funext x
    simp
  rw [z, ← Measure.map_map (by fun_prop) (labelL v).measurable] at q
  change hotLaw (μ.map (label v)) (ν.map (label v)) t =
    (ν.map (label v)).map (fun x : ℝ => c*x) at q
  rw [hr,hotLaw] at q
  simp only [smul_eq_mul,gaussianReal_map_const_mul,mul_zero] at q
  have p : μ.map (label v) ∗ gaussianReal 0 (scaledVar (Real.sqrt t) r) =
      ν.map (label v) ∗ gaussianReal 0 (scaledVar (Real.sqrt t) r) := by
    rw [hr,gaussianReal_conv_gaussianReal,zero_add]
    refine q.trans ?_
    congr 1
    apply NNReal.eq
    simp [scaledVar,c,Real.sq_sqrt ht,Real.sq_sqrt (show 0 ≤ 1+t by positivity)]
    ring
  apply Measure.ext_of_charFun
  funext s
  have w := congrArg (fun P : Measure ℝ => charFun P s) p
  dsimp only at w
  rw [charFun_conv,charFun_conv] at w
  exact mul_right_cancel₀ (char_gaussian_ne _ _) w

namespace Process
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l : ℝ} (X Y : Process D)

theorem remove_wave (E : Expanding B) (h : D.IsRegular l) (N : Y.Eigen (D.covariance l))
    (G : Y.Gaussian) (ht : 0 ≤ t) (q : (X.warm Y t).μ = Y.μ) : X.μ = Y.μ := by
  apply law_ext
  intro n v
  haveI := G v
  haveI := Measure.isProbabilityMeasure_map (μ := X.μ) (measurable_restrictLabels v).aemeasurable
  apply heat_remove ht (fun u => ⟨_,(Y.finite_cov E (h.star_kernel E) N v).gaussian_projection u⟩)
  rw [← X.restrict_mix Y v t]
  exact congrArg (Measure.map (restrictLabels v)) q

end Process
end GaussianWave

end

/-!
# Identification from the relative-entropy bounds after smoothing

This theorem isolates the input still needed from typicality. Neither
the original process nor its unheated marginals need a density.
-/

noncomputable section
namespace GaussianWave.Process
open Region MeasureTheory
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l c : ℝ} {C : Boundary B l} (X Y : Process D) (E : Expanding B)

variable (h : D.IsRegular l) (M : X.Eigen (D.covariance l))
    (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)

include h M N G in
theorem identify_after_heating {t : ℝ} (ht : 0 ≤ t) (H : (X.warm Y t).LocalFinite Y)
    (A : ∀ n, ∃ k ≥ n, ((X.warm Y t).levels Y E).value k ≤ 0) : X.μ = Y.μ :=
  X.remove_wave Y E h N G ht
    ((X.warm Y t).identify Y E h (warm_eigen E h M N ht) N G H A)

end GaussianWave.Process

end
