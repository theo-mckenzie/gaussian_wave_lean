import GaussianWave.EdgeSeparation

/-! Cylinder extension of edge separation to the full two fields. -/
noncomputable section
namespace GaussianWave.Region
open MeasureTheory ProbabilityTheory Set Matrix Split
open scoped ENNReal Classical
variable {V : Type} {A B W : Set V} {K : V → V → ℝ}
    {μ ν : Measure (V → ℝ)}

def together (A B : Set V) (u : (A → ℝ) × (B → ℝ)) : (A ⊕ B) → ℝ := Sum.elim u.1 u.2

def apart (A B : Set V) (f : A ⊕ B → ℝ) := (f ∘ Sum.inl, f ∘ Sum.inr)

theorem together_meas (A B : Set V) : Measurable (together A B) := by
  apply measurable_pi_lambda
  rintro (i|j)
  · exact (measurable_pi_apply i).comp measurable_fst
  exact (measurable_pi_apply j).comp measurable_snd

theorem apart_meas (A B : Set V) : Measurable (apart A B) :=
  (measurable_restrictLabels Sum.inl).prodMk (measurable_restrictLabels Sum.inr)

theorem paired_ext {π π' : Measure ((A → ℝ) × (B → ℝ))} [IsFiniteMeasure π]
    (w : W.Finite) (a : W ⊆ A) (b : W ⊆ B)
    (t : ∀ (S T : Set V) (i : S ⊆ A) (j : T ⊆ B), S.Finite → T.Finite → W ⊆ S → W ⊆ T →
      π.map (Prod.map (trim i) (trim j)) = π'.map (Prod.map (trim i) (trim j))) :
    π = π' := by
  suffices h : π.map (together A B) = π'.map (together A B) by
    have e := congrArg (Measure.map (apart A B)) h
    rwa [Measure.map_map (apart_meas A B) (together_meas A B),
      Measure.map_map (apart_meas A B) (together_meas A B),
      show apart A B ∘ together A B = id from rfl,Measure.map_id,Measure.map_id] at e
  apply GaussianWave.law_ext
  intro n v
  let ids : A ⊕ B → V := Sum.elim Subtype.val Subtype.val
  let U := Set.range (ids ∘ v) ∪ W
  have f : U.Finite := (Set.finite_range _).union w
  have e := t (U ∩ A) (U ∩ B) inter_subset_right inter_subset_right
    (f.inter_of_left _) (f.inter_of_left _) (subset_inter subset_union_right a)
    (subset_inter subset_union_right b)
  let proj (p : (↥(U ∩ A) → ℝ) × (↥(U ∩ B) → ℝ)) (j : A ⊕ B) (h : ids j ∈ U) :=
    match j with
    | .inl i => p.1 ⟨i,h,i.property⟩
    | .inr i => p.2 ⟨i,h,i.property⟩
  have r (j : A ⊕ B) (c : ids j ∈ U) :
      Measurable (fun p => proj p j c) := by
    cases j
    · exact (measurable_pi_apply _).comp measurable_fst
    exact (measurable_pi_apply _).comp measurable_snd
  have z (i : Fin n) : ids (v i) ∈ U := Or.inl (mem_range_self (f := ids ∘ v) i)
  let extract := fun p i => proj p (v i) (z i)
  have m : Measurable extract := measurable_pi_lambda _ fun i => r _ (z i)
  have h := congrArg (Measure.map extract) e
  let q := Prod.map (trim (show U ∩ A ⊆ A from inter_subset_right))
    (trim (show U ∩ B ⊆ B from inter_subset_right))
  have d : Measurable q := (trim_meas _).prodMap (trim_meas _)
  have y : extract ∘ q = restrictLabels v ∘ together A B := by
    funext p i
    change proj (q p) (v i) (z i) = together A B p (v i)
    generalize z i = c
    generalize v i = j at *
    cases j <;> rfl
  rw [Measure.map_map m d,Measure.map_map m d,y] at h
  rw [Measure.map_map (measurable_restrictLabels _) (together_meas _ _),
    Measure.map_map (measurable_restrictLabels _) (together_meas _ _)]
  exact h

theorem separated_from_finite [Countable V] [IsProbabilityMeasure μ]
    (w : W.Finite) (a : W ⊆ A) (b : W ⊆ B)
    (h : ∀ (S T : Set V), S ⊆ A → T ⊆ B → S.Finite → T.Finite → W ⊆ S → W ⊆ T →
      Separated μ S T W) : Separated μ A B W := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) ((take_meas A).prodMk (take_meas B)).aemeasurable
  apply (joint_iff (take_meas A) (take_meas B) (take_meas W) (trim_meas a) rfl).mpr
  apply paired_ext w a b
  intro S T i j f g m n
  have z := (joint_iff (take_meas S) (take_meas T) (take_meas W) (trim_meas m) rfl).mp
    (h S T i j f g m n)
  have d := (trim_meas i).prodMap (trim_meas j)
  rw [Measure.map_map d ((take_meas _).prodMk (take_meas _)),
    Measure.map_map d (show Measurable (fun z : (V → ℝ) × (V → ℝ) =>
      (takeOn A z.1,takeOn B z.2)) from (((take_meas _).comp measurable_fst).prodMk
      ((take_meas _).comp measurable_snd)))]
  exact z

end GaussianWave.Region

end

/-! Edge conditional independence on the two whole fields. The common
observation is precisely the ordered-by-vertex pair of endpoints. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set Region MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u : V} {l : ℝ} {k j : ℕ}

variable {μ ν : Measure (V → ℝ)}

def TwoMarkov (μ : Measure (V → ℝ)) : Prop := ∀ ⦃x y⦄, D.graph.Adj x y →
  Separated μ (D.flank x y) (D.flank y x) (D.lens x y 0)

theorem finite_pieces [IsProbabilityMeasure μ]
    (p : ∀ ⦃x y⦄, D.graph.Adj x y → ∀ k,
      Separated μ (D.piece x y k) (D.piece y x k) (D.lens x y 0)) :
    D.TwoMarkov μ := by
  haveI := D.countable
  intro x y h
  apply separated_from_finite (D.lens_finite x y 0)
    ((D.shared h 0).trans inter_subset_left)
    (((D.flip_lens x y _).subset.trans (D.shared h.symm 0)).trans inter_subset_left)
  intro S T i j f g _ _
  let r := f.union g
  let k := r.toFinset.sup (D.depth x)
  have m : S ∪ T ⊆ D.ball x k := fun _ u =>
    Finset.le_sup (f := D.depth x) (r.mem_toFinset.mpr u)
  exact (p h k).mono (subset_inter i ((subset_union_left.trans m).trans subset_union_left))
    (subset_inter j ((subset_union_right.trans m).trans subset_union_right))

variable {K : V → V → ℝ} (r : D.Regresses K) [IsProbabilityMeasure ν]
    (G : GaussianRef ν K)
include r G

theorem markov_of_regression : D.TwoMarkov ν := by
  apply D.finite_pieces
  intro x y h k
  exact D.gaussian_cut r h (D.shared h k)
    ((D.flip_lens _ _ _).subset.trans (D.shared h.symm k))
    inter_subset_left inter_subset_left (D.piece_finite _ _ _) (D.piece_finite _ _ _) G

variable [IsProbabilityMeasure μ]
    (L : ∀ {S : Set V}, S.Finite → Region.Finite μ ν S)
include L

theorem cost_cuts : D.OnCuts (F μ ν) (· ≤ ·) := by
  intro x y a A U f g m n p q
  have e := supermodular G f g (D.predicts_flanks r a m n p q) (L (f.union g))
  rwa [D.shared_inter a m n p q] at e

theorem cost_sharp (z : D.TwoMarkov μ) : D.AllSharp (F μ ν) := by
  apply OnCuts.sharp
  intro x y a A U f g m n p q
  have e := D.shared_inter a m n p q
  have j := D.gaussian_cut r a m n p q f g G
  have u := (z a).mono p q
  rw [← e] at j u ⊢
  exact ((cut_iff (L (f.union g)) j).mpr u).symm

theorem markov_of_sharp (h : D.AllSharp (F μ ν)) : D.TwoMarkov μ := by
  apply D.finite_pieces
  intro x y a k
  have t := (h.decompose (D.cost_cuts r G L) k).2 a
  unfold branchCost at t
  have z := (D.markov_of_regression r G a).mono
    (show D.piece x y k ⊆ D.flank x y from inter_subset_left)
    (show D.piece y x k ⊆ D.flank y x from inter_subset_left)
  rw [← D.piece_inter a k k] at z ⊢
  apply (cut_iff (L ((D.piece_finite _ _ _).union (D.piece_finite _ _ _))) z).mp
  rw [D.piece_inter a,D.piece_union a]
  linarith

end GaussianWave.TypedTree

end

/-! Two conditionally independent processes with common stars agree.
No relative entropy assumption or Gaussian reference is needed here. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set Region MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u : V} {l : ℝ} {k j : ℕ}

variable {μ ν : Measure (V → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : D.TwoMarkov μ) (b : D.TwoMarkov ν)
    (e : ∀ x, law μ (D.ball x 1) = law ν (D.ball x 1))
include a b e

theorem sprout_eq (k : ℕ)
    (u : ∀ ⦃x y⦄, D.graph.Adj x y → law μ (D.piece x y k) = law ν (D.piece x y k))
    (x : V) (J) : law μ (D.sprout x k J) = law ν (D.sprout x k J) := by
  induction J using Finset.induction_on with
  | empty => rw [D.sprout_empty,e]
  | @insert i J h ih =>
    rw [D.sprout_insert]
    apply cut_unique ih (u (D.nbr_adj x i).symm)
    · rw [D.sprout_inter x k J i h]
      exact (a (D.nbr_adj x i)).mono (D.sprout_flank x k J i h) inter_subset_left
    rw [D.sprout_inter x k J i h]
    exact (b (D.nbr_adj x i)).mono (D.sprout_flank x k J i h) inter_subset_left

theorem piece_eq (k : ℕ) : ∀ ⦃x y⦄, D.graph.Adj x y →
    law μ (D.piece x y k) = law ν (D.piece x y k) := by
  induction k with
  | zero =>
    intro x y h
    rw [D.piece_zero h,← law_trim μ (D.star_shared h),e,law_trim]
  | succ k ih =>
    intro x y h
    obtain ⟨i,rfl⟩ := D.nbr_onto h
    rw [← D.sprout_erase]
    exact D.sprout_eq a b e k ih _ _

theorem markov_unique : μ = ν := by
  obtain ⟨x⟩ := D.tree.isConnected.nonempty
  apply GaussianWave.law_ext
  intro n v
  let k := Finset.univ.sup (fun i => D.depth x (v i))
  have t := D.sprout_eq a b e k (D.piece_eq a b e k) x Finset.univ
  rw [D.sprout_all] at t
  apply Region.congr_law t
  intro i
  exact (Finset.le_sup (f := fun i => D.depth x (v i)) (Finset.mem_univ i)).trans (Nat.le_succ k)

end GaussianWave.TypedTree

end

/-! Equality at every radius is equivalent to the two sides being
conditionally independent given the endpoints on every edge. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Region Filter Topology
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ}
namespace Process
variable (X : Process D) (E : Expanding B) (h : D.IsRegular l)

variable (Y : Process D) (H : X.LocalFinite Y)

include H in
theorem sharp_tree_iff :
    (∀ k, (X.levels Y E).Sharp k) ↔ D.AllSharp (F X.μ Y.μ) := by
  constructor
  · intro u
    constructor
    · intro x y a k
      obtain ⟨i,rfl⟩ := D.nbr_onto a
      simp_rw [X.edge_eq Y E H,X.vertex_eq Y E H,D.nbr_ty]
      exact sub_eq_zero.mp ((u k).2 _ _)
    intro x k
    simp_rw [X.vertex_eq Y E H,X.edge_eq Y E H]
    exact sub_eq_zero.mp ((u k).1 _)
  intro u k
  constructor
  · intro a
    obtain ⟨x,rfl⟩ := D.types_onto E a
    have q := u.fan x k
    simp_rw [X.vertex_eq Y E H,X.edge_eq Y E H] at q
    exact sub_eq_zero.mpr q
  intro a
  obtain ⟨x,rfl⟩ := D.types_onto E a
  intro i
  have q := u.pair (D.nbr_adj x i) k
  simp_rw [X.vertex_eq Y E H,X.edge_eq Y E H,D.nbr_ty] at q
  exact sub_eq_zero.mpr q

variable (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)

include E h N G in
theorem gaussian_markov : D.TwoMarkov Y.μ := by
  have v := Y.regular_ref E h N G
  simp only [WaveRef,one_mul] at v
  exact D.markov_of_regression (D.wave_regression _) v

include E h N G H in
theorem markov_equality :
    (∀ k, (X.levels Y E).value (k+1) = (X.levels Y E).value k) ↔ D.TwoMarkov X.μ := by
  have v := Y.regular_ref E h N G
  simp_rw [fun k => (X.levels Y E).sharp_iff (X.levels_nonneg Y E v H) k]
  rw [X.sharp_tree_iff E Y H]
  simp only [WaveRef,one_mul] at v
  exact ⟨D.markov_of_sharp (D.wave_regression _) v (fun f => X.finite_restriction Y H f),
    D.cost_sharp (D.wave_regression _) v (fun f => X.finite_restriction Y H f)⟩

theorem markov_unique (a : D.TwoMarkov X.μ) (b : D.TwoMarkov Y.μ)
    (e : X.SameStars Y) : X.μ = Y.μ :=
  D.markov_unique a b (X.one_ball_eq Y e)

include N G in
theorem local_of_intrinsic (M : X.SolutionL2 l) (f : ∀ k, X.IntrinsicFinite E h k) :
    X.LocalFinite Y := by
  intro x k
  obtain ⟨e,p,r⟩ := D.move_star (x := x) rfl (D.root_type E (D.ty x))
  have u : e x = D.root E (D.ty x) := r none
  let S := D.ball (D.root E (D.ty x)) (k+1)
  have t : S.Finite := D.ball_finite _ _
  have v := (X.intrinsic_finite_iff E h k).mp (f k) S t ⟨D.ty x,.inl rfl⟩
  letI := t.fintype
  haveI : IsGaussian (law Y.μ S) := Y.gaussian_restriction G _
  have b := ((h.chart E S t).finite_iff (region_second M.square S)
    (Y.region_moments E h N S) (X.supported_patch E h M (D.ball_patch E _ k) _)).mpr v
  refine (X.cost_preserved Y _ S e p ?_ b).1
  intro z
  simp [S,TypedTree.ball,← u,D.depth_map]

end Process
end GaussianWave

end

/-! The level comparison and its equality statement, with the
manuscript's sign convention for the difference of intrinsic entropies. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Region Filter Topology
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ}
namespace Process
variable (X : Process D) (E : Expanding B) (h : D.IsRegular l)

variable (Y : Process D) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
    (M : X.SolutionL2 l) (f : ∀ k, X.IntrinsicFinite E h k)

def difference (k : ℕ) := X.intrinsic E h k - Y.intrinsic E h k

include M N G f in
theorem intrinsic_cost (k : ℕ) : X.difference E h Y k = -(X.levels Y E).value k := by
  have c := X.local_of_intrinsic E h Y N G M f
  rw [difference,X.fixed_comparison E h (f k) Y N G zero_lt_one,
    X.entropy_at_height Y E h N G M c k zero_lt_one,neg_sub]

include M N G f in
theorem level_comparison :
    Antitone (X.difference E h Y) ∧
    ((∀ k, X.difference E h Y (k+1) = X.difference E h Y k) ↔ D.TwoMarkov X.μ) ∧
    (D.TwoMarkov X.μ → ∀ Z : Process D, D.TwoMarkov Z.μ → X.SameStars Z → X.μ = Z.μ) := by
  have c := X.local_of_intrinsic E h Y N G M f
  have p := X.intrinsic_cost E h Y N G M f
  refine ⟨?_,?_,fun a Z b => X.markov_unique Z a b⟩
  · intro i j u
    rw [p,p,neg_le_neg_iff]
    exact X.levels_increasing Y E (Y.regular_ref E h N G) c u
  simp_rw [p,neg_inj]
  exact X.markov_equality E h Y c N G

include M N G f in
theorem typical_levels (p : X.FreshTypical E) :
    ∀ k, 0 ≤ X.difference E h Y k ∧ X.difference E h Y k ≤ X.difference E h Y 0 :=
  fun k => ⟨sub_nonneg.mpr (X.intrinsic_lower E h (f k) p M Y N G),
    (X.level_comparison E h Y N G M f).1 (Nat.zero_le _)⟩

theorem fixed_markov {η : ℝ} (a : 0 < η)
    (K : Y.Eigen (D.imEntry l η)) (g : Y.Gaussian) : D.TwoMarkov Y.μ :=
  D.markov_of_regression (D.height_regression l a) ⟨fun _ _ => Y.gaussian_restriction g _,
    fun _ _ => Y.gaussian_covariance g K _⟩

end Process
end GaussianWave

end

/-! Typical solutions after smoothing have all intrinsic contrasts tied,
even without matching covariance or avoiding the branch exceptions. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Region Filter Topology
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ}
namespace Process
variable (X : Process D) (E : Expanding B) (h : D.IsRegular l)

open scoped ENNReal

theorem dilate_markov {c : ℝ} (a : c ≠ 0) (t : D.TwoMarkov X.μ) :
    D.TwoMarkov (X.dilate c).μ := by
  intro x y h f m
  let A := D.flank x y
  let B' := D.flank y x
  let W := D.lens x y 0
  obtain ⟨q,n,r⟩ := t h _ (m.comp (measurable_const_smul c))
  refine ⟨fun w => q (c⁻¹ • w),n.comp (measurable_const_smul _),?_⟩
  intro g b
  have p : Measurable (fun z : V → ℝ => g (takeOn A z) * f (takeOn B' z)) :=
    (b.comp (take_meas _)).mul (m.comp (take_meas _))
  have u : Measurable (fun z : V → ℝ => g (takeOn A z) * q (c⁻¹ • takeOn W z)) :=
    (b.comp (take_meas _)).mul (n.comp ((measurable_const_smul _).comp (take_meas _)))
  refine (lintegral_map p (measurable_const_smul c)).trans
    (Eq.trans ?_ (lintegral_map u (measurable_const_smul c)).symm)
  have v (z : V → ℝ) : takeOn W (c • z) = c • takeOn W z := rfl
  simp only [v,inv_smul_smul₀ a]
  exact r _ (b.comp (measurable_const_smul c))

variable (Y : Process D) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
    (M : X.SolutionL2 l) (p : X.FreshTypical E) {t : ℝ} (a : 0 < t)

include M N G a in
theorem finite_warm (k : ℕ) : (X.warm Y t).IntrinsicFinite E h k := by
  apply ((X.warm Y t).intrinsic_finite_iff E h k).mpr
  have m := X.heat_solution Y M (N.solution E h) t
  have v := X.warm_finite_solution Y E h N G M a
  exact fun S b _ => (X.warm Y t).finite_regions Y E h N G m v S b

include M N G a p in
theorem typical_markov :
    (X.warm Y t).FreshTypical E ∧
    (∀ k, (X.warm Y t).difference E h Y k = 0) ∧
    D.TwoMarkov (X.warm Y t).μ ∧ X.D₀ Y E (E.frames l) t = 0 := by
  let Z := X.warm Y t
  let F := E.frames l
  have v := (Types.Parts.smoothing D E X Y h G N p a).1
  have f := X.finite_warm E h Y N G M a
  have m := X.heat_solution Y M (N.solution E h) t
  have u := Z.typical_levels E h Y N G m f v
  have l := X.warm_finite_solution Y E h N G M a
  obtain ⟨b,c⟩ := (lemma_5_3 E h F M N G).2.2.1 t a
  have j : Z.difference E h Y 0 = X.D₀ Y E F t := by
    rw [Z.intrinsic_cost E h Y N G m f,
      Z.signed_initial_general Y E h N G F m l b,neg_sub]
    rfl
  have d (k : ℕ) : Z.difference E h Y k = 0 :=
    le_antisymm ((u k).2.trans (j.le.trans c)) (u k).1
  exact ⟨v,d,(Z.level_comparison E h Y N G m f).2.1.mp
    (fun k => (d (k+1)).trans (d k).symm),j.symm.trans (d 0)⟩

end Process
end GaussianWave

end

/-! The two process identification theorems via the entire equality
mechanism of the level comparison, at any positive warming time. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Region Filter Topology
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ}
namespace Process
variable (X : Process D) (E : Expanding B) (h : D.IsRegular l)

variable (Y : Process D) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)
    (p : X.FreshTypical E)

include h N G p

theorem typical_wave (M : X.Eigen (D.covariance l)) : X.μ = Y.μ := by
  let F := E.frames l
  have z := X.typical_markov E h Y N G (M.solution E h) p zero_lt_one
  have f := (X.warm Y 1).finite_of_local Y E h (warm_eigen E h M N zero_le_one) N G F
    (X.warm_finite_solution Y E h N G (M.solution E h) zero_lt_one)
  have e : X.D₀ Y E F 1 = 0 := z.2.2.2
  have s := (h.comparison E (X.warm Y 1) Y F (warm_eigen E h M N zero_le_one) N G f).2.mp
    (sub_eq_zero.mp e)
  exact X.remove_wave Y E h N G zero_le_one
    ((X.warm Y 1).markov_unique Y z.2.2.1 (Y.gaussian_markov E h N G) s)

/-- At time one, the same all-radii argument supplies both edge separation
and the plane factorizations. Neither conclusion needs an exceptional set. -/
theorem warm_structure (M : X.CenteredSolution l) :
    (X.warm Y 1).CenteredSolution l ∧ D.TwoMarkov (X.warm Y 1).μ ∧
    (X.warm Y 1).AllPlanes (h.2.data.boundary E) (E.frames l) := by
  obtain ⟨_, _, sep, gap⟩ := X.typical_markov E h Y N G M.toL2 p zero_lt_one
  exact ⟨X.heat_centered Y M (N.centered_solution E h) 1, sep,
    X.planes_at_max Y E h N G (E.frames l) M.toL2 zero_lt_one gap.ge⟩

/-- Once a common scale has been found on the warmed stars, edge separation
extends the agreement to the tree. Removing the noise recovers the original scale. -/
theorem typical_scale_of_stars (M : X.CenteredSolution l)
    (stars : (X.warm Y 1).CenteredSolution l →
      (X.warm Y 1).AllPlanes (h.2.data.boundary E) (E.frames l) →
      ∃ c : ℝ, 0 < c ∧ (X.warm Y 1).SameStars (Y.dilate c)) :
    X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ := by
  obtain ⟨v, sep, q⟩ := X.warm_structure E h Y N G p M
  obtain ⟨c, hc, same⟩ := stars v q
  have u := (X.warm Y 1).markov_unique (Y.dilate c) sep
    (Y.dilate_markov hc.ne' (Y.gaussian_markov E h N G)) same
  exact X.scale_identification Y E h N (Real.sqrt_nonneg _)
    (X.remove_scaled_wave Y E h N G zero_le_one u)

theorem typical_scaled (M : X.CenteredSolution l) (ne : l ∉ E.excluded) :
    X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ :=
  X.typical_scale_of_stars E h Y N G p M fun v =>
    (X.warm Y 1).scaled_stars Y E h v N G (E.frames l) ne

end Process
end GaussianWave

end
