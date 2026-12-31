import GaussianWave.CliqueExample

/-! A local automorphism can be chosen to fix the entire
incoming cone, including a specified distant root. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u r : V} {l : ℝ} {k j : ℕ}

theorem freeze_cone (e : D.graph ≃g D.graph) (t : D.Preserves e)
    (a : e x = x) (b : e y = y) :
    ∃ g : D.graph ≃g D.graph, D.Preserves g ∧
      (∀ v ∈ D.cone x y, g v = v) ∧ (∀ v ∉ D.cone x y, g v = e v) := by
  let S := D.cone x y
  have s (v : V) : e v ∈ S ↔ v ∈ S := by simpa [a,b,S] using D.cone_map e x y v
  have u (v : V) : e.symm v ∈ S ↔ v ∈ S := by simpa using (s (e.symm v)).symm
  let f (v : V) := if v ∈ S then v else e v
  let p (v : V) := if v ∈ S then v else e.symm v
  have h : Function.LeftInverse p f := by
    intro v
    by_cases r : v ∈ S <;> simp [f,p,r,s]
  have g : Function.RightInverse p f := by
    intro v
    by_cases r : v ∈ S <;> simp [f,p,r,u]
  have one {v w : V} (m : v ∈ S) (n : w ∉ S) :
      D.graph.Adj (f v) (f w) ↔ D.graph.Adj v w := by
    rw [show f v = v from if_pos m,show f w = e w from if_neg n]
    constructor
    · intro q
      have r : e w = x := by_contra fun k => n ((s w).mp (D.cone_extend q k m))
      have j : w = x := e.injective (r.trans a.symm)
      rwa [r,← j] at q
    intro q
    have r : w = x := by_contra fun k => n (D.cone_extend q k m)
    rwa [r,a,← r]
  have adj (v w : V) : D.graph.Adj (f v) (f w) ↔ D.graph.Adj v w := by
    by_cases m : v ∈ S
    · by_cases n : w ∈ S
      · simp [f,m,n]
      exact one m n
    by_cases n : w ∈ S
    · rw [adj_comm,one n m,adj_comm]
    simp only [f,if_neg m,if_neg n,e.map_rel_iff]
  let G : D.graph ≃g D.graph := ⟨⟨f,p,h,g⟩,fun {v w} => adj v w⟩
  refine ⟨G,fun v => ?_,fun _ m => if_pos m,fun _ m => if_neg m⟩
  change D.ty (f v) = _
  unfold f
  split
  · rfl
  exact t v

theorem swap_forward (a : D.graph.Adj x y) (b : D.graph.Adj x z)
    (h : D.ty y = D.ty z)
    (ay : D.depth y r = D.depth x r + 1) (az : D.depth z r = D.depth x r + 1) :
    ∃ e : D.graph ≃g D.graph, D.Preserves e ∧ e r = r ∧ e x = x ∧ e y = z := by
  let i : D.graph.neighborSet x := ⟨y,a⟩
  let j : D.graph.neighborSet x := ⟨z,b⟩
  have q (n : D.graph.neighborSet x) : D.ty (Equiv.swap i j n).val = D.ty n.val := by
    by_cases s : n = i
    · rw [s,Equiv.swap_apply_left]; exact h.symm
    by_cases u : n = j
    · rw [u,Equiv.swap_apply_right]; exact h
    rw [Equiv.swap_apply_of_ne_of_ne s u]
  obtain ⟨e,t,A,M⟩ := D.extend (x := x) ⟨x,rfl,Equiv.swap i j,q⟩
  change e x = x at A
  have p : e y = z := (M i).trans (congrArg Subtype.val (Equiv.swap_apply_left i j))
  by_cases k : x = r
  · subst r; exact ⟨e,t,A,A,p⟩
  obtain ⟨m,d⟩ := D.depth_first k
  have u : D.nbr x m ≠ y := by intro n; rw [n] at d; omega
  have v : D.nbr x m ≠ z := by intro n; rw [n] at d; omega
  have n := D.nbr_adj x m
  have c : e (D.nbr x m) = D.nbr x m := (M ⟨_,n⟩).trans
    (congrArg Subtype.val (Equiv.swap_apply_of_ne_of_ne
      (fun l => u (congrArg Subtype.val l)) (fun l => v (congrArg Subtype.val l))))
  have s : r ∈ D.cone x (D.nbr x m) := by
    intro r'
    have w := D.through r'
    rw [D.depth_adj n.symm] at w
    omega
  obtain ⟨g,t',f,m'⟩ := D.freeze_cone e t A c
  exact ⟨g,t',f _ s,(m' _ (D.cone_deleted _ _)).trans A,
    (m' _ (D.cone_neighbor n a u.symm)).trans p⟩

end GaussianWave.TypedTree

end

/-! In the regular and bipartite biregular cases the root stabilizer
is transitive at every depth, with types preserved. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u r : V} {l : ℝ} {k j : ℕ}

/-- All neighbors of any given vertex have a common type. -/
def Homogeneous : Prop :=
  ∀ x y z, D.graph.Adj x y → D.graph.Adj x z → D.ty y = D.ty z

variable (h : D.Homogeneous)
include h

theorem sphere_transitive (e : D.depth y r = D.depth z r) :
    ∃ f : D.graph ≃g D.graph, D.Preserves f ∧ f r = r ∧ f y = z := by
  generalize a : D.depth y r = n
  induction n generalizing y z with
  | zero =>
    have v := D.depth_zero.mp a
    have w := D.depth_zero.mp (e.symm.trans a)
    exact ⟨RelIso.refl _,fun _ => rfl,rfl,v.trans w.symm⟩
  | succ n ih =>
    obtain ⟨i,s⟩ := D.depth_first (x := y) (z := r) (by intro u; simp [u] at a)
    obtain ⟨j,t⟩ := D.depth_first (x := z) (z := r) (by intro u; simp [u] at e; omega)
    let u := D.nbr y i
    let v := D.nbr z j
    obtain ⟨f,m,q,p⟩ := ih (y := u) (z := v) (by unfold u v; omega) (by unfold u; omega)
    have b : D.graph.Adj v (f y) := p ▸ f.map_rel_iff.mpr (D.nbr_adj y i).symm
    have c : D.graph.Adj v z := (D.nbr_adj z j).symm
    have d : D.depth (f y) r = D.depth v r + 1 := by
      rw [← q,D.depth_map,q]
      exact e.trans t
    obtain ⟨g,w,k,_,o⟩ := D.swap_forward b c (h _ _ _ b c) d t
    exact ⟨f.trans g,fun x => (w (f x)).trans (m x), (congrArg g q).trans k,o⟩

omit h
theorem regular_homogeneous {B : Types Unit} (U : TypedTree B V) : U.Homogeneous :=
  fun _ _ _ _ _ => Subsingleton.elim _ _

theorem bipartite_homogeneous {B : Types Bool} (U : TypedTree B V) (b : Biregular.Data B) :
    U.Homogeneous := fun _ _ _ a c => (b.opposite a).trans (b.opposite c).symm

end GaussianWave.TypedTree

end

/-! A radial eigenfunction vanishing at its center vanishes
on the entire tree. -/
noncomputable section
namespace GaussianWave.TypedTree
open SimpleGraph SimpleGraph.Walk Set MeasureTheory
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) {x y z w v u r : V} {l : ℝ} {k j : ℕ}

theorem radial_zero (f : V → ℝ) (p : Pairing.Solution D f l)
    (a : f r = 0) (b : ∀ x y, D.depth x r = D.depth y r → f x = f y) (v : V) :
    f v = 0 := by
  generalize m : D.depth v r = k
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases u : v = r
    · rwa [u]
    obtain ⟨i,t⟩ := D.depth_first u
    let x := D.nbr v i
    have d : D.depth v r = D.depth x r + 1 := t
    have z : f x = 0 := ih _ (by omega) x rfl
    have e := p x
    rw [z,mul_zero] at e
    let S := Finset.univ.filter (fun j => D.depth (D.nbr x j) r = k)
    have o : S.Nonempty := by
      obtain ⟨j,q⟩ := D.nbr_onto (D.nbr_adj v i).symm
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change D.depth (D.nbr (D.nbr v i) j) r = k; rwa [q]⟩⟩
    have g : ∑ j ∈ S, f v = 0 := by
      rw [← e]
      refine (Finset.sum_congr rfl (fun j q => b _ _ (m.trans (Finset.mem_filter.mp q).2.symm))).trans ?_
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j w q
      have h : D.depth (D.nbr x j) r ≠ k := fun r' => q (Finset.mem_filter.mpr ⟨w,r'⟩)
      have := D.depth_step (D.nbr_adj x j) r
      exact ih _ (by omega) _ rfl
    rw [Finset.sum_const,nsmul_eq_mul] at g
    exact (mul_eq_zero.mp g).resolve_left (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr o).ne')

end GaussianWave.TypedTree

namespace GaussianWave.Process
open MeasureTheory
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} (X : Process D) {l : ℝ}

theorem kernel_map (e : D.graph ≃g D.graph) (p : D.Preserves e) (x y : V) :
    X.secondKernel (e x) (e y) = X.secondKernel x y := by
  unfold secondKernel
  conv_rhs =>
    rw [← X.invariant e p,integral_map (measurable_restrictLabels _).aemeasurable
      (show Measurable (fun z : V → ℝ => z x * z y) by fun_prop).aestronglyMeasurable]
  rfl

theorem radial (h : D.Homogeneous) (r x y : V) (a : D.depth x r = D.depth y r) :
    X.secondKernel r x = X.secondKernel r y := by
  obtain ⟨e,p,s,t⟩ := D.sphere_transitive h a
  exact (X.kernel_map e p r x).symm.trans (by rw [s,t])

theorem kernel_solution (m : X.SolutionL2 l) (r : V) :
    Pairing.Solution D (X.secondKernel r) l := by
  intro x
  unfold secondKernel
  rw [← integral_finset_sum Finset.univ (fun i _ => (show Integrable (fun z => z r * z (D.nbr x i)) X.μ from (m.square r).integrable_mul (m.square (D.nbr x i)))),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [m.equation] with z h
  simp only [← Finset.mul_sum,h,mul_left_comm]

theorem radial_identification (Y : Process D) (h : D.Homogeneous)
    (m : X.SolutionL2 l) (n : Y.SolutionL2 l)
    (d : ∀ r, X.secondKernel r r = Y.secondKernel r r) : X.secondKernel = Y.secondKernel := by
  ext r v
  apply sub_eq_zero.mp
  apply D.radial_zero (r := r) (l := l) (fun z => X.secondKernel r z - Y.secondKernel r z)
  · intro x
    rw [Finset.sum_sub_distrib,X.kernel_solution m r x,Y.kernel_solution n r x,mul_sub]
  · exact sub_eq_zero.mpr (d r)
  intro x y a
  rw [X.radial h r x y a,Y.radial h r x y a]

end GaussianWave.Process

end

/-! Exact empirical moments at all root types, including second
moments, and realization of finite eigenvectors as invariant solutions. -/
noncomputable section
namespace GaussianWave.Types.Parts
open Fintype Counting Config Filter Topology Matrix Config.Numbering Sampling MeasureTheory Region
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V) (E : Expanding B) {P : B.Parts} {g : Shuffle P.color}
    {f : P.Site → ℝ} {X : Process D} {l : ℝ}

theorem empirical_root_exact (a : P.empirical D E g f = profile D E X)
    (x : V) (w : ℝ → ℝ) (t : Measurable w) :
    (∫ z, w (z x) ∂X.μ) =
      (∑ v, w (f ⟨D.ty x,v⟩)) / (P.n (D.ty x):ℝ) := by
  let i := D.ty x
  let F := fun z : Vec (card (region D E 1 i)) => w (extractStar D E i z none)
  have u : Measurable F :=
    t.comp (measurable_pi_apply _)
  have q := congrArg (fun L : Profiles D E => ∫ z, F z ∂(L 1 i : Measure _)) a
  change (∫ z, F z ∂(uniformImage (P.fresh_total D E 1 i)
    (P.freshBall D E 1 i g f) : Measure _)) = (∫ z, F z ∂regionLaw X (region D E 1 i)) at q
  rw [uniform_integral,reg_eq,integral_map (measurable_restrictLabels _).aemeasurable
    u.aestronglyMeasurable,LawUniform_prod (P.root_pos _) (P.fresh_pos D E 1 i)] at q
  have e (v) (s) : F (P.freshBall D E 1 i g f (v,s)) = w (f ⟨i,v⟩) :=
    congrArg w (P.star_center D E i g f _)
  simp_rw [e] at q
  rw [Law.avg_const,Law.mean_uniform,card_fin] at q
  rw [q]
  have m : Measurable (fun z : Labels (B.deg i) => w (z none)) :=
    t.comp (measurable_pi_apply _)
  have h := congrArg (fun ν => ∫ z : Labels (B.deg i), w (z none) ∂ν)
    (X.same_star (x := x) rfl (D.root_type E i))
  dsimp only [Process.starLaw] at h
  rw [integral_map (measurable_restrictLabels _).aemeasurable m.aestronglyMeasurable,
    integral_map (measurable_restrictLabels _).aemeasurable m.aestronglyMeasurable] at h
  simpa [F,extractStar,orderOfSet,restrictLabels,embedStar,TypedTree.site] using h

theorem empirical_overall (a : P.empirical D E g f = profile D E X)
    (w : ℝ → ℝ) (t : Measurable w) :
    (∑ i, B.w i * ∫ z, w (z (D.root E i)) ∂X.μ) =
      P.roots.mean (fun v => w (f v)) := by
  rw [roots,Law.mean_uniform,P.sites,Fintype.sum_sigma,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have r := empirical_root_exact D E a (D.root E i) w t
  rw [D.root_type] at r
  rw [r]
  have p := B.positive i
  have b : (0:ℝ) < P.N := Nat.cast_pos.mpr P.size
  rw [P.ratio]
  field_simp

theorem empirical_solution (a : P.empirical D E g f = profile D E X)
    (q : P.matrix (P.draw g) *ᵥ f = l • f)
    (s : P.roots.mean (fun v => (f v)^2) = 1) :
    X.SolutionL2 l ∧ X.rootSecond E = 1 := by
  have z : P.meanError g f l = 0 := by
    simp [meanError,equationError,q,Law.avg_const]
  refine ⟨(approximate_mode_limit D E (Z := fun _ => P) (g := fun _ => g)
    (f := fun _ => f) (a := fun _ => l) (X := X)
    (by rw [← a]; exact tendsto_const_nhds)
    tendsto_const_nhds (by simp_rw [z]; exact tendsto_const_nhds) (fun _ => s.le)).1,
    (empirical_overall D E a (fun z => z^2) (by fun_prop)).trans s⟩

end GaussianWave.Types.Parts

end

/-! Every unit eigenvector at a regular energy in a regular graph
has exactly the wave's full second-moment kernel when read on the cover. -/
noncomputable section
namespace GaussianWave
open Types.Parts Counting Config Config.Numbering Superposition Matrix MeasureTheory
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
variable {V : Type} {B : Types Unit} (D : TypedTree B V) (E : Expanding B)
    {P : B.Parts} {g : Shuffle P.color} {l : ℝ}

theorem Process.one_type (X : Process D) (x : V) :
    X.secondKernel x x = X.rootSecond E := by
  have w : B.w default = 1 := by simpa only [Fintype.sum_unique] using B.normalized
  rw [Process.rootSecond,Fintype.sum_unique,w,one_mul]
  obtain ⟨e,t,q⟩ := D.move_star (x := x) (Subsingleton.elim _ default) (D.root_type E default)
  have u : e x = D.root E default := q none
  rw [← X.kernel_map e t x x,u]
  simp [Process.secondKernel,sq]

theorem Process.regular_covariances (X Y : Process D)
    (m : X.SolutionL2 l) (n : Y.SolutionL2 l)
    (d : X.rootSecond E = Y.rootSecond E) : X.secondKernel = Y.secondKernel :=
  X.radial_identification Y (TypedTree.regular_homogeneous D) m n
    (fun r => by rw [X.one_type D E,Y.one_type D E,d])

theorem Types.Parts.regular_realization {ψ : P.Site → ℝ} {Y : Process D}
    (r : D.IsRegular l) (w : Y.Eigen (D.covariance l))
    (u : length₂ ψ = 1) (q : P.matrix (P.draw g) *ᵥ ψ = l • ψ) :
    ∃ X : Process D, P.empirical D E g (P.amplify ψ) = profile D E X ∧
      X.SolutionL2 l ∧ X.rootSecond E = 1 ∧ X.secondKernel = (Y.unitWave E).secondKernel := by
  haveI := D.countable
  obtain ⟨X,a⟩ := invariant_realization (D := D) g (P.amplify ψ) E
  have h : P.matrix (P.draw g) *ᵥ P.amplify ψ = l • P.amplify ψ := by
    rw [amplify,mulVec_smul,q,smul_comm]
  have s : P.squareMean (P.amplify ψ) = 1 := by
    rw [P.squareMean_amplify,← length_square,u,one_pow]
  obtain ⟨m,v⟩ := empirical_solution D E a h s
  refine ⟨X,a,m,v,X.regular_covariances D E (Y.unitWave E) m ?_
    (v.trans (Y.unit_second E r w).symm)⟩
  exact Y.dilate_solution (w.solution E r) _

end GaussianWave

end

/-! For the lift of K4, equality of *all* second moments
coexists with a uniform lower bound on Gaussian approximation. -/
noncomputable section
namespace GaussianWave.Clique
open Types.Parts Counting Config Config.Numbering Superposition Matrix MeasureTheory
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
variable {V : Type} {B : Types Unit} (D : TypedTree B V) (E : Expanding B)
    {P : B.Parts} {g : Shuffle P.color} {c : P.Site → Fin 4}

variable (C : Cover P g c)
include C

theorem Cover.covariance_match :
    D.IsRegular (-1) ∧ ∃ X Y : Process D,
      P.empirical D E g (P.amplify (signal c)) = profile D E X ∧
      X.SolutionL2 (-1) ∧ X.rootSecond E = 1 ∧
      Y.Gaussian ∧ Y.Eigen (D.covariance (-1)) ∧
      (∀ v, (∫ z, z v ∂X.μ) = 0) ∧
      X.secondKernel = (Y.unitWave E).secondKernel ∧
      ∀ k, 1/12 ≤ Xi D E k (-1) (profile D E X) := by
  have r := C.regular D E
  obtain ⟨Y,⟨u,w⟩,_⟩ := r.unique_wave E
  obtain ⟨X,t,m,v,a⟩ := regular_realization D E r w C.normalized C.eigen
  refine ⟨r,X,Y,t,m,v,u,w,?_,a,fun k => t ▸ C.gap D E r k⟩
  have s := empirical_overall D E t (fun z => z) measurable_id
  have h : B.w default = 1 := by simpa only [Fintype.sum_unique] using B.normalized
  rw [Fintype.sum_unique,h,one_mul,C.empirical (fun z => z)] at s
  intro x
  rw [X.mean_typed E]
  rw [Subsingleton.elim (D.ty x) default]
  unfold Process.partMean
  rw [s]
  ring

end GaussianWave.Clique

end

/-! At nonzero energy the diagonal second moments on a bipartite
biregular tree are proportional to the two degrees. -/
noncomputable section
namespace GaussianWave.Biregular.Data
open Types.Parts Counting Config Config.Numbering Superposition Matrix MeasureTheory
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
variable {V : Type} {B : Types Bool} {D : TypedTree B V} (b : Data B)
    {P : B.Parts} {g : Shuffle P.color} {l : ℝ} {X Y : Process D}
    {x y z u v : V}

include b

theorem common_edge (X : Process D) (a : D.graph.Adj x y) (c : D.graph.Adj u v) :
    X.secondKernel x y = X.secondKernel u v := by
  by_cases s : D.ty u = D.ty x
  · have t : D.ty v = D.ty y := by rw [b.opposite c,b.opposite a,s]
    obtain ⟨e,q,j,k⟩ := D.move_edge a c s t
    exact (X.kernel_map e q x y).symm.trans (by rw [j,k])
  have l : D.ty v = D.ty x := by
    rw [b.opposite c]
    revert s
    cases D.ty u <;> cases D.ty x <;> decide
  have t : D.ty u = D.ty y := by rw [b.opposite c.symm,b.opposite a,l]
  obtain ⟨e,q,j,k⟩ := D.move_edge a c.symm l t
  refine (X.kernel_map e q x y).symm.trans ?_
  rw [j,k]
  unfold Process.secondKernel
  simp only [mul_comm]

theorem diagonal_edge (m : X.SolutionL2 l) (a : D.graph.Adj u v) (x : V) :
    l * X.secondKernel x x = B.deg (D.ty x) * X.secondKernel u v := by
  rw [← X.kernel_solution m x x]
  simp_rw [fun i => b.common_edge X (D.nbr_adj x i) a]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem type_sum (E : Expanding B) (m : X.SolutionL2 l) (a : D.graph.Adj u v) :
    l * X.rootSecond E =
      (∑ i, B.w i * B.deg i) * X.secondKernel u v := by
  rw [Process.rootSecond,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,mul_assoc]
  have t := b.diagonal_edge m a (D.root E i)
  rw [D.root_type] at t
  simpa only [Process.secondKernel,sq] using congrArg (B.w i * ·) t

theorem covariance_unique (E : Expanding B) (m : X.SolutionL2 l) (n : Y.SolutionL2 l)
    (r : l ≠ 0) (h : X.rootSecond E = Y.rootSecond E) : X.secondKernel = Y.secondKernel := by
  have p : 0 < ∑ i, B.w i * B.deg i := Finset.sum_pos (fun i _ => mul_pos (B.positive i)
    (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (E.min_degree i)))) Finset.univ_nonempty
  apply X.radial_identification Y (D.bipartite_homogeneous b) m n
  intro x
  let i : Fin (B.deg (D.ty x)) := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) (E.min_degree _)⟩
  have a := D.nbr_adj x i
  have s := b.type_sum E m a
  rw [h,b.type_sum E n a] at s
  apply mul_left_cancel₀ r
  rw [b.diagonal_edge m a,b.diagonal_edge n a,mul_left_cancel₀ p.ne' s]

end GaussianWave.Biregular.Data

end

/-! Mass is split equally between the two sides at every
nonzero energy, for arbitrary invariant solutions and exact finite modes. -/
noncomputable section
namespace GaussianWave.Biregular.Data
open Types.Parts Counting Config Config.Numbering Superposition Matrix MeasureTheory
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
variable {V : Type} {B : Types Bool} {D : TypedTree B V} (b : Data B)
    {P : B.Parts} {g : Shuffle P.color} {l : ℝ} {X Y : Process D}
    {x y z u v : V}

include b

theorem half_mass (E : Expanding B) (m : X.SolutionL2 l) (r : l ≠ 0) (x : V) :
    B.w (D.ty x) * X.secondKernel x x = X.rootSecond E / 2 := by
  have w := B.balance false true
  simp only [b.cross,Bool.not_true,Bool.not_false,Finset.filter_true,
    Finset.card_univ,Fintype.card_fin] at w
  let i : Fin (B.deg (D.ty x)) := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) (E.min_degree _)⟩
  have a := D.nbr_adj x i
  apply mul_left_cancel₀ r
  rw [mul_left_comm,b.diagonal_edge m a,← mul_div_assoc,b.type_sum E m a,Fintype.sum_bool]
  rw [← mul_assoc]
  cases D.ty x <;> rw [w] <;> ring

theorem exact_realization (E : Expanding B) {ψ : P.Site → ℝ}
    (r : l ∈ bulk B) (w : Y.Eigen (D.covariance l))
    (u : length₂ ψ = 1) (q : P.matrix (P.draw g) *ᵥ ψ = l • ψ) :
    ∃ X : Process D, P.empirical D E g (P.amplify ψ) = profile D E X ∧
      X.CenteredSolution l ∧ X.rootSecond E = 1 ∧ X.secondKernel = (Y.unitWave E).secondKernel ∧
      ∀ x, B.w (D.ty x) * X.secondKernel x x = 1/2 := by
  haveI := D.countable
  obtain ⟨X,a⟩ := invariant_realization (D := D) g (P.amplify ψ) E
  have h : P.matrix (P.draw g) *ᵥ P.amplify ψ = l • P.amplify ψ := by
    rw [amplify,mulVec_smul,q,smul_comm]
  have s : P.squareMean (P.amplify ψ) = 1 := by
    rw [P.squareMean_amplify,← length_square,u,one_pow]
  obtain ⟨m,v⟩ := empirical_solution D E a h s
  have t := b.regular D r
  refine ⟨X,a,X.center_off_mean E m (b.no_mean r),v,b.covariance_unique E m
    (Y.dilate_solution (w.solution E t) _) (b.nonzero r) (v.trans (Y.unit_second E t w).symm),?_⟩
  intro x
  rw [b.half_mass E m (b.nonzero r),v]

theorem finite_half (D : TypedTree B V) (E : Expanding B) {ψ : P.Site → ℝ}
    (r : l ≠ 0) (u : length₂ ψ = 1) (q : P.matrix (P.draw g) *ᵥ ψ = l • ψ) (i : Bool) :
    (∑ j, ψ ⟨i,j⟩ ^ 2) = 1/2 := by
  haveI := D.countable
  obtain ⟨X,a⟩ := invariant_realization (D := D) g (P.amplify ψ) E
  have h : P.matrix (P.draw g) *ᵥ P.amplify ψ = l • P.amplify ψ := by
    rw [amplify,mulVec_smul,q,smul_comm]
  have s : P.squareMean (P.amplify ψ) = 1 := by
    rw [P.squareMean_amplify,← length_square,u,one_pow]
  obtain ⟨m,v⟩ := empirical_solution D E a h s
  have z := b.half_mass E m r (D.root E i)
  have e := empirical_root_exact D E a (D.root E i) (fun z => z^2) (by fun_prop)
  rw [D.root_type] at e
  rw [D.root_type,v,Process.secondKernel] at z
  simp_rw [← sq,e,amplify,Pi.smul_apply,smul_eq_mul,mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),← Finset.mul_sum,P.ratio] at z
  have p := B.positive i
  have d : 0 < (P.N : ℝ) := Nat.cast_pos.mpr P.size
  field_simp at z
  linarith

end GaussianWave.Biregular.Data

end
