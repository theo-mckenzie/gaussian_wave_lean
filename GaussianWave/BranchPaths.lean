import GaussianWave.GaussianStars
import GaussianWave.IndependentProcesses

/-! The normalization in Section 5 is by the standard deviations of
the actual endpoint variables. First normalize two regressions given on
arbitrary positive multiples of those variables. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {X Y N M : Ω → ℝ} {U V : Ω' → ℝ}
  {ρ s t : ℝ} {b c : ℝ≥0}

def pairCorrelation (μ : Measure Ω) (X Y : Ω → ℝ) :=
  ∫ w, standardized μ X w * standardized μ Y w ∂μ

def ReverseRegressions (μ : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  let U := standardized μ X
  let V := standardized μ Y
  let ρ := pairCorrelation μ X Y
  0 < Var[X; μ] ∧ 0 < Var[Y; μ] ∧ |ρ| < 1 ∧
  (∃ N M, Regression μ U V N ρ 1 ∧ Regression μ V U M ρ 1) ∧
    μ.map U = gaussianReal 0 1 ∧ μ.map V = gaussianReal 0 1

theorem standardized_mul (X : Ω → ℝ) (μ : Measure Ω) (a : 0 < s) :
    standardized μ (fun w => s * X w) = standardized μ X := by
  funext x
  rw [standardized,variance_mul,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq a.le,
    _root_.mul_inv_rev,standardized,mul_assoc,inv_mul_cancel_left₀ a.ne']

theorem Regression.ident_pair [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R : Regression μ X Y (fun z => residualCoord ρ (X z,Y z)) ρ b)
    (a : Measurable U) (y : Measurable V) (h : |ρ| < 1)
    (w : IdentDistrib (fun z => (X z,Y z)) (fun z => (U z,V z)) μ ν) :
    Regression ν U V (fun z => residualCoord ρ (U z,V z)) ρ b := by
  have p : Measurable (residualCoord ρ) := by unfold residualCoord; fun_prop
  have q : IdentDistrib X U μ ν := w.comp measurable_fst
  have j := w.comp (u := fun z : ℝ × ℝ => (z.1,residualCoord ρ z)) (by fun_prop)
  refine ⟨a,p.comp (a.prodMk y),q.memLp_snd R.square,q.integral_eq.symm.trans R.centered,
    (w.comp p).map_eq.symm.trans R.gaussian,indepFun_of_identDistrib_pair R.independent j,?_⟩
  filter_upwards with z
  dsimp only [residualCoord]
  have t := Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr h))
  rw [mul_div_cancel₀ _ t.ne']
  ring

theorem Regression.actual_variables [IsProbabilityMeasure μ] (u : 0 < s) (v : 0 < t)
    (R : Regression μ (fun w => s * X w) (fun w => t * Y w) N ρ b)
    (L : Regression μ (fun w => t * Y w) (fun w => s * X w) M ρ c)
    (h : |ρ| < 1) (p : 0 < b) (q : 0 < c) :
    ReverseRegressions μ X Y ∧ pairCorrelation μ X Y = ρ := by
  have a := R.normalize L h p
  have d := L.normalize R h q
  have e := R.actual_correlation L h p q
  have f := R.actual_roots L h p q
  rw [standardized_mul _ _ u,standardized_mul _ _ v] at a d e f
  have z : pairCorrelation μ X Y = ρ := e
  refine ⟨?_,z⟩
  unfold ReverseRegressions
  rw [z]
  refine ⟨?_,?_,h,⟨_,_,a,d⟩,f⟩
  · have k := (R.target_variance L h).2.1
    rw [variance_mul] at k
    exact pos_of_mul_pos_right (show 0 < s^2 * Var[X; μ] by rw [k]; exact_mod_cast q) (sq_nonneg _)
  · have k := (R.target_variance L h).1
    rw [variance_mul] at k
    exact pos_of_mul_pos_right (show 0 < t^2 * Var[Y; μ] by rw [k]; exact_mod_cast p) (sq_nonneg _)

end GaussianWave

end

/-! Transport the two equations to the original sample space. The
endpoint variables are arbitrary, including the unnormalized tree labels. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal
variable {d e : ℕ} {a b : Vec d} {u v : Vec e}
    {μ : Measure (Vec d)} {ν : Measure (Vec e)} {r r' : ℝ≥0}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    {X Y : Ω → ℝ}

theorem PairLink.actual (L : PairLink μ a b ν u v)
    (A : BranchLaw a μ r) (B : BranchLaw v ν r') (C : Centered μ) (D : Centered ν)
    (h₂ : ∀ x, MemLp (label x) 2 μ) (h₂' : ∀ y, MemLp (label y) 2 ν)
    (hn : ∀ p : ℝ, b ≠ p • a) (x : Measurable X) (y : Measurable Y)
    (J : IdentDistrib (ordered a b) (fun z => (X z,Y z)) μ π) :
    ReverseRegressions π X Y ∧
      pairCorrelation π X Y = unitLabel a ⬝ᵥ unitLabel b := by
  let θ := unitLabel a ⬝ᵥ unitLabel b
  have hb : b ≠ 0 := by simpa using hn 0
  have hu : u ≠ 0 := by
    intro h
    have h' := L.left
    rw [h, zero_dotProduct] at h'
    exact (self_pos A.root_ne).ne' h'
  have ht : |θ| < 1 := correlation_lt (unit_sq A.root_ne) (unit_sq hb)
    (normalized_nonparallel hn)
  have ht' : unitLabel v ⬝ᵥ unitLabel u = θ :=
    (dotProduct_comm _ _).trans L.normalized.cross.symm
  have R := A.normalize.regression C (h₂ _) (unit_sq A.root_ne) (unit_sq hb) rfl ht
  have R' := B.normalize.regression D (h₂' _) (unit_sq B.root_ne) (unit_sq hu) ht' ht
  have M := L.normalized.flip.symm.transport_regression ht R'
  let s := (Real.sqrt (a ⬝ᵥ a))⁻¹
  let t := (Real.sqrt (b ⬝ᵥ b))⁻¹
  have p : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (self_pos A.root_ne))
  have q : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr (self_pos hb))
  have j : IdentDistrib (ordered (unitLabel a) (unitLabel b))
      (fun z => (s*X z,t*Y z)) μ π := by
    have u : ordered (unitLabel a) (unitLabel b) =
        (fun v : ℝ × ℝ => (s*v.1,t*v.2)) ∘ ordered a b := by
      funext z
      simp only [ordered,unitLabel,Function.comp_apply,label_smul,s,t]
    rw [u]
    exact J.comp (by fun_prop)
  have k : IdentDistrib (ordered (unitLabel b) (unitLabel a))
      (fun z => (t*Y z,s*X z)) μ π := j.comp measurable_swap
  have mx : Measurable (fun z => s*X z) := measurable_const.mul x
  have my : Measurable (fun z => t*Y z) := measurable_const.mul y
  exact Regression.actual_variables p q
    (R.ident_pair mx my ht j) (M.ident_pair my mx ht k) ht A.scale_pos B.scale_pos

end GaussianWave

end

/-! Realize every stopped sequence of ordered types as a nonbacktracking
path from the specified edge of the tree to the next branching vertex. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ} {x y : V} {n : ℕ}

namespace TypedTree

def EndsAtBranch (D : TypedTree B V) (x y : V) (n : ℕ) :=
  ∃ v : ℕ → V, v 0 = x ∧ v 1 = y ∧ D.Corridor v n ∧ 3 ≤ B.deg (D.ty (v (n+1)))

theorem prepend_branch (a : D.graph.Adj x y) {z : V} (r : z ≠ x)
    (d : B.deg (D.ty y) = 2) (p : D.EndsAtBranch y z n) :
    D.EndsAtBranch x y (n+1) := by
  obtain ⟨v,v₀,v₁,m,t⟩ := p
  let w : ℕ → V := fun i => Nat.casesOn i x v
  have s (i : ℕ) : w (i+1) = v i := rfl
  refine ⟨w,rfl,v₀,⟨?_,?_,?_⟩,t⟩
  · rintro (_|i) h
    · change D.graph.Adj x (v 0)
      rwa [v₀]
    exact m.edges i (by omega)
  · rintro (_|i) h
    · rwa [s,v₀]
    exact m.internal i (by omega)
  rintro (_|i) h
  · change v 1 ≠ x
    rwa [v₁]
  exact m.forward i (by omega)

theorem follow_next {f : I × I} (a : D.graph.Adj x y)
    (w : B.next (D.ty x,D.ty y) f) :
    ∃ z, D.graph.Adj y z ∧ z ≠ x ∧ f = (D.ty y,D.ty z) := by
  obtain ⟨b,c⟩ := f
  obtain ⟨e,_,j,i,t,u,v⟩ := w
  change D.ty y = b at e
  subst b
  obtain ⟨k,h⟩ := D.nbr_onto a.symm
  have b : B.dst (D.ty y) k = B.dst (D.ty y) j :=
    (D.nbr_ty y k).symm.trans ((congrArg D.ty h).trans u.symm)
  obtain ⟨m,r,p⟩ := Vertex.other_slot (B.dst (D.ty y)) b t
  refine ⟨_,D.nbr_adj y m,fun s => r ?_,Prod.ext rfl ((D.nbr_ty y m).trans (p.trans v)).symm⟩
  exact (D.slots (x := y) rfl).injective (Subtype.ext (s.trans h.symm))

theorem ends_of_stops (a : D.graph.Adj x y) (w : B.Stops (D.ty x,D.ty y) n) :
    D.EndsAtBranch x y n := by
  induction n generalizing x y with
  | zero =>
    cases w with
    | done t =>
      let v := fun i : ℕ => if i = 0 then x else y
      refine ⟨v,by simp [v],by simp [v],⟨?_,fun i u => by omega,fun i u => by omega⟩,?_⟩
      · intro i h
        simpa [v,Nat.eq_zero_of_le_zero h] using a
      simpa [v] using t
  | succ n ih =>
    cases w with
    | step u p =>
      obtain ⟨z,t,r,rfl⟩ := follow_next a u
      exact prepend_branch a r u.2.1 (ih t p)

theorem first_branch (E : Expanding B) (b : 3 ≤ B.deg (D.ty x))
    (i : Fin (B.deg (D.ty x))) :
    D.EndsAtBranch x (D.nbr x i) n ↔ E.branchLength ⟨_,b⟩ i = n := by
  constructor
  · rintro ⟨v,rfl,h,p,t⟩
    exact p.length_eq E ⟨_,b⟩ i rfl ((congrArg D.ty h).trans (D.nbr_ty _ _)) t
  rintro rfl
  apply ends_of_stops (D.nbr_adj x i)
  rw [D.nbr_ty]
  exact E.stops ⟨_,b⟩ i

end TypedTree
end GaussianWave

end

/-! Read the exclusion set on the actual cover. The length parameter n
counts internal vertices, so a path has n+1 edges. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ} {x y : V} {n : ℕ}

namespace TypedTree
variable (D : TypedTree B V) (E : Expanding B)

include E in
theorem outgoing_lengths (u : Expanding.Branch B) :
    ∃ (x : V) (b : 3 ≤ B.deg (D.ty x)), (⟨D.ty x,b⟩ : Expanding.Branch B) = u := by
  obtain ⟨a,t⟩ := u
  obtain ⟨x,rfl⟩ := D.types_onto E a
  exact ⟨x,t,rfl⟩

theorem exceptions_iff_paths (l : ℝ) :
    l ∈ E.exceptions ↔
      (¬ ((∀ a, 3 ≤ B.deg a) ∧ B.Nonbipartite)) ∧
      ∃ x : V, 3 ≤ B.deg (D.ty x) ∧
        ∃ n : Fin (B.deg (D.ty x)) → ℕ,
          (∀ i, D.EndsAtBranch x (D.nbr x i) (n i)) ∧
          ((∃ i, pathCoeff l (n i + 1) = 0) ∨
            l - (∑ i, pathCoeff l (n i) / pathCoeff l (n i + 1)) = 0) := by
  rw [Expanding.exceptions]
  split
  next h => simp [h]
  next h =>
    rw [and_iff_right h,Expanding.excluded,mem_iUnion]
    constructor
    · rintro ⟨u,v⟩
      obtain ⟨x,b,rfl⟩ := D.outgoing_lengths E u
      exact ⟨x,b,E.branchLength ⟨_,b⟩,fun i => (first_branch E b i).mpr rfl,v⟩
    rintro ⟨x,b,n,t,w⟩
    have e : E.branchLength ⟨_,b⟩ = n := funext fun i => (first_branch E b i).mp (t i)
    refine ⟨⟨_,b⟩,?_⟩
    rw [e]
    exact w

end TypedTree

theorem Chain.compatible_length {a b : I} {i : Fin (B.deg a)} {j : Fin (B.deg b)}
    {p q : ℝ} (u : Chain B l a i b j p q) :
    ∃ n, q = pathCoeff l (n+1) ∧ p = -pathCoeff l n ∧
      ∀ t, Chain B t a i b j (-pathCoeff t n) (pathCoeff t (n+1)) :=
  u.path_coefficients

theorem TypedTree.good_corridor (E : Expanding B) (h : D.IsRegular l) :
    ∃ (v : ℕ → V) (n : ℕ), 3 ≤ B.deg (D.ty (v 0)) ∧ D.Corridor v n ∧
      3 ≤ B.deg (D.ty (v (n+1))) ∧ pathCoeff l (n+1) ≠ 0 := by
  obtain ⟨a,i,b,j,p,q,d,e,c,r⟩ :=
    good_chain E ((h.2.data.boundary E).regular (E.frames l))
  obtain ⟨n,t,_,w⟩ := c.compatible_length
  have y := (w 2).stops e
  obtain ⟨x,rfl⟩ := D.types_onto E a
  have s := D.nbr_adj x i
  rw [← D.nbr_ty] at y
  obtain ⟨v,b₀,_,m,z⟩ := TypedTree.ends_of_stops s y
  exact ⟨v,n,by rw [b₀];exact d,m,z,t ▸ r⟩

end GaussianWave

end

/-! The sum over the next branching vertices in Section 6. Every
summand is a value on an actual tree path. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ} {x y : V} {n : ℕ}

namespace TypedTree
variable (D : TypedTree B V) (x : V)
    (m : Fin (B.deg (D.ty x)) → ℕ)
    (v : Fin (B.deg (D.ty x)) → ℕ → V)

def Reaches (D : TypedTree B V) (x : V) (m : Fin (B.deg (D.ty x)) → ℕ)
    (v : Fin (B.deg (D.ty x)) → ℕ → V) :=
  ∀ i, v i 0 = x ∧ v i 1 = D.nbr x i ∧ D.Corridor (v i) (m i) ∧
    3 ≤ B.deg (D.ty (v i (m i+1)))

theorem reaches_exists (E : Expanding B) (b : 3 ≤ B.deg (D.ty x)) :
    ∃ v, D.Reaches x (E.branchLength ⟨_,b⟩) v := by
  have f (i : Fin (B.deg (D.ty x))) := (first_branch E b i).mpr rfl
  unfold EndsAtBranch at f
  choose v q using f
  exact ⟨v,q⟩

theorem next_branch_sum (r : D.Reaches x m v) (p : ∀ i, pathCoeff l (m i+1) ≠ 0)
    (z : V → ℝ) (h : ∀ y, (∑ j, z (D.nbr y j)) = l * z y) :
    (∑ i, z (v i (m i+1)) / pathCoeff l (m i+1)) = z x * Exclusions.residual m l := by
  have e (i) : z (v i (m i+1)) / pathCoeff l (m i+1) =
      z (D.nbr x i) - z x * (pathCoeff l (m i) / pathCoeff l (m i+1)) := by
    obtain ⟨v₀,v₁,t,_⟩ := r i
    rw [t.nextstar h,v₀,v₁]
    field_simp [p i]
    ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,h,← Finset.mul_sum,Exclusions.residual]
  ring

theorem covariance_balance (E : Expanding B) (h : D.IsRegular l) (r : D.Reaches x m v)
    (p : ∀ i, pathCoeff l (m i+1) ≠ 0) :
    (∑ i, D.covariance l x (v i (m i+1)) / pathCoeff l (m i+1)) =
      D.covariance l x x * Exclusions.residual m l := by
  apply D.next_branch_sum x m v r p
  rw [show D.covariance l = D.kernel (h.2.data.boundary E) from h.2.data.kernel_eq E]
  exact D.kernel_solution _ x

theorem nonzero_branch_covariance (E : Expanding B) (h : D.IsRegular l)
    (n : l ∉ E.excluded) (b : 3 ≤ B.deg (D.ty x)) :
    ∃ (u : ℕ → V) (m : ℕ), u 0 = x ∧ D.Corridor u m ∧ 3 ≤ B.deg (D.ty (u (m+1))) ∧
      pathCoeff l (m+1) ≠ 0 ∧ D.covariance l x (u (m+1)) ≠ 0 := by
  let a : Expanding.Branch B := ⟨_,b⟩
  let m := E.branchLength a
  have e : l ∉ Exclusions.bad m := fun w => n (mem_iUnion.mpr ⟨a,w⟩)
  have f (i) : pathCoeff l (m i+1) ≠ 0 := fun t => e (.inl ⟨i,t⟩)
  have g : Exclusions.residual m l ≠ 0 := fun t => e (.inr t)
  obtain ⟨v,r⟩ := D.reaches_exists x E b
  have t := D.covariance_balance x m v E h r f
  have sk : D.StarKernel (h.2.data.boundary E) (D.covariance l) := h.star_kernel E
  have w := sk.positive E x
  have q : ∃ i, D.covariance l x (v i (m i+1)) ≠ 0 := by
    by_contra! j
    simp only [j,zero_div,Finset.sum_const_zero] at t
    exact mul_ne_zero w.ne' g t.symm
  obtain ⟨i,z⟩ := q
  exact ⟨v i,m i,(r i).1,(r i).2.2.1,(r i).2.2.2,f i,z⟩

end TypedTree
end GaussianWave

end

/-! A radius-free statement on the actual process law. The original
endpoint labels are paired using the degree-two equation, without
injectivity of the full star covariance. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ} {x y : V} {n : ℕ}

def kernelCorrelation (K : V → V → ℝ) (x y : V) :=
  (Real.sqrt (K x x))⁻¹ * ((Real.sqrt (K y y))⁻¹ * K x y)

namespace Process.CenteredSolution
variable {X : Process D} (H : X.CenteredSolution l) (E : Expanding B) (C : Boundary B l)
    (F : Frames B l) {v : ℕ → V} (L : D.Corridor v n)
include H L

theorem path_pair (i : Fin (B.deg (D.ty (v 0)))) (e : D.nbr (v 0) i = v 1) :
    let S := (C.system F).star (D.ty (v 0))
    let b := combine (-(pathCoeff l n)) (pathCoeff l (n+1)) S.a (S.b i)
    IdentDistrib (ordered S.a b) (fun z => (z (v 0),z (v (n+1))))
      ((H.laws E C F).μ (D.ty (v 0))) X.μ := by
  let a := D.ty (v 0)
  let S := (C.system F).star a
  let p := -(pathCoeff l n)
  let q := pathCoeff l (n+1)
  let b := combine p q S.a (S.b i)
  let f : Labels (B.deg a) → ℝ × ℝ :=
    fun w => (w none,p * w none + q * w (some i))
  have u : Measurable f := by unfold f;fun_prop
  have t : ordered S.a b = f ∘ ((C.data a).A (F a)).mulVec := by
    funext w
    change (label S.a w,label (combine p q S.a (S.b i)) w) = _
    rw [label_combine]
    rfl
  refine ⟨((continuous_label _).prodMk (continuous_label _)).measurable.aemeasurable,
    (by fun_prop),?_⟩
  change ((H.laws E C F).μ a).map (ordered S.a b) = _
  rw [t,← Measure.map_map u (continuous_applyMatrix _).measurable,H.recover,
    Process.starLaw,Measure.map_map u (measurable_restrictLabels _)]
  apply Measure.map_congr
  filter_upwards [H.equation] with z h
  change (z (v 0),p * z (v 0) + q * z (D.nbr (v 0) i)) = _
  rw [e]
  exact Prod.ext rfl (L.nextstar h).symm

include E in
theorem reverse_on_path (P : X.PlaneDensities C F)
    (start : 3 ≤ B.deg (D.ty (v 0))) (finish : 3 ≤ B.deg (D.ty (v (n+1))))
    (q : pathCoeff l (n+1) ≠ 0) :
    ReverseRegressions X.μ (fun z => z (v 0)) (fun z => z (v (n+1))) ∧
      pairCorrelation X.μ (fun z => z (v 0)) (fun z => z (v (n+1))) =
        kernelCorrelation (D.kernel C) (v 0) (v (n+1)) := by
  obtain ⟨i,j,e,_,t⟩ := L.chain l
  have J := H.path_pair E C F L i e
  let A := H.laws E C F
  have w := H.smooth E C F P
  obtain ⟨_,r⟩ := w.branches _ start
  obtain ⟨_,s⟩ := w.branches _ finish
  have M := t.endpoint_link (C.regular F) A
  have h := ((C.system F).star (D.ty (v 0))).endpoint_nonparallel i (-(pathCoeff l n)) q
  have k := M.actual r s (w.mean _) (w.mean _) (w.square _) (w.square _) h
    (measurable_pi_apply _) (measurable_pi_apply _) J
  have self (x : V) :
      ((C.system F).star (D.ty x)).a ⬝ᵥ ((C.system F).star (D.ty x)).a =
        D.kernel C x x :=
    ((C.data _).gram_rows (F _) none none).trans
      (D.kernel_star C (x := x) rfl none none).symm
  refine ⟨k.1,k.2.trans ?_⟩
  rw [unitLabel,unitLabel,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    M.right,self,self,kernelCorrelation,L.endpoints C F i e]

end Process.CenteredSolution

theorem Process.regression_path {X : Process D} (E : Expanding B) (h : D.IsRegular l)
    (F : Frames B l) (M : X.CenteredSolution l)
    (P : X.PlaneDensities (h.2.data.boundary E) F) :
    ∃ (v : ℕ → V) (n : ℕ), 3 ≤ B.deg (D.ty (v 0)) ∧ D.Corridor v n ∧
      3 ≤ B.deg (D.ty (v (n+1))) ∧ pathCoeff l (n+1) ≠ 0 ∧
      ReverseRegressions X.μ (fun z => z (v 0)) (fun z => z (v (n+1))) := by
  obtain ⟨v,n,t,r,a,u⟩ := TypedTree.good_corridor E h
  exact ⟨v,n,t,r,a,u,(M.reverse_on_path E _ F r P t a u).1⟩

end GaussianWave

end

/-! The reverse regressions on all nonsingular branching paths at
every positive smoothing time. The path can be fixed before the
process and the time are chosen. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} {l : ℝ} {x y : V} {n : ℕ}

namespace Process
variable (E : Expanding B) (h : D.IsRegular l)
  {X Y : Process D} (p : X.IndependentTypical E) (m : X.CenteredSolution l)
  (G : Y.Gaussian) (N : Y.Eigen (D.covariance l))
  {t : ℝ} (a : 0 < t)

include h p m G N a in
theorem heated_regressions {v : ℕ → V} (r : D.Corridor v n)
    (u : 3 ≤ B.deg (D.ty (v 0))) (w : 3 ≤ B.deg (D.ty (v (n+1))))
    (b : pathCoeff l (n+1) ≠ 0) :
    let μ := (X.warm Y t).μ
    ReverseRegressions μ (fun z => z (v 0)) (fun z => z (v (n+1))) ∧
      pairCorrelation μ (fun z => z (v 0)) (fun z => z (v (n+1))) =
        kernelCorrelation (D.covariance l) (v 0) (v (n+1)) := by
  have z := X.typical_markov E h Y N G m.toL2 ((X.independent_iff_fresh E).mp p) a
  have s := X.planes_at_max Y E h N G (E.frames l) m.toL2 a z.2.2.2.ge
  have y := X.heat_centered Y m (N.centered_solution E h) t
  have v := y.reverse_on_path E (h.2.data.boundary E) (E.frames l) r s.branches u w b
  have k : D.covariance l = D.kernel (h.2.data.boundary E) := h.2.data.kernel_eq E
  dsimp only
  rw [k]
  exact v

theorem heated_zero_edge (h : D.IsRegular 0) (p : X.IndependentTypical E)
    (m : X.CenteredSolution 0) (G : Y.Gaussian) (N : Y.Eigen (D.covariance 0))
    (a : 0 < t) (e : D.graph.Adj x y)
    (u : 3 ≤ B.deg (D.ty x)) (w : 3 ≤ B.deg (D.ty y)) :
    let μ := (X.warm Y t).μ
    ReverseRegressions μ (fun z => z x) (fun z => z y) ∧
      pairCorrelation μ (fun z => z x) (fun z => z y) = 0 := by
  let v := fun i : ℕ => if i = 0 then x else y
  have r : D.Corridor v 0 := by
    refine ⟨?_,fun i h => by omega,fun i h => by omega⟩
    intro i b
    simpa [v,Nat.eq_zero_of_le_zero b] using e
  have q := heated_regressions E h p m G N a r (by simpa [v] using u)
    (by simpa [v] using w) (by simp [pathCoeff])
  simpa [v,kernelCorrelation,D.edge_covariance_zero e] using q

end Process
end GaussianWave

end

/-! The exact characteristic-function equation of the Gaussian-stars
lemma, derived before using Gaussianity of either endpoint. -/
noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V N M : Ω → ℝ} {ρ : ℝ}

theorem Regression.char_iteration
    (R : Regression μ U V N ρ 1) (L : Regression μ V U M ρ 1)
    (h : |ρ| < 1) (s : ℝ) :
    charFun (μ.map U) s = charFun (μ.map U) (ρ^2*s) *
      Real.exp (-(1-ρ^4)*s^2/2) := by
  have k : (scaledVar (Real.sqrt (1-ρ^2)) 1 : ℝ) = 1-ρ^2 := by
    rw [scaledVar_val,NNReal.coe_one,mul_one,
      Real.sq_sqrt (sub_nonneg.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr h).le)]
  rw [L.char_eq s,R.char_eq (ρ*s),← mul_assoc ρ,← sq ρ,mul_assoc,
    charFun_gaussianReal,charFun_gaussianReal,← Complex.exp_add,Complex.ofReal_exp]
  congr 2
  rw [k]
  push_cast
  ring

theorem ReverseRegressions.iteration (r : ReverseRegressions μ U V)
    (s : ℝ) :
    let ρ := pairCorrelation μ U V
    let φ := charFun (μ.map (standardized μ U))
    φ s = φ (ρ^2*s) * Real.exp (-(1-ρ^4)*s^2/2) := by
  obtain ⟨_,_,h,⟨N,M,R,L⟩,_⟩ := r
  exact R.char_iteration L h s

end GaussianWave

end
