import GaussianWave.Gaussianity

/-! Standardize each vertex separately. No type-preserving invariance
is assumed for this version of the Gaussian-stars lemma. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

namespace Vertex
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {l : ℝ} {x y : V} {a b : I}
    (μ : Measure (V → ℝ)) (C : Boundary B l) (F : Frames B l)

def raw (hx : D.ty x = a) := μ.map (restrictLabels (D.site hx))

def law (hx : D.ty x = a) :=
  (raw μ hx).map ((C.data a).whiten (F a)).mulVec

structure SolutionData (D : TypedTree B V) (l : ℝ) : Prop where
  centered : ∀ x, (∫ z, z x ∂μ) = 0
  square : ∀ x, MemLp (fun z => z x) 2 μ
  equation : ∀ x, ∀ᵐ z ∂μ, (∑ i, z (D.nbr x i)) = l * z x

def Planes (D : TypedTree B V) : Prop :=
  ∀ x : V, 3 ≤ B.deg (D.ty x) →
    ∃ f : Vec (B.deg (D.ty x)) → ℝ,
      law μ C F (x := x) (D := D) rfl = volume.withDensity (fun z => ENNReal.ofReal (f z)) ∧
      (∀ z, 0 < f z) ∧ ContDiff ℝ 2 f ∧
      ∀ i, ∃ g, Factors (((C.system F).star (D.ty x)).J i) f g

variable [IsProbabilityMeasure μ]

instance prob_raw (hx : D.ty x = a) : IsProbabilityMeasure (raw μ hx) :=
  Measure.isProbabilityMeasure_map (measurable_restrictLabels _).aemeasurable

instance prob (hx : D.ty x = a) : IsProbabilityMeasure (law μ C F hx) :=
  Measure.isProbabilityMeasure_map (continuous_applyMatrix _).measurable.aemeasurable

variable (H : SolutionData μ D l) (p : Planes μ C F D)

omit [IsProbabilityMeasure μ] in
include H in
theorem solves (hx : D.ty x = a) : ∀ᵐ z ∂raw μ hx, Solution l z := by
  subst a
  have m : MeasurableSet {z : Labels (B.deg (D.ty x)) | Solution l z} := by
    unfold Solution
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [raw,ae_map_iff (measurable_restrictLabels _).aemeasurable m]
  exact H.equation x

omit [IsProbabilityMeasure μ] in
include H in
theorem moments (hx : D.ty x = a) : CenteredCov (raw μ hx)
    (Matrix.of fun i j => ∫ z, z (D.site hx i) * z (D.site hx j) ∂μ) := by
  have hm := (measurable_restrictLabels (D.site hx)).aemeasurable (μ := μ)
  unfold raw
  refine ⟨fun i => ?_,fun i => ?_,fun i j => ?_⟩
  · exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hm).mpr (H.square _)
  · rw [integral_map hm (measurable_pi_apply i).aestronglyMeasurable]
    exact H.centered _
  · rw [integral_map hm ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
    rfl

include H in
theorem centered (hx : D.ty x = a) : Centered (law μ C F hx) := by
  have v := (moments μ H hx).map ((C.data a).whiten (F _))
  exact ⟨fun w => (v.linear_square w).integrable (by norm_num),v.linear_mean⟩

include H in
theorem square (hx : D.ty x = a) (v) : MemLp (label v) 2 (law μ C F hx) :=
  ((moments μ H hx).map _).linear_square v

include H p in
theorem branch (hx : D.ty x = a) (d : 3 ≤ B.deg a) :
    ∃ r, BranchLaw ((C.system F).star a).a (law μ C F hx) r := by
  subst a
  obtain ⟨f,hf,hp,hc,fac⟩ := p x d
  obtain ⟨hs,s,h⟩ := density_of_c2 hf hp hc
  obtain ⟨r,w,_⟩ := branching_star d h hs (centered μ C F H (x := x) rfl) fac
  exact ⟨r,w⟩

omit [IsProbabilityMeasure μ] in
include H in
theorem link (hx : D.ty x = a) (hy : D.ty y = b) {i : Fin (B.deg a)} {j : Fin (B.deg b)}
    (e : (D.slots hx i).val = y) (t : (D.slots hy j).val = x) :
    let G := C.system F
    PairLink (law μ C F hx) (G.star a).a ((G.star a).b i)
      (law μ C F hy) ((G.star b).b j) (G.star b).a := by
  let G := C.system F
  have hi : B.dst a i = b := (D.slot_type hx i).symm.trans ((congrArg D.ty e).trans hy)
  have hj : B.dst b j = a := (D.slot_type hy j).symm.trans ((congrArg D.ty t).trans hx)
  apply link_from_covariance
  · refine ⟨((continuous_label _).prodMk (continuous_label _)).measurable.aemeasurable,
      ((continuous_label _).prodMk (continuous_label _)).measurable.aemeasurable, ?_⟩
    have v : (raw μ hx).map (rawPair i) = (raw μ hy).map (reversePair j) := by
      rw [raw,raw,Measure.map_map (measurable_rawPair _) (measurable_restrictLabels _),
        Measure.map_map (measurable_reversePair _) (measurable_restrictLabels _)]
      apply congrArg (fun f => μ.map f)
      funext z
      change (z x,z (D.slots hx i).val) = (z (D.slots hy j).val,z y)
      rw [e,t]
    have ea := congrArg (fun ν => Measure.map (rawPair i) ν)
      ((C.data a).recover_solution (F a) (solves μ H hx))
    have eb := congrArg (fun ν => Measure.map (reversePair j) ν)
      ((C.data b).recover_solution (F b) (solves μ H hy))
    dsimp only at ea eb
    rw [Measure.map_map (measurable_rawPair _) (continuous_applyMatrix _).measurable] at ea
    rw [Measure.map_map (measurable_reversePair _) (continuous_applyMatrix _).measurable] at eb
    exact ea.trans (v.trans eb.symm)
  rw [swap_covariance (G.star b).a ((G.star b).b j)]
  exact G.swapK b j a i hj hi

end Vertex
end GaussianWave

end

/-! A corridor in the finite type system lifts to the given tree.
When the two slots point to the same type, the incoming slot need
not be the particular reverse slot used in the type calculation. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

namespace Vertex
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {l : ℝ} {x y : V} {a b : I}
    (μ : Measure (V → ℝ)) (C : Boundary B l) (F : Frames B l)

variable {i : Fin (B.deg a)} {j : Fin (B.deg b)} {p q : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem other_slot {d : ℕ} (v : Fin d → I)
    {j j' m : Fin d} (h : v j' = v j) (e : m ≠ j) :
    ∃ k : Fin d, k ≠ j' ∧ v k = v m := by
  by_cases a : m = j'
  · subst j'
    exact ⟨j,e.symm,h.symm⟩
  exact ⟨m,a,rfl⟩

variable (H : SolutionData μ D l)
include H

theorem edge (hx : D.ty x = a) (h : B.dst a i = b) :
    ∃ y, ∃ hy : D.ty y = b, ∃ j : Fin (B.deg b), B.dst b j = a ∧
      PairLink (law μ C F hx) ((C.system F).star a).a (((C.system F).star a).b i)
        (law μ C F hy) (((C.system F).star b).b j) ((C.system F).star b).a := by
  let y := (D.slots hx i).val
  have hy : D.ty y = b := (D.slot_type hx i).trans h
  obtain ⟨j,w⟩ := (D.slots hy).surjective ⟨x,(D.slots hx i).property.symm⟩
  have v : (D.slots hy j).val = x := congrArg Subtype.val w
  exact ⟨y,hy,j,(D.slot_type hy j).symm.trans ((congrArg D.ty v).trans hx),
    link μ C F H hx hy rfl v⟩

theorem along (hx : D.ty x = a) (u : Chain B l a i b j p q) :
    let G := C.system F
    ∃ y, ∃ hy : D.ty y = b, ∃ j' : Fin (B.deg b), B.dst b j' = B.dst b j ∧
      PairLink (law μ C F hx) (combine (q+l*p) (-p) (G.star a).a ((G.star a).b i))
        (combine p q (G.star a).a ((G.star a).b i))
        (law μ C F hy) ((G.star b).b j') (G.star b).a := by
  dsimp only
  induction u with
  | start h t =>
    obtain ⟨y,hy,k,v,w⟩ := edge μ C F H hx h
    exact ⟨y,hy,k,v.trans t.symm,by simpa [combine] using w⟩
  | @extend b j c k p q u hd m hne h h' ih =>
    obtain ⟨y,hy,j',v,w⟩ := ih
    obtain ⟨m',ne,e⟩ := other_slot (B.dst b) v hne
    obtain ⟨z,hz,k',t,d⟩ := edge μ C F H hy (e.trans h)
    refine ⟨z,hz,k',t.trans h'.symm,?_⟩
    have M := w.change_pair 0 1 (-1) l
    have h1 {d : ℕ} (x y : Vec d) :
        combine (p+l*q+l*(-q)) (- -q) x y =
          combine 0 1 (combine (q+l*p) (-p) x y) (combine p q x y) := by
      funext z
      simp only [combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 {d : ℕ} (x y : Vec d) :
        combine (-q) (p+l*q) x y =
          combine (-1) l (combine (q+l*p) (-p) x y) (combine p q x y) := by
      funext z
      simp only [combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, h2]
    have he : combine (-1) l (((C.system F).star b).b j') ((C.system F).star b).a = ((C.system F).star b).b m' := by
      rw [combine, neg_one_smul, neg_add_eq_sub, ((C.regular F) b).degree_two hd ne]
    have he' : combine 0 1 (((C.system F).star b).b j') ((C.system F).star b).a = ((C.system F).star b).a := by simp [combine]
    rw [he, he'] at M
    exact M.trans d

theorem endpoints (hx : D.ty x = a) (u : Chain B l a i b j p q) :
    let G := C.system F
    ∃ y, ∃ hy : D.ty y = b, ∃ j' : Fin (B.deg b),
      PairLink (law μ C F hx) (G.star a).a (combine p q (G.star a).a ((G.star a).b i))
        (law μ C F hy) (combine p q (G.star b).a ((G.star b).b j')) (G.star b).a := by
  let G := C.system F
  obtain ⟨y,hy,k,_,v⟩ := along μ C F H hx u
  refine ⟨y,hy,k,?_⟩
  have M := v.change_pair q p 0 1
  have back {d : ℕ} (x y : Vec d) :
      combine q p (combine (q+l*p) (-p) x y) (combine p q x y) = x := by
    funext z
    simp only [combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (x z) * u.invariant
  rw [back, show combine q p ((G.star b).b k) (G.star b).a =
    combine p q (G.star b).a ((G.star b).b k) from add_comm _ _] at M
  simpa [combine,G] using M

end Vertex
end GaussianWave

end

/-! Gaussian stars without an invariance hypothesis. Branching vertices
alone require a positive C² density and the stated factorizations. -/
noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical NNReal ENNReal

namespace Vertex
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {l : ℝ} {x y : V} {a b : I}
    (μ : Measure (V → ℝ)) (C : Boundary B l) (F : Frames B l)

variable [IsProbabilityMeasure μ] (E : Expanding B)
    (H : SolutionData μ D l) (P : Planes μ C F D)
include H P E

theorem one_star :
    ∃ x : V, NormalStar (law μ C F (x := x) (D := D) rfl) := by
  obtain ⟨a,i,b,j,p,q,ha,hb,u,v⟩ := good_chain E (C.regular F)
  obtain ⟨x,hx⟩ := D.types_onto E a
  obtain ⟨y,hy,k,w⟩ := endpoints μ C F H hx u
  obtain ⟨_,s⟩ := branch μ C F H P hx ha
  obtain ⟨_,t⟩ := branch μ C F H P hy hb
  have z := w.normal_seed s t (centered μ C F H hx) (centered μ C F H hy)
    (square μ C F H hx) (square μ C F H hy)
    (((C.system F).star a).endpoint_nonparallel i p v)
  subst a
  exact ⟨x,z.1⟩

theorem normal (x : V) : NormalStar (law μ C F (x := x) (D := D) rfl) := by
  obtain ⟨u,z⟩ := one_star μ C F E H P
  have path := (SimpleGraph.reachable_iff_reflTransGen u x).mp
    (D.tree.isConnected.preconnected u x)
  induction path with
  | refl => exact z
  | @tail x y _ h ih =>
    obtain ⟨i,e⟩ := D.nbr_onto h
    obtain ⟨j,t⟩ := D.nbr_onto h.symm
    have a := link μ C F H (x := x) (y := y) (i := i) (j := j) rfl rfl e t
    exact a.flip.normal_next (S := (C.system F).star (D.ty y)) (i := j)
      (E.min_degree _) (branch μ C F H P (x := y) rfl) ih

theorem gaussian_stars (x : V) : IsGaussian (raw μ (x := x) (D := D) rfl) := by
  haveI := gaussian_of_labels (normal μ C F E H P x)
  let S := C.data (D.ty x)
  have t := isGaussian_map (μ := law μ C F (x := x) (D := D) rfl)
    (LinearMap.toContinuousLinearMap (S.A (F _)).mulVecLin)
  change IsGaussian ((law μ C F (x := x) (D := D) rfl).map (S.A (F _)).mulVec) at t
  rwa [law,S.recover_solution _ (solves μ H (x := x) rfl)] at t

end Vertex

theorem gaussian_stars_v39 {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {l : ℝ} (E : Expanding B) (h : D.IsRegular l) (F : Frames B l)
    (μ : Measure (V → ℝ)) [IsProbabilityMeasure μ]
    (mean : ∀ x, (∫ z, z x ∂μ) = 0)
    (moment : ∀ x, MemLp (fun z => z x) 2 μ)
    (eq : ∀ x, ∀ᵐ z ∂μ, (∑ i, z (D.nbr x i)) = l * z x)
    (P : Vertex.Planes μ (h.2.data.boundary E) F D) (x : V) :
    IsGaussian (μ.map (restrictLabels (D.site (x := x) rfl))) :=
  Vertex.gaussian_stars μ _ F E ⟨mean,moment,eq⟩ P x

end GaussianWave

end
