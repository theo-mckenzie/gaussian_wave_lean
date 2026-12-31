import GaussianWave.BranchScale

/-!
# Orthogonal projections indexed by overlapping regions

The row vectors may be linearly dependent. Prediction on the overlap
implies the inclusion-exclusion identity for the projection matrices.
-/

noncomputable section
namespace GaussianWave
open Matrix Set
variable {V : Type*} {r : ℕ} {f : V → Vec r} {K : V → V → ℝ}
  {A B S : Set V} {U Z I J : Cov r}

structure RowProj (f : V → Vec r) (S : Set V) (U : Cov r) : Prop where
  symm : Uᵀ = U
  fix : ∀ i ∈ S, U *ᵥ f i = f i
  kill : ∀ v, (∀ i ∈ S, f i ⬝ᵥ v = 0) → U *ᵥ v = 0

namespace RowProj

theorem adjoint (p : RowProj f A U) (u v : Vec r) :
    u ⬝ᵥ U *ᵥ v = (U *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,p.symm]

theorem nested (p : RowProj f A U) (q : RowProj f B Z) (s : A ⊆ B) :
    U * Z = U ∧ Z * U = U := by
  have h : U * Z = U := by
    apply Matrix.ext_of_mulVec_single
    intro i
    have k := p.kill (Pi.single i 1 - Z *ᵥ Pi.single i 1) (by
      intro x hx
      rw [dotProduct_sub,q.adjoint,q.fix x (s hx),sub_self])
    rwa [mulVec_sub,sub_eq_zero,eq_comm,mulVec_mulVec] at k
  exact ⟨h,by simpa only [transpose_mul,p.symm,q.symm] using congrArg Matrix.transpose h⟩

theorem unique (p : RowProj f A U) (q : RowProj f A Z) : U = Z :=
  (p.nested q Set.Subset.rfl).1.symm.trans (q.nested p Set.Subset.rfl).2

theorem agree (p : RowProj f A U) (q : RowProj f (A ∩ B) I)
    (H : Predicts K A B)
    (h : ∀ x ∈ A, ∀ y ∈ A ∪ B, f x ⬝ᵥ f y = K x y) (y : V) (hy : y ∈ B) :
    U *ᵥ f y = I *ᵥ f y := by
  obtain ⟨u,v,a,b,t⟩ := H ⟨y,hy⟩
  let z := a • f u + b • f v
  have orth (i) (hi : i ∈ A) : f i ⬝ᵥ (f y - z) = 0 := by
    simp only [z,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul]
    rw [h i hi y (Or.inr hy),h i hi u (Or.inl u.property.1),h i hi v (Or.inl v.property.1)]
    exact sub_eq_zero.mpr (t i hi)
  have P := p.kill _ orth
  have Q := q.kill (f y - z) (fun i hi => orth i hi.1)
  simp only [z,mulVec_sub,mulVec_add,mulVec_smul,p.fix _ u.property.1,p.fix _ v.property.1,
    q.fix _ u.property,q.fix _ v.property,sub_eq_zero] at P Q
  exact P.trans Q.symm

theorem union (p : RowProj f A U) (q : RowProj f B Z)
    (w : RowProj f (A ∩ B) I) (j : RowProj f (A ∪ B) J)
    (H : Predicts K A B)
    (h : ∀ x ∈ A, ∀ y ∈ A ∪ B, f x ⬝ᵥ f y = K x y) : U + Z = J + I := by
  have a := p.agree w H h
  have b (x) (hx : x ∈ A) : Z *ᵥ f x = I *ᵥ f x := by
    have z := q.kill (f x - I *ᵥ f x) (by
      intro y hy
      rw [dotProduct_sub,w.adjoint,← a y hy,← p.adjoint,p.fix x hx,sub_self])
    rwa [mulVec_sub,mulVec_mulVec,(w.nested q inter_subset_right).2,sub_eq_zero] at z
  have fix (x) (hx : x ∈ A ∪ B) : (U + Z - I) *ᵥ f x = f x := by
    rw [sub_mulVec,add_mulVec]
    rcases hx with hx|hx
    · rw [p.fix x hx,b x hx,add_sub_cancel_right]
    · rw [q.fix x hx,a x hx,add_sub_cancel_left]
  apply sub_eq_iff_eq_add.mp
  refine RowProj.unique ⟨?_,fix,?_⟩ j
  · rw [transpose_sub,transpose_add,p.symm,q.symm,w.symm]
  · intro v hv
    rw [sub_mulVec,add_mulVec,p.kill _ (fun x hx => hv x (Or.inl hx)),
      q.kill _ (fun x hx => hv x (Or.inr hx)),w.kill _ (fun x hx => hv x (Or.inl hx.1))]
    simp

end RowProj
end GaussianWave

end

/-!
# The rank and quadratic identities on a common covariance factor
-/

noncomputable section
namespace GaussianWave
open Matrix Set

namespace Reduced
variable {ι : Type*} [Fintype ι] {r n : ℕ} {K : Matrix ι ι ℝ}
  (R : Reduced K r) (L : Matrix ι (Fin n) ℝ)

theorem recover_matrix (h : L * Lᵀ = K) : R.A * (R.P * L) = L := by
  classical
  have a : (R.A * R.P - 1) * K = 0 := by
    simp only [Matrix.sub_mul,Matrix.one_mul,← R.gram]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc R.A R.P,R.left,Matrix.mul_one,sub_self]
  simp only [← h,← Matrix.mul_assoc] at a
  have b : (R.A * R.P - 1) * L = 0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    rw [conjTranspose_eq_transpose_of_trivial,transpose_mul,← Matrix.mul_assoc,a,zero_mul]
  rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,Matrix.mul_assoc] at b

def proj : Cov n := (R.P * L)ᵀ * (R.P * L)

theorem proj_trace (h : L * Lᵀ = K) : (R.proj L).trace = (r:ℝ) := by
  rw [proj,trace_mul_comm,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc R.P L,h,R.whiten]
  simp

theorem proj_fix (h : L * Lᵀ = K) (i : ι) : R.proj L *ᵥ (L i) = L i := by
  have e : R.proj L * Lᵀ = Lᵀ := by
    rw [proj,Matrix.mul_assoc,Matrix.mul_assoc R.P L,h]
    have a : R.P * K = R.Aᵀ := by
      simp only [← R.gram]
      rw [← Matrix.mul_assoc,R.left,Matrix.one_mul]
    rw [a,← transpose_mul,R.recover_matrix L h]
  exact congrArg (fun M : Matrix (Fin n) ι ℝ => M.col i) e

theorem proj_norm (v : Vec n) : energy (R.proj L) v =
    (R.P *ᵥ L *ᵥ v) ⬝ᵥ (R.P *ᵥ L *ᵥ v) := by
  rw [energy,proj,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,← mulVec_mulVec]

end Reduced

namespace Region

variable {V : Type*} {r n : ℕ} {K : V → V → ℝ} {f : V → Vec n} {S : Set V}

def covMat (K : V → V → ℝ) (S : Set V) := Matrix.of fun i j : S => K i j

def rowMat (f : V → Vec n) (S : Set V) : Matrix S (Fin n) ℝ := Matrix.of fun i => f i.val

def Represents (K : V → V → ℝ) (f : V → Vec n) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x ⬝ᵥ f y = K x y

theorem Represents.gram (h : Represents K f S) :
    rowMat f S * (rowMat f S)ᵀ = covMat K S := by
  ext i j
  exact h i i.property j j.property

theorem Represents.mono {U} (h : Represents K f U) (u : S ⊆ U) : Represents K f S :=
  fun x a y b => h x (u a) y (u b)

variable [Fintype S] (R : Reduced (covMat K S) r)

theorem Represents.projection (h : Represents K f S) :
    RowProj f S (R.proj (rowMat f S)) := by
  constructor
  · rw [Reduced.proj,transpose_mul,transpose_transpose]
  · intro i hi
    exact R.proj_fix _ h.gram ⟨i,hi⟩
  · intro v hv
    have e : rowMat f S *ᵥ v = 0 := funext fun i => hv i i.property
    rw [Reduced.proj,← mulVec_mulVec,← mulVec_mulVec,e,mulVec_zero,mulVec_zero]

def extendRows (R : Reduced (covMat K S) r) (x : V) : Vec r := by
  classical
  exact if h : x ∈ S then R.A ⟨x,h⟩ else 0

theorem extension : rowMat (extendRows R) S = R.A := by
  ext i j
  simp [extendRows,rowMat]

theorem represents : Represents K (extendRows R) S := by
  intro x hx y hy
  simpa [extendRows,hx,hy,covMat] using congrArg
    (fun M : Matrix S S ℝ => M ⟨x,hx⟩ ⟨y,hy⟩) R.gram

section Union
variable {A B : Set V} [Fintype A] [Fintype B] [Fintype ↥(A ∩ B)] [Fintype ↥(A ∪ B)]
  {a b i u : ℕ} (L : Reduced (covMat K A) a) (M : Reduced (covMat K B) b)
  (N : Reduced (covMat K (A ∩ B)) i) (O : Reduced (covMat K (A ∪ B)) u)

theorem projection_union (p : Predicts K A B) (h : Represents K f (A ∪ B)) :
    L.proj (rowMat f A) + M.proj (rowMat f B) =
      O.proj (rowMat f (A ∪ B)) + N.proj (rowMat f (A ∩ B)) := by
  have r := h.mono (Set.subset_union_left (s := A) (t := B))
  have s := h.mono (Set.subset_union_right (s := A) (t := B))
  exact (r.projection L).union (s.projection M) ((r.mono inter_subset_left).projection N)
    (h.projection O) p (fun x hx => h x (Or.inl hx))

include L M N O in
theorem dimension_union (p : Predicts K A B) :
    (a:ℝ) + b = (u:ℝ) + i := by
  have h := represents O
  have r := h.mono (Set.subset_union_left (s := A) (t := B))
  have s := h.mono (Set.subset_union_right (s := A) (t := B))
  have q := congrArg Matrix.trace (projection_union L M N O p h)
  rwa [trace_add,trace_add,L.proj_trace _ r.gram,M.proj_trace _ s.gram,
    O.proj_trace _ h.gram,N.proj_trace _ (r.mono inter_subset_left).gram] at q

theorem quadratic_union (p : Predicts K A B) (h : Represents K f (A ∪ B)) (v : Vec n) :
    energy (L.proj (rowMat f A)) v + energy (M.proj (rowMat f B)) v =
      energy (O.proj (rowMat f (A ∪ B))) v + energy (N.proj (rowMat f (A ∩ B))) v := by
  have q := congrArg (fun C => energy C v) (projection_union L M N O p h)
  simpa only [energy,add_mulVec,dotProduct_add] using q

end Union
end Region
end GaussianWave

end

/-!
# Cost of a dilation on the support of a singular Gaussian
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory

theorem moment_scale {r : ℕ} (μ : Measure (Vec r)) (c : ℝ) :
    moment (scaleLaw μ c) = c^2 * moment μ := by
  rw [moment,scaleLaw,integral_map (measurable_const_smul _).aemeasurable
    (quadratic_cont _).aestronglyMeasurable]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,integral_const_mul,moment,sq,mul_assoc]

namespace Reduced
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ} {r : ℕ}
  (R : Reduced K r) {μ ν : Measure (ι → ℝ)}

def Supported (μ : Measure (ι → ℝ)) : Prop := ∀ᵐ x ∂μ, R.A *ᵥ (R.P *ᵥ x) = x

theorem supported (N : CenteredCov ν K) : R.Supported ν := by
  classical
  have e : (R.A * R.P - 1) * K = 0 := by
    simp only [Matrix.sub_mul,Matrix.one_mul,← R.gram]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc R.A R.P,R.left,Matrix.mul_one,sub_self]
  have z (i) := N.annihilate (v := (R.A * R.P - 1 : Matrix ι ι ℝ) i)
    (show _ = 0 from congrArg (fun M : Matrix ι ι ℝ => M i) e)
  filter_upwards [ae_all_iff.mpr z] with x hx
  have t : (R.A * R.P - 1) *ᵥ x = 0 := funext hx
  rwa [sub_mulVec,one_mulVec,sub_eq_zero,← mulVec_mulVec] at t

theorem reconstruct (s : R.Supported μ) :
    (μ.map R.P.mulVec).map R.A.mulVec = μ := by
  rw [Measure.map_map (continuous_applyMatrix _).measurable (continuous_applyMatrix _).measurable]
  exact (Measure.map_congr s).trans Measure.map_id

theorem projected_second (M : ScoreL2 μ id) : SecondMoment (μ.map R.P.mulVec) := by
  rw [SecondMoment,integrable_map_measure (quadratic_cont _).aestronglyMeasurable
    (continuous_applyMatrix _).measurable.aemeasurable]
  exact (M.matrix R.P).dot (M.matrix R.P)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsGaussian ν]

theorem finite_iff (M : ScoreL2 μ id) (N : CenteredCov ν K) (s : R.Supported μ) :
    FiniteCost μ ν ↔ FiniteEntropy (μ.map R.P.mulVec) := by
  have m := (continuous_applyMatrix R.P).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) m.aemeasurable
  rw [← (R.projected_second M).cost_iff (R.spherical N) zero_lt_one]
  refine ⟨fun h => (h.map m).1,fun h => ?_⟩
  have q := (h.map (continuous_applyMatrix R.A).measurable).1
  rwa [R.reconstruct s,R.recover N] at q

theorem cross_entropy (M : ScoreL2 μ id) (N : CenteredCov ν K) (h : FiniteCost μ ν) :
    cost μ ν = entropy (ν.map R.P.mulVec) - entropy (μ.map R.P.mulVec) +
      (moment (μ.map R.P.mulVec) - r) / 2 := by
  have m := (continuous_applyMatrix R.P).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) m.aemeasurable
  have a := R.reconstruct (h.ac (R.supported N))
  rw [← h.recover m (continuous_applyMatrix _).measurable a (R.recover N),
    (R.projected_second M).cost_eq (R.spherical N) zero_lt_one (h.map m).1,
    (R.spherical N).entropy_eq zero_lt_one]
  simp

theorem cost_scale (M : ScoreL2 μ id) (N : CenteredCov ν K) (h : FiniteCost μ ν)
    {c : ℝ} (hc : c ≠ 0) :
    FiniteCost (scaleLaw μ c) ν ∧ cost (scaleLaw μ c) ν - cost μ ν =
      (c^2-1)/2 * moment (μ.map R.P.mulVec) - r * Real.log |c| := by
  have m := (continuous_applyMatrix R.P).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  have s := h.ac (R.supported N)
  have z := ((R.finite_iff M N s).mp h).scale hc
  have a : ScoreL2 (scaleLaw μ c) id := fun i =>
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      (measurable_const_smul c).aemeasurable).mpr ((M i).const_mul c)
  have b : R.Supported (scaleLaw μ c) := by
    have hmeas : MeasurableSet {x | R.A *ᵥ (R.P *ᵥ x) = x} :=
      measurableSet_eq_fun ((continuous_applyMatrix _).comp (continuous_applyMatrix _)).measurable
        measurable_id
    apply (ae_map_iff (measurable_const_smul c).aemeasurable hmeas).mpr
    filter_upwards [s] with x hx
    rw [mulVec_smul,mulVec_smul,hx]
  have t : FiniteCost (scaleLaw μ c) ν := (R.finite_iff a N b).mpr (by rw [scale_project];exact z.1)
  refine ⟨t,?_⟩
  rw [R.cross_entropy a N t,R.cross_entropy M N h,scale_project,z.2,moment_scale]
  ring

end Reduced
end GaussianWave

end

/-!
# The dilation increment is additive across both kinds of overlap
-/

noncomputable section
namespace GaussianWave.Region
open MeasureTheory ProbabilityTheory Matrix Set

variable {V : Type*} {μ ν : Measure (V → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {A B S U : Set V} {K : V → V → ℝ} {c : ℝ}

omit [IsProbabilityMeasure μ] in
theorem region_second (X : ScoreL2 μ id) (S : Set V) : ScoreL2 (law μ S) id := by
  intro i
  exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
    (measurable_restrictLabels _).aemeasurable).mpr (X i)

omit [IsProbabilityMeasure μ] in
theorem law_scale (μ : Measure (V → ℝ)) (c : ℝ) (S : Set V) :
    law (scaleLaw μ c) S = scaleLaw (law μ S) c := by
  unfold scaleLaw law
  rw [Measure.map_map (measurable_restrictLabels _) (measurable_const_smul _),
    Measure.map_map (measurable_const_smul _) (measurable_restrictLabels _)]
  rfl

def shift (μ ν : Measure (V → ℝ)) (c : ℝ) (S : Set V) := F (scaleLaw μ c) ν S - F μ ν S

theorem shift_eq [Fintype S] {r} (R : Reduced (covMat K S) r)
    (X : ScoreL2 μ id) (G : GaussianRef ν K) (h : Finite μ ν S) (hc : c ≠ 0) :
    Finite (scaleLaw μ c) ν S ∧ shift μ ν c S =
    (c^2-1)/2 * moment ((law μ S).map R.P.mulVec) - r * Real.log |c| := by
  haveI := G.normal S
  unfold shift F Finite
  rw [law_scale]
  exact R.cost_scale (region_second X S) (G.moments S) h hc

theorem scaled_finite (X : ScoreL2 μ id) (G : GaussianRef ν K) (h : Finite μ ν S)
    (f : S.Finite) (hc : c ≠ 0) : Finite (scaleLaw μ c) ν S := by
  letI := f.fintype
  obtain ⟨_,⟨R⟩⟩ := Reduced.exists_chart (G.moments S).positive
  exact (shift_eq (K := K) R X G h hc).1

section Chart
variable [Fintype S] [Fintype U] {r u : ℕ}
    (R : Reduced (covMat K S) r) (O : Reduced (covMat K U) u)

omit [IsProbabilityMeasure μ] [Fintype S] in
theorem coordinate_law (h : S ⊆ U) (a : O.Supported (law μ U)) :
    ((law μ U).map O.P.mulVec).map (rowMat (extendRows O) S).mulVec = law μ S := by
  have e : (rowMat (extendRows O) S).mulVec = trim h ∘ O.A.mulVec := by
    funext x i
    change extendRows O i.val ⬝ᵥ x = O.A ⟨i,h i.property⟩ ⬝ᵥ x
    simp [extendRows,h i.property]
  rw [e,← Measure.map_map (trim_meas _) (continuous_applyMatrix _).measurable,
    O.reconstruct a,law_trim]

omit [IsProbabilityMeasure μ] in
theorem moment_in_union (h : S ⊆ U) (a : O.Supported (law μ U)) :
    moment ((law μ S).map R.P.mulVec) =
    ∫ v, energy (R.proj (rowMat (extendRows O) S)) v ∂(law μ U).map O.P.mulVec := by
  rw [← coordinate_law O h a,map_matrix_product (rowMat (extendRows O) S) R.P,moment,
    integral_map (continuous_applyMatrix _).measurable.aemeasurable (quadratic_cont _).aestronglyMeasurable]
  simp_rw [R.proj_norm,mulVec_mulVec]

end Chart

theorem shift_union (X : ScoreL2 μ id) (G : GaussianRef ν K) (fa : A.Finite) (fb : B.Finite)
    (p : Predicts K A B) (h : Finite μ ν (A ∪ B)) (hc : c ≠ 0) :
    shift μ ν c A + shift μ ν c B = shift μ ν c (A ∪ B) + shift μ ν c (A ∩ B) := by
  classical
  letI := fa.fintype
  letI := fb.fintype
  letI := (fa.inter_of_left B).fintype
  letI := (fa.union fb).fintype
  have charts (S : Set V) [Fintype S] : ∃ m, Nonempty (Reduced (covMat K S) m) :=
    Reduced.exists_chart (G.moments S).positive
  obtain ⟨a,⟨L⟩⟩ := charts A
  obtain ⟨b,⟨M⟩⟩ := charts B
  obtain ⟨i,⟨N⟩⟩ := charts (A ∩ B)
  obtain ⟨u,⟨O⟩⟩ := charts (A ∪ B)
  have s : A ⊆ A ∪ B := subset_union_left
  have t : B ⊆ A ∪ B := subset_union_right
  have w : A ∩ B ⊆ A ∪ B := inter_subset_left.trans s
  have z : O.Supported (law μ (A ∪ B)) := (show FiniteCost _ _ from h).ac
    (O.supported (G.moments _))
  have m := (O.projected_second (region_second X _)).coordinates
  have d (T : Cov u) : Integrable (fun x => energy T x) ((law μ (A ∪ B)).map O.P.mulVec) := m.quadratic T
  have y : (∫ v, energy (L.proj (rowMat (extendRows O) A)) v ∂(law μ (A ∪ B)).map O.P.mulVec) +
      (∫ v, energy (M.proj (rowMat (extendRows O) B)) v ∂(law μ (A ∪ B)).map O.P.mulVec) =
      (∫ v, energy (O.proj (rowMat (extendRows O) (A ∪ B))) v ∂(law μ (A ∪ B)).map O.P.mulVec) +
      (∫ v, energy (N.proj (rowMat (extendRows O) (A ∩ B))) v ∂(law μ (A ∪ B)).map O.P.mulVec) := by
    rw [← integral_add (d _) (d _),← integral_add (d _) (d _)]
    exact integral_congr_ae (Filter.Eventually.of_forall (quadratic_union L M N O p (represents O)))
  rw [(shift_eq L X G (h.mono s).1 hc).2,(shift_eq M X G (h.mono t).1 hc).2,
    (shift_eq O X G h hc).2,(shift_eq N X G (h.mono w).1 hc).2,
    moment_in_union L O s z,moment_in_union M O t z,moment_in_union O O Set.Subset.rfl z,
    moment_in_union N O w z]
  linear_combination (c^2-1)/2 * y - Real.log |c| * dimension_union L M N O p

variable {T : Type*} [Fintype T] [DecidableEq T] {B' : Types T}
  {D : TypedTree B' V} {l : ℝ} {C : Boundary B' l}

theorem edge_shift (G : WaveRef D C c ν) (X : ScoreL2 μ id) {s : ℝ} (hs : s ≠ 0) {x y : V} (h : D.graph.Adj x y) (k : ℕ)
    (J : Finite μ ν (D.lens x y (k+1))) :
    shift μ ν s (D.ball x (k+1)) + shift μ ν s (D.ball y (k+1)) =
      shift μ ν s (D.lens x y (k+1)) + shift μ ν s (D.lens x y k) := by
  have e := shift_union X G (D.ball_finite x (k+1)) (D.ball_finite y (k+1))
    ((D.lens_covered h k).predicts D C |>.scale c) J hs
  rwa [D.lens_overlap h] at e

theorem vertex_shift (G : WaveRef D C c ν) (X : ScoreL2 μ id) {s : ℝ} (hs : s ≠ 0) (x : V) (k : ℕ)
    (J : Finite μ ν (D.ball x (k+2))) :
    shift μ ν s (D.ball x (k+1)) +
      (∑ i, (shift μ ν s (D.lens x (D.nbr x i) (k+1)) - shift μ ν s (D.ball x (k+1)))) =
        shift μ ν s (D.ball x (k+2)) := by
  suffices q : ∀ I : Finset (Fin (B'.deg (D.ty x))), shift μ ν s (D.ball x (k+1)) +
      (∑ i ∈ I, (shift μ ν s (D.lens x (D.nbr x i) (k+1)) - shift μ ν s (D.ball x (k+1)))) =
        shift μ ν s (D.fan x (k+1) I) by simpa only [D.fan_univ] using q Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp [TypedTree.fan]
  | @insert i I hi ih =>
    have j := (J.mono (D.fan_subset x (k+1) (insert i I))).1
    rw [D.fan_insert] at j
    have p := shift_union X G (D.fan_finite x (k+1) I) (D.lens_finite x (D.nbr x i) (k+1))
      ((D.fan_covered x k I i hi).predicts D C |>.scale c) j hs
    rw [D.fan_overlap x (k+1) I i hi] at p
    rw [Finset.sum_insert hi, D.fan_insert]
    linarith

end GaussianWave.Region

end

/-!
# Invariance of every relative entropy contrast under nonzero dilations

The additivity on the two covers transports the initial cancellation to
all larger regions. In particular only one scale is needed in the
conditional centered identification theorem.
-/

noncomputable section
namespace GaussianWave
open MeasureTheory Region
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l c s : ℝ} {C : Boundary B l}

namespace Levels
variable (P Q : Levels B)
def difference : Levels B where
  vertex k a := P.vertex k a - Q.vertex k a
  edge k a i := P.edge k a i - Q.edge k a i

theorem difference_value (k : ℕ) :
    (P.difference Q).value k = P.value k - Q.value k := by
  unfold value difference
  exact contrast_sub _ _ _ _

end Levels

namespace Process
variable (X Y : Process D) (E : Expanding B)

theorem scaled_local (g : WaveRef D C c Y.μ) (x : ScoreL2 X.μ id)
    (H : X.LocalFinite Y) (hs : s ≠ 0) : (X.dilate s).LocalFinite Y :=
  fun v k => scaled_finite x g (H v k) (D.ball_finite v (k+1)) hs

theorem shift_sharp (g : WaveRef D C c Y.μ) (u : ScoreL2 X.μ id)
    (H : X.LocalFinite Y) (hs : s ≠ 0) (k : ℕ) :
    (((X.dilate s).levels Y E).difference (X.levels Y E)).Sharp k := by
  let P := ((X.dilate s).levels Y E).difference (X.levels Y E)
  have n := X.scaled_local Y g u H hs
  have v (k : ℕ) (x : V) : shift X.μ Y.μ s (D.ball x (k+1)) = P.vertex k (D.ty x) :=
    congrArg₂ (· - ·) ((X.dilate s).vertex_eq Y E n k x) (X.vertex_eq Y E H k x)
  have e (k : ℕ) (x : V) (i) : shift X.μ Y.μ s (D.lens x (D.nbr x i) k) =
      P.edge k (D.ty x) i :=
    congrArg₂ (· - ·) ((X.dilate s).edge_eq Y E n k x i) (X.edge_eq Y E H k x i)
  constructor
  · intro a
    obtain ⟨x,rfl⟩ := D.types_onto E a
    have h := vertex_shift g u hs x k (H x (k+1))
    simp_rw [v,e] at h
    exact sub_eq_zero.mpr h.symm
  · intro a
    obtain ⟨x,rfl⟩ := D.types_onto E a
    intro i
    have h := edge_shift g u hs (D.nbr_adj x i) k (X.lens_finite Y H (D.nbr_adj x i) (k+1))
    simp_rw [v,e,D.nbr_ty] at h
    exact sub_eq_zero.mpr h.symm

variable (h : D.IsRegular l) (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)

include h N G in
theorem level_scale (M : X.SolutionL2 l) (H : X.LocalFinite Y) (f : X.FiniteStars (E.frames l))
    (hs : s ≠ 0) (k : ℕ) : ((X.dilate s).levels Y E).value k = (X.levels Y E).value k := by
  have g := Y.regular_ref E h N G
  have m : ScoreL2 X.μ id := M.square
  have n := X.scaled_local Y g m H hs
  obtain ⟨a,b⟩ := X.scale_invariance E h (E.frames l) M f hs
  have q := (((X.dilate s).levels Y E).difference (X.levels Y E)).constant
    (X.shift_sharp Y E g m H hs) k
  rw [Levels.difference_value,Levels.difference_value,
    (X.dilate s).signed_initial_general Y E h N G _ (X.dilate_solution M s) n a,
    X.signed_initial_general Y E h N G _ M H f,b,sub_self,sub_eq_zero] at q
  exact q

include h N G in
theorem centered_one_scale (M : X.CenteredSolution l) (ne : l ∉ E.excluded)
    {t : ℝ} (ht : 0 < t) (A : (X.warm Y t).CostBound Y E) :
    X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ := by
  have m := X.heat_solution Y M.toL2 (N.solution E h) t
  have f := ((lemma_5_3 E h (E.frames l) M.toL2 N G).2.2.1 t ht).1
  apply X.normalized_from_bounds Y E h N G M ne ht
  intro a ha
  refine ⟨(X.warm Y t).scaled_local Y (Y.regular_ref E h N G) m.square A.1 ha.ne',?_⟩
  simp_rw [(X.warm Y t).level_scale Y E h N G m A.1 f ha.ne']
  exact A.2

end Process
end GaussianWave

end

/-!
# The covariance support glues across a predicted overlap

A labeling fits a region when it can be read as a single linear functional
of the covariance rows in any finite Gram representation.
-/

noncomputable section
namespace GaussianWave.Region
open Matrix MeasureTheory ProbabilityTheory Set
variable {V : Type*} {K : V → V → ℝ} {A B S U : Set V} {z : V → ℝ} {r : ℕ}

def Fits (K : V → V → ℝ) (S : Set V) (z : V → ℝ) : Prop :=
  ∀ (n : ℕ) (f : V → Vec n), Represents K f S → ∃ v : Vec n, ∀ i ∈ S, f i ⬝ᵥ v = z i

theorem Fits.of_rows {ι : Type*} [Fintype ι] (u : ι → V) (sub : ∀ i, u i ∈ S)
    (onto : ∀ x ∈ S, ∃ i, u i = x) (R : Reduced (Matrix.of (fun i j => K (u i) (u j))) r)
    (h : ∃ v, R.A *ᵥ v = z ∘ u) : Fits K S z := by
  intro n f p
  let L : Matrix ι (Fin n) ℝ := Matrix.of fun i => f (u i)
  have g : L * Lᵀ = Matrix.of (fun i j => K (u i) (u j)) := by
    ext i j
    exact p (u i) (sub i) (u j) (sub j)
  obtain ⟨v,t⟩ := h
  let w := Lᵀ *ᵥ (R.Pᵀ *ᵥ v)
  have e : L *ᵥ w = z ∘ u := by
    unfold w
    rw [mulVec_mulVec,g,mulVec_mulVec]
    simp only [← R.gram]
    rw [Matrix.mul_assoc,← transpose_mul,
      R.left,transpose_one,Matrix.mul_one,t]
  refine ⟨w,fun x hx => ?_⟩
  obtain ⟨i,rfl⟩ := onto x hx
  exact congrFun e i

theorem Fits.recover [Fintype S] (p : Fits K S z) (R : Reduced (covMat K S) r) :
    let u := restrictLabels (fun i : S => i.val) z
    R.A *ᵥ (R.P *ᵥ u) = u := by
  obtain ⟨v,h⟩ := p _ _ (represents R)
  have e : restrictLabels (fun i : S => i.val) z = R.A *ᵥ v := by
    funext i
    simpa [restrictLabels,extendRows,mulVec] using (h i i.property).symm
  dsimp only
  rw [e,mulVec_mulVec v R.P R.A,R.left,one_mulVec]

theorem Fits.union (a : Fits K A z) (b : Fits K B z)
    (fa : A.Finite) (fb : B.Finite) (p : Predicts K A B) : Fits K (A ∪ B) z := by
  classical
  intro n f h
  letI := fa.fintype
  letI := fb.fintype
  letI := (fa.inter_of_left B).fintype
  letI := (fa.union fb).fintype
  have chart (S : Set V) [Fintype S] (e : Represents K f S) :
      ∃ r, Nonempty (Reduced (covMat K S) r) := by
    apply Reduced.exists_chart
    rw [← e.gram]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (rowMat f S)
  have ha := h.mono (Set.subset_union_left (s := A) (t := B))
  have hb := h.mono (Set.subset_union_right (s := A) (t := B))
  have hi : Represents K f (A ∩ B) := ha.mono inter_subset_left
  obtain ⟨_,⟨L⟩⟩ := chart A ha
  obtain ⟨_,⟨M⟩⟩ := chart B hb
  obtain ⟨_,⟨N⟩⟩ := chart (A ∩ B) hi
  obtain ⟨_,⟨O⟩⟩ := chart (A ∪ B) h
  obtain ⟨u,hu⟩ := a n f ha
  obtain ⟨v,hv⟩ := b n f hb
  have e := projection_union L M N O p h
  let Z := M.proj (rowMat f B)
  let I := N.proj (rowMat f (A ∩ B))
  have d : I *ᵥ (v-u) = 0 := (hi.projection N).kill _ (by
    intro x hx
    rw [dotProduct_sub,hv x hx.2,hu x hx.1,sub_self])
  refine ⟨u + Z *ᵥ (v-u), fun x hx => ?_⟩
  rw [dotProduct_add,(hb.projection M).adjoint]
  rcases hx with hx|hx
  · have g := congrArg (fun m => m *ᵥ f x) e
    dsimp only at g
    rw [add_mulVec,add_mulVec,(ha.projection L).fix x hx,(h.projection O).fix x (Or.inl hx)] at g
    rw [add_left_cancel g,← (hi.projection N).adjoint,d,dotProduct_zero,add_zero,hu x hx]
  · rw [(hb.projection M).fix x hx,dotProduct_sub,hv x hx,add_sub_cancel]

end GaussianWave.Region

end

/-!
# Exact covariance image on finite balls and edge regions

The proof is local. A label vector on a radius k+1 ball is in the
covariance image precisely when it satisfies the equations at radius k.
-/

noncomputable section
namespace GaussianWave
open Matrix Region Set
variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
  {D : TypedTree B V} {l : ℝ} {z : V → ℝ}

namespace Region
variable {S : Set V} [Fintype S] {K : V → V → ℝ}

theorem fits_iff (p : (covMat K S).PosSemidef) :
    Fits K S z ↔ ∃ w, covMat K S *ᵥ w = restrictLabels (fun i : S => i.val) z := by
  obtain ⟨_,⟨R⟩⟩ := Reduced.exists_chart p
  constructor
  · intro h
    let u := restrictLabels (fun i : S => i.val) z
    refine ⟨R.Pᵀ *ᵥ (R.P *ᵥ u),?_⟩
    have g : covMat K S * R.Pᵀ = R.A := by
      simp only [← R.gram]
      rw [Matrix.mul_assoc,← transpose_mul,R.left,transpose_one,Matrix.mul_one]
    rw [mulVec_mulVec _ _ R.Pᵀ,g]
    exact h.recover R
  · rintro ⟨w,hw⟩
    refine Fits.of_rows (fun i : S => i.val) (fun i => i.property)
      (fun x hx => ⟨⟨x,hx⟩,rfl⟩) R ⟨R.Aᵀ *ᵥ w,?_⟩
    rw [mulVec_mulVec,R.gram]
    exact hw

end Region

namespace TypedTree
variable (D) (E : Expanding B) (C : Boundary B l)

def Equations (l : ℝ) (z : V → ℝ) (S : Set V) :=
  ∀ x ∈ S, ∑ i, z (D.nbr x i) = l * z x

theorem ball_neighbors (x : V) (k : ℕ) (y : V) (hy : y ∈ D.ball x k) (i) :
    D.nbr y i ∈ D.ball x (k+1) := by
  change D.depth x (D.nbr y i) ≤ k+1
  rw [D.depth_comm]
  exact (D.depth_move (D.nbr_adj y i).symm x).trans
    (Nat.add_le_add_right (by rwa [D.depth_comm]) _)

theorem equations_of_fits {S U : Set V} (f : S.Finite) (s : U ⊆ S)
    (u : ∀ x ∈ U, ∀ i, D.nbr x i ∈ S) (h : Fits (D.kernel C) S z) :
    D.Equations l z U := by
  letI := f.fintype
  have a : (covMat (D.kernel C) S).PosSemidef := D.kernel_psd C (fun i : S => i.val)
  obtain ⟨w,p⟩ := (fits_iff a).mp h
  have r (x) (hx : x ∈ S) : z x = ∑ j : S, D.kernel C j x * w j := by
    have b := congrFun p (⟨x,hx⟩ : S)
    change (∑ j : S, D.kernel C x j * w j) = z x at b
    simp_rw [D.kernel_symm C x] at b
    exact b.symm
  intro x hx
  simp_rw [fun i => r _ (u x hx i),r x (s hx)]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul,D.kernel_solution,mul_assoc]

include E in
theorem fits_star (x : V) (h : (∑ i, z (D.nbr x i)) = l * z x) :
    Fits (D.kernel C) (D.ball x 1) z := by
  let a := D.ty x
  let u := D.site (x := x) rfl
  let F := E.frames l a
  let R := C.data a
  have p : R.K = Matrix.of (fun i j => D.kernel C (u i) (u j)) := by
    ext i j
    exact (D.kernel_star C (x := x) rfl i j).symm
  let M : Reduced (Matrix.of fun i j => D.kernel C (u i) (u j)) (B.deg a) :=
    ⟨R.A F,R.whiten F,(R.gram F).trans p,R.chart_left F⟩
  refine Fits.of_rows u ?_ ?_ M ⟨R.whiten F *ᵥ (z ∘ u),R.reconstruction F (x := z ∘ u) h⟩
  · intro i
    change D.depth x (u i) ≤ 1
    cases i with
    | none => exact (D.depth_self x).le.trans (by decide)
    | some i => exact (D.depth_adj (D.nbr_adj x i)).le
  · intro y hy
    change D.depth x y ≤ 1 at hy
    rcases Nat.eq_zero_or_pos (D.depth x y) with m|m
    · exact ⟨none,D.depth_zero.mp m⟩
    obtain ⟨i,e⟩ := D.nbr_onto (D.depth_one.mp (Nat.le_antisymm hy m))
    exact ⟨some i,e⟩

include E in
theorem fits_ball (k : ℕ) (x : V) (h : D.Equations l z (D.ball x k)) :
    Fits (D.kernel C) (D.ball x (k+1)) z := by
  induction k generalizing x with
  | zero => exact D.fits_star E C x (h x (by simp [ball_zero]))
  | succ k ih =>
    have a := ih x (fun y hy => h y (D.ball_mono x (Nat.le_succ k) hy))
    have b (i) : Fits (D.kernel C) (D.lens x (D.nbr x i) (k+1)) z :=
      a.union (ih _ (fun y hy => h y (D.ball_move (D.nbr_adj x i) k hy)))
        (D.ball_finite _ _) (D.ball_finite _ _) ((D.lens_covered (D.nbr_adj x i) k).predicts D C)
    suffices q : ∀ I, Fits (D.kernel C) (D.fan x (k+1) I) z by
      simpa only [D.fan_univ] using q Finset.univ
    intro I
    induction I using Finset.induction_on with
    | empty => simpa [fan] using a
    | @insert i I hi p =>
      rw [D.fan_insert]
      exact p.union (b i) (D.fan_finite _ _ _) (D.lens_finite _ _ _)
        ((D.fan_covered x k I i hi).predicts D C)

include E in
theorem ball_image (k : ℕ) (x : V) :
    Fits (D.kernel C) (D.ball x (k+1)) z ↔ D.Equations l z (D.ball x k) :=
  ⟨D.equations_of_fits C (D.ball_finite _ _) (D.ball_mono x (Nat.le_succ k)) (D.ball_neighbors _ _),
    D.fits_ball E C k x⟩

include E in
theorem lens_image {x y : V} (a : D.graph.Adj x y) (k : ℕ) :
    Fits (D.kernel C) (D.lens x y (k+1)) z ↔ D.Equations l z (D.lens x y k) := by
  constructor
  · refine D.equations_of_fits C (D.lens_finite _ _ _) (Set.union_subset_union
      (D.ball_mono _ (Nat.le_succ k)) (D.ball_mono _ (Nat.le_succ k))) ?_
    intro w h i
    exact h.imp (fun p => D.ball_neighbors x k w p i) (fun p => D.ball_neighbors y k w p i)
  · intro h
    exact (D.fits_ball E C k x (fun w hw => h w (Or.inl hw))).union
      (D.fits_ball E C k y (fun w hw => h w (Or.inr hw))) (D.ball_finite _ _) (D.ball_finite _ _)
      ((D.lens_covered a k).predicts D C)

end TypedTree
end GaussianWave

end

/-!
# The centered comparison with all support and finiteness inputs discharged

The only remaining entropy condition is the sign of the actual contrast at
arbitrarily large radii of a single heated process. This is where the
typicality proof must enter.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Region

namespace Reduced
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ} {r : ℕ}
    (R : Reduced K r) {μ ν ρ : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsGaussian ν]

theorem smoothed (M : ScoreL2 μ id) (N : CenteredCov ν K) (L : ScoreL2 ρ id)
    (s : R.Supported ρ) {t : ℝ} (ht : 0 < t) (e : ρ = (μ.prod ν).map (mixFields t)) :
    FiniteCost ρ ν := by
  have m := (continuous_applyMatrix R.P).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) m.aemeasurable
  rw [R.finite_iff L N s,e,R.mix_map]
  exact ((heat_finite (R.projected_second M) (R.spherical N) ht).scale (by positivity)).1

end Reduced

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
    {D : TypedTree B V} {l : ℝ}

namespace Process
variable (X Y : Process D) (E : Expanding B) (h : D.IsRegular l)
    (N : Y.Eigen (D.covariance l)) (G : Y.Gaussian)

include E h in
theorem supported_ball (H : X.SolutionL2 l) (x : V) (k : ℕ)
    [Fintype ↥(D.ball x (k+1))] {r : ℕ}
    (R : Reduced (covMat (D.covariance l) (D.ball x (k+1))) r) :
    R.Supported (law X.μ (D.ball x (k+1))) := by
  have m : MeasurableSet {u | R.A *ᵥ R.P *ᵥ u = u} :=
    measurableSet_eq_fun ((continuous_applyMatrix _).comp (continuous_applyMatrix _)).measurable
      measurable_id
  apply (ae_map_iff (measurable_restrictLabels _).aemeasurable m).mpr
  filter_upwards [H.equation] with z hz
  have f : Fits (D.covariance l) (D.ball x (k+1)) z := by
    have e : D.covariance l = D.kernel (h.2.data.boundary E) := h.2.data.kernel_eq E
    rw [e]
    exact D.fits_ball E _ k x (fun y _ => hz y)
  exact f.recover R

include E h N G in
theorem warm_finite_solution (H : X.SolutionL2 l) {t : ℝ} (ht : 0 < t) :
    (X.warm Y t).LocalFinite Y := by
  have s := X.heat_solution Y H (N.solution E h) t
  intro x k
  let S := D.ball x (k+1)
  letI := (D.ball_finite x (k+1)).fintype
  haveI : IsGaussian (law Y.μ S) := Y.gaussian_restriction G _
  have n : CenteredCov (law Y.μ S) (covMat (D.covariance l) S) := Y.region_moments E h N S
  obtain ⟨_,⟨R⟩⟩ := Reduced.exists_chart n.positive
  exact R.smoothed (region_second H.square S) n (region_second s.square S)
    ((X.warm Y t).supported_ball E h s x k R) ht (X.restrict_mix Y _ _)

theorem finite_restriction (H : X.LocalFinite Y) {S : Set V} (f : S.Finite) :
    Region.Finite X.μ Y.μ S := by
  classical
  obtain ⟨x⟩ := D.tree.isConnected.nonempty
  let n := f.toFinset.sup (D.depth x)
  refine ((H x n).mono ?_).1
  intro z hz
  exact (Finset.le_sup (f := D.depth x) (f.mem_toFinset.mpr hz)).trans (Nat.le_succ n)

include E h N G in
theorem warm_all_finite (H : X.SolutionL2 l) {t : ℝ} (ht : 0 < t) {S : Set V} (f : S.Finite) :
    Region.Finite (X.warm Y t).μ Y.μ S :=
  (X.warm Y t).finite_restriction Y (X.warm_finite_solution Y E h N G H ht) f

include h N G in
theorem identify_centered (M : X.CenteredSolution l) (ne : l ∉ E.excluded)
    {t : ℝ} (ht : 0 < t)
    (A : ∀ n, ∃ k ≥ n, ((X.warm Y t).levels Y E).value k ≤ 0) :
    X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ :=
  X.centered_one_scale Y E h N G M ne ht ⟨X.warm_finite_solution Y E h N G M.toL2 ht,A⟩

end Process

theorem centered_reduction (D : TypedTree B V) (E : Expanding B) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ l, D.IsRegular l → l ∉ S →
      ∃ Y : Process D, Y.Gaussian ∧ Y.Eigen (D.covariance l) ∧ (Y.unitWave E).rootSecond E = 1 ∧
        ∀ X : Process D, X.CenteredSolution l →
          (∃ t : ℝ, 0 < t ∧ ∀ n, ∃ k ≥ n, ((X.warm Y t).levels Y E).value k ≤ 0) →
          X.μ = ((Y.unitWave E).dilate (Real.sqrt (X.rootSecond E))).μ := by
  refine ⟨E.excluded,E.excluded_finite,?_⟩
  intro l h ne
  obtain ⟨Y,G,N,_⟩ := section_five_of_regular E h
  refine ⟨Y,G,N,Y.unit_second E h N,?_⟩
  rintro X M ⟨t,ht,A⟩
  exact X.identify_centered Y E h N G M ne ht A

end GaussianWave

end
