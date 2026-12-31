import GaussianWave.IndependentProcesses

/-! Every independent smoothing field can itself be approximated
on any increasing admissible sizes. Forget the constant first mark. -/
noncomputable section
namespace GaussianWave
open Filter Topology Set MeasureTheory Matrix ProbabilityTheory Counting Config Fintype
open scoped Classical InnerProductSpace
attribute [local instance 2000] Types.Parts.shFinite
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
namespace Types.Parts
open Config.Numbering
variable (D : TypedTree B V) (E : Expanding B) (P : B.Parts)

open Sampling Warming Quant

open Independent
attribute [local instance] Process.discrete Process.discrete_single

def pointProfile : Profiles D E := fun _ _ => ⟨Measure.dirac 0,inferInstance⟩

theorem constant_uniform {A J : Type} [Fintype A] [Fintype J] (b : 0 < card A) :
    (uniformImage b (fun _ => (0 : J → ℝ)) : Measure (J → ℝ)) = Measure.dirac 0 := by
  let p : (J → ℝ) → (J → ℝ) := fun _ => 0
  have h := map_uniform b (fun _ => (0 : J → ℝ)) (p := p) continuous_const
  have t := congrArg ProbabilityMeasure.toMeasure h
  change (uniformImage b (fun _ => (0 : J → ℝ)) : Measure (J → ℝ)).map (fun _ => 0) = _ at t
  rw [Measure.map_const,measure_univ,one_smul] at t
  exact t.symm

theorem point_along (Z : ℕ → B.Parts) : AlongIndependent D E (pointProfile D E) Z := by
  apply ae_of_all
  intro ω
  refine ⟨fun _ _ => 0,tendsto_const_nhds.congr ?_⟩
  intro n
  funext k i
  apply Subtype.ext
  exact (constant_uniform ((Z n).fresh_total D E k i)).symm

theorem second_pair (X N : Profiles D E) :
    transform D E (appendLaw D E X N) Prod.snd continuous_snd = N := by
  funext k i
  apply Subtype.ext
  change ((((X k i : Measure (Fin (card (region D E k i)) → ℝ)).prod (N k i : Measure (Fin (card (region D E k i)) → ℝ))).map Independent.zip).map
    (coordinates Prod.snd)) = _
  rw [Measure.map_map (cont_coordinates (p := (Prod.snd : ℝ × ℝ → ℝ)) (J := Fin (card (region D E k i))) continuous_snd).measurable zip_cont.measurable]
  change (((X k i : Measure (Fin (card (region D E k i)) → ℝ)).prod (N k i : Measure (Fin (card (region D E k i)) → ℝ))).map Prod.snd) = _
  rw [Measure.map_snd_prod,measure_univ,one_smul]
  rfl

theorem field_along (Z : ℕ → B.Parts) (g : StrictMono fun n => (Z n).N)
    (W : Process D) (w : W.Gaussian) :
    (∀ l η : ℝ, 0 < η → W.Eigen (D.imEntry l η) → AlongIndependent D E (profile D E W) Z) ∧
    (∀ l : ℝ, D.IsRegular l → W.Eigen (D.covariance l) →
      AlongIndependent D E (profile D E W) Z) := by
  have h := independent_smoothing D E _ Z g (point_along D E Z)
  have step (e : AlongIndependent D E (appendLaw D E (pointProfile D E) (profile D E W)) Z) :
      AlongIndependent D E (profile D E W) Z := by
    apply (ordinary_iff_independent D E _ Z g).mp
    have v := ordinary_map D E _ Z Prod.snd continuous_snd
      ((ordinary_iff_independent D E _ Z g).mpr e)
    rwa [second_pair] at v
  exact ⟨fun l η p m => step (h.1 l η p W w m),fun l r m => step (h.2 l r W w m)⟩

end Types.Parts
end GaussianWave

end

/-! A separate multiplier for each type. The same change at each
finite vertex commutes with the random observation on the cover. -/
noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Filter Set Topology Types.Parts
open Counting Config Config.Numbering Sampling Fintype
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
attribute [local instance] Process.discrete Process.discrete_single
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} (X : Process D) (c : I → ℝ)

def TypedTree.reweight (D : TypedTree B V) (c : I → ℝ) (z : V → ℝ) (x : V) :=
  c (D.ty x) * z x

theorem TypedTree.reweight_measurable (D : TypedTree B V) :
    Measurable (D.reweight c) :=
  measurable_pi_lambda _ fun x => measurable_const.mul (measurable_pi_apply x)

def Process.byType : Process D where
  μ := X.μ.map (D.reweight c)
  prob := Measure.isProbabilityMeasure_map (D.reweight_measurable c).aemeasurable
  invariant e h := by
    have t : restrictLabels e ∘ D.reweight c = D.reweight c ∘ restrictLabels e := by
      funext z x
      change c (D.ty (e x)) * z (e x) = c (D.ty x) * z (e x)
      rw [h]
    rw [Measure.map_map (measurable_restrictLabels e) (D.reweight_measurable c),
      t,← Measure.map_map (D.reweight_measurable c) (measurable_restrictLabels e),
      X.invariant e h]

namespace Types.Parts
variable (D : TypedTree B V) (E : Expanding B) (k : ℕ) (i : I)

def multiplyMark (z : Vec (card (region D E k i))) (j : Fin (card (region D E k i))) :=
  c (D.ty (orderOfSet (region D E k i) j)) * z j

theorem multiply_cont : Continuous (multiplyMark c D E k i) :=
  continuous_pi fun j => continuous_const.mul (continuous_apply j)

theorem multiply_profile (Y : Process D) :
    profile D E (Y.byType c) k i =
      (profile D E Y k i).map (multiply_cont c D E k i).measurable.aemeasurable := by
  apply Subtype.ext
  change regionLaw (Y.byType c) (region D E k i) =
    (regionLaw Y (region D E k i)).map (multiplyMark c D E k i)
  rw [reg_eq,reg_eq,Process.byType,Measure.map_map (measurable_restrictLabels _)
    (D.reweight_measurable c),Measure.map_map (multiply_cont c D E k i).measurable
    (measurable_restrictLabels _)]
  rfl

theorem multiply_reads (P : B.Parts) (g : Shuffle P.color) (f : P.Site → ℝ) :
    (P.readAll D E g f k i).map (multiply_cont c D E k i).measurable.aemeasurable =
      P.readAll D E g (fun v => c v.1 * f v) k i := by
  apply (map_uniform (P.fresh_total D E k i) (readBall g D E k i f)
    (multiply_cont c D E k i)).trans
  apply congrArg (uniformImage (P.fresh_total D E k i))
  funext s j
  let C := markedCover g (P.chart D ⟨i,s.1⟩ (D.root_type E i))
    (P.expandTable D E k i s.2)
  let y := orderOfSet (region D E k i) j
  change c (D.ty y) * f (C.map y) = c (C.map y).1 * f (C.map y)
  rw [(C.chart y).typed]
  rfl

end Types.Parts

theorem Process.scale_types (E : Expanding B) (Z : ℕ → B.Parts)
    (a : AlongIndependent D E (profile D E X) Z) :
    AlongIndependent D E (profile D E (X.byType c)) Z := by
  filter_upwards [a] with ω t
  obtain ⟨f,h⟩ := t
  refine ⟨fun n v => c v.1 * f n v,tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun i => ?_⟩
  rw [multiply_profile]
  have u := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h k) i
  refine ((ProbabilityMeasure.continuous_map
    (multiply_cont c D E k i)).continuousAt.tendsto.comp u).congr ?_
  intro n
  exact multiply_reads c D E k i _ _ _

end GaussianWave

end

/-! At energy zero any multiplier constant on the neighbors
of each vertex preserves the equation. -/
noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Filter Set Topology Types.Parts
open Counting Config Config.Numbering Sampling Fintype
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
attribute [local instance] Process.discrete Process.discrete_single
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} (X : Process D) (c : I → ℝ)

namespace Process
theorem byType_solution (M : X.CenteredSolution 0)
    (t : ∀ a, ∃ b : ℝ, ∀ i, c (B.dst a i) = b) :
    (X.byType c).CenteredSolution 0 where
  centered x := by
    change (∫ z, z x ∂X.μ.map (D.reweight c)) = 0
    rw [integral_map (D.reweight_measurable c).aemeasurable
      (measurable_pi_apply x).aestronglyMeasurable]
    change (∫ z, c (D.ty x) * z x ∂X.μ) = 0
    rw [integral_const_mul,M.centered,mul_zero]
  square x :=
    (memLp_map_measure_iff (measurable_pi_apply x).aestronglyMeasurable
      (D.reweight_measurable c).aemeasurable).mpr ((M.square x).const_mul _)
  equation := by
    haveI := D.countable
    apply ae_all_iff.mpr
    intro x
    have h : MeasurableSet {z : V → ℝ | (∑ i, z (D.nbr x i)) = 0 * z x} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    apply (ae_map_iff (D.reweight_measurable c).aemeasurable h).mpr
    obtain ⟨b,u⟩ := t (D.ty x)
    filter_upwards [M.equation] with z hz
    simp only [TypedTree.reweight,D.nbr_ty,u,← Finset.mul_sum,hz x,zero_mul,mul_zero]

theorem byType_kernel (x y : V) :
    (X.byType c).secondKernel x y = c (D.ty x) * c (D.ty y) * X.secondKernel x y := by
  unfold secondKernel byType
  rw [integral_map (D.reweight_measurable c).aemeasurable
    ((measurable_pi_apply x).mul (measurable_pi_apply y)).aestronglyMeasurable,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold TypedTree.reweight
  ring

theorem dilate_kernel (s : ℝ) (x y : V) :
    (X.dilate s).secondKernel x y = s * s * X.secondKernel x y :=
  X.byType_kernel (fun _ => s) x y

theorem zero_class (a : I) (h : c a = 0) :
    ∀ᵐ z ∂(X.byType c).μ, ∀ x, D.ty x = a → z x = 0 := by
  haveI := D.countable
  apply ae_all_iff.mpr
  intro x
  apply ae_all_iff.mpr
  intro e
  apply (ae_map_iff (D.reweight_measurable c).aemeasurable
    (measurableSet_eq_fun (measurable_pi_apply x) measurable_const)).mpr
  filter_upwards with z
  simp [TypedTree.reweight,h,e]

end Process
end GaussianWave

end

/-! A genuine typical centered Gaussian eigenprocess at a regular
zero need not have the wave covariance even up to a scalar. -/
noncomputable section
namespace GaussianWave
open MeasureTheory ProbabilityTheory Filter Set Topology Types.Parts
open Counting Config Config.Numbering Sampling Fintype
open scoped Classical
attribute [local instance 2000] Types.Parts.shFinite
attribute [local instance] Process.discrete Process.discrete_single
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
  {D : TypedTree B V} (X : Process D) (c : I → ℝ)

theorem bipartite_zero_process (D : TypedTree B V) (E : Expanding B)
    (h : D.IsRegular 0) (a : B.BipartiteTypes) :
    ∃ Z : Process D, Z.IndependentTypical E ∧ Z.CenteredSolution 0 ∧ Z.Gaussian ∧
      (∀ U : ℕ → B.Parts, StrictMono (fun n => (U n).N) →
        AlongIndependent D E (profile D E Z) U) ∧
      (∃ x y, D.graph.Adj x y ∧ Z.secondKernel x x = 0 ∧ 0 < Z.secondKernel y y) ∧
      (∀ b : ℝ, ¬ ∀ x y, Z.secondKernel x y = b * D.covariance 0 x y) ∧
      (∀ Y : Process D, Y.Eigen (D.covariance 0) → ∀ s : ℝ,
        Z.μ ≠ ((Y.unitWave E).dilate s).μ) := by
  obtain ⟨P,t⟩ := a
  obtain ⟨Y,⟨g,m⟩,_⟩ := h.unique_wave E
  let c (i : I) : ℝ := if P i then 0 else 1
  let Z := Y.byType c
  have v (i : I) : ∃ b : ℝ, ∀ j, c (B.dst i j) = b := by
    refine ⟨if P i then 1 else 0,fun j => ?_⟩
    by_cases b : P i
    · simp [c,b,(t i j).mp b]
    simp [c,b,not_not.mp (mt (t i j).mpr b)]
  have z := Y.byType_solution c (m.centered_solution E h) v
  have u (U : ℕ → B.Parts) (q : StrictMono fun n => (U n).N) :
      AlongIndependent D E (profile D E Z) U :=
    Y.scale_types c E U ((field_along D E U q Y g).2 _ h m)
  have p : Z.IndependentTypical E := ⟨enumerate E,increasing E,u _ (increasing E)⟩
  have w : Z.Gaussian := Z.typical_gaussian E h ((Z.independent_iff_fresh E).mp p) z
  have s (x : V) : Z.secondKernel x x = c (D.ty x) * c (D.ty x) * D.covariance 0 x x := by
    rw [show Z = Y.byType c from rfl,Y.byType_kernel,Process.secondKernel,m.kernel]
  have b : ∃ x y : V, D.graph.Adj x y ∧ P (D.ty x) ∧ ¬P (D.ty y) := by
    obtain ⟨x⟩ := D.tree.isConnected.nonempty
    let j : Fin (B.deg (D.ty x)) := ⟨0,by have := E.min_degree (D.ty x); omega⟩
    have f : P (D.ty x) ↔ ¬P (D.ty (D.nbr x j)) := by rw [D.nbr_ty]; exact t _ _
    by_cases d : P (D.ty x)
    · exact ⟨_,_,D.nbr_adj x j,d,f.mp d⟩
    exact ⟨_,_,(D.nbr_adj x j).symm,not_not.mp (mt f.mpr d),d⟩
  obtain ⟨x,y,r,t₁,t₂⟩ := b
  have sk : D.StarKernel (h.2.data.boundary E) (D.covariance 0) := h.star_kernel E
  have d : Z.secondKernel x x = 0 := by rw [s]; simp [c,t₁]
  have e : 0 < Z.secondKernel y y := by
    rw [s]
    simpa [c,t₂] using sk.positive E y
  have j (b : ℝ) : ¬ ∀ x y, Z.secondKernel x y = b * D.covariance 0 x y := by
    intro f
    have k := (mul_eq_zero.mp ((f x x).symm.trans d)).resolve_right
      (sk.positive E x).ne'
    rw [f,k,zero_mul] at e
    exact lt_irrefl _ e
  refine ⟨Z,p,z,w,u,⟨x,y,r,d,e⟩,j,?_⟩
  intro W m' b same
  let q := (Real.sqrt (W.rootSecond E))⁻¹
  apply j (b*b*(q*q))
  intro i k
  have eq : Z.secondKernel i k = ((W.unitWave E).dilate b).secondKernel i k := by
    rw [Process.secondKernel,Process.secondKernel,same]
  rw [eq,Process.dilate_kernel,Process.unitWave,Process.dilate_kernel,Process.secondKernel,
    m'.kernel,← mul_assoc]

theorem Biregular.Data.zero_example {C : Types Bool} (b : Biregular.Data C)
    (d : C.deg false = C.deg true) (D : TypedTree C V) :
    D.IsRegular 0 ∧ b.expanding.exceptions = {0} ∧
      ∃ Z : Process D, Z.IndependentTypical b.expanding ∧ Z.CenteredSolution 0 ∧ Z.Gaussian ∧
        (∃ x y, D.graph.Adj x y ∧ Z.secondKernel x x = 0 ∧ 0 < Z.secondKernel y y) ∧
        (∀ s : ℝ, ¬ ∀ x y, Z.secondKernel x y = s * D.covariance 0 x y) := by
  have a : C.BipartiteTypes := by
    refine ⟨fun i => i = true,fun i j => ?_⟩
    rw [b.cross]
    cases i <;> simp
  have u : ∀ i, 3 ≤ C.deg i := by
    intro i
    cases i
    · rw [d]
      exact b.large
    exact b.large
  have r := b.at_zero d D
  obtain ⟨Z,p,t,w,_,x,n,_⟩ := bipartite_zero_process D b.expanding r a
  exact ⟨r,b.expanding.exceptions_bipartite u a,Z,p,t,w,x,n⟩

end GaussianWave

end
