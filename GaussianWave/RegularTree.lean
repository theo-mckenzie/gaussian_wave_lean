import GaussianWave.RegularEnergy
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# An explicit infinite cubic tree

Root 0 has children 1, 2, 3. Every positive vertex x has children
2x + 2 and 2x + 3. A cycle would have two smaller neighbors at its
maximum, contradicting the uniqueness of the parent.
-/

noncomputable section
namespace GaussianWave.Cubic
open SimpleGraph SimpleGraph.Walk

def B : Types Unit where
  deg _ := 3
  dst _ _ := ()
  w _ := 1
  positive _ := by norm_num
  normalized := by simp
  balance := by intro a b; cases a; cases b; rfl

theorem expanding : Expanding B where
  min_degree _ := by exact Nat.le_succ 2
  branch := ⟨(), by decide⟩
  connected := by intro a b; cases a; cases b; exact .refl

def parent (x : ℕ) := x / 2 - 1

def graph : SimpleGraph ℕ where
  Adj x y := (x < y ∧ parent y = x) ∨ (y < x ∧ parent x = y)
  symm := fun _ _ h => h.symm
  loopless := by intro x; simp

theorem reachable (x : ℕ) : graph.Reachable x 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x = 0
    · subst x; exact Reachable.rfl
    have hp : parent x < x := by unfold parent; omega
    have ha : graph.Adj x (parent x) := Or.inr ⟨hp,rfl⟩
    exact ha.reachable.trans (ih _ hp)

theorem acyclic : graph.IsAcyclic := by
  intro x p hc
  have hn : p.support.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr (start_mem_support _)⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image _ id hn
  have hm := List.mem_toFinset.mp hr
  let q := p.rotate hm
  have hq : q.IsCycle := hc.rotate hm
  have lower {u} (ha : graph.Adj r u) (hu : u ∈ q.support) : u = parent r := by
    have he : u ∈ p.support := by
      rw [← mem_verts_toSubgraph, ← p.toSubgraph_rotate hm]
      exact q.mem_verts_toSubgraph.mpr hu
    have le : u ≤ r := hmax u (List.mem_toFinset.mpr he)
    exact (ha.resolve_left (fun h => (not_lt.mpr le) h.1)).2.symm
  exact hq.snd_ne_penultimate
    ((lower (adj_snd hq.not_nil) (q.getVert_mem_support 1)).trans
      (lower (adj_penultimate hq.not_nil).symm (q.getVert_mem_support _)).symm)

def neighbor (x : ℕ) : Fin 3 → ℕ := ![if x = 0 then 1 else parent x, 2*x+2, 2*x+3]

theorem adjacent (x : ℕ) (i : Fin 3) : graph.Adj x (neighbor x i) := by
  fin_cases i <;> simp [neighbor, graph, parent] <;> first | omega | split_ifs <;> omega

theorem injective (x : ℕ) : Function.Injective (neighbor x) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [neighbor, parent] <;> first | omega | split_ifs <;> omega

theorem onto (x y : ℕ) (h : graph.Adj x y) : ∃ i, neighbor x i = y := by
  have he : neighbor x 0 = y ∨ neighbor x 1 = y ∨ neighbor x 2 = y := by
    simp [neighbor, graph, parent] at h ⊢
    split_ifs <;> omega
  rcases he with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

def slots (x : ℕ) : Fin 3 ≃ graph.neighborSet x :=
  Equiv.ofBijective (fun i => ⟨neighbor x i, adjacent x i⟩) (by
    constructor
    · exact fun _ _ h => injective x (congrArg Subtype.val h)
    · rintro ⟨y,h⟩
      obtain ⟨i,hi⟩ := onto x y h
      exact ⟨i, Subtype.ext hi⟩)

def tree : TypedTree B ℕ where
  graph := graph
  tree := ⟨⟨fun x y => (reachable x).trans (reachable y).symm⟩, acyclic⟩
  ty _ := ()
  slots {x _a} _ := slots x
  slot_type _ _ := rfl

end GaussianWave.Cubic

end

/-!
# The regular band of a one-type tree

Positive imaginary part selects a single solution of the quadratic
cavity equation. A uniform lower bound on the imaginary part of the
second factor gives convergence without choosing a complex square root.
-/

noncomputable section
namespace GaussianWave.Band
open Filter Set Topology

variable {d l : ℝ} {h : ℂ}

/-- d counts the forward neighbors, so the total degree is d+1. -/
def root (d l : ℝ) : ℂ :=
  (-(l:ℂ) + (Real.sqrt (4*d-l^2) : ℂ) * Complex.I) / (2*(d:ℂ))

theorem root_im (hd : 0 < d) (hl : l^2 < 4*d) : 0 < (root d l).im := by
  unfold root
  rw [show (2:ℂ)*d = ((2*d:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add,
    Complex.mul_I_im, Complex.ofReal_re]
  exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hl)) (by positivity)

theorem root_eq (hd : 0 < d) (hl : l^2 < 4*d) :
    root d l * (-(l:ℂ) - d * root d l) = 1 := by
  have hr : (Real.sqrt (4*d-l^2) : ℂ)^2 = 4*(d:ℂ) - (l:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hl.le)
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold root
  field_simp
  ring_nf
  rw [Complex.I_sq, mul_comm d (4:ℝ), hr]
  ring

theorem interior (hd : 0 < d) (hp : 0 < h.im)
    (hq : h * (-(l:ℂ) - (d:ℂ) * h) = 1) : l^2 < 4*d := by
  have e := congrArg Complex.re hq
  have f := congrArg Complex.im hq
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    zero_mul, add_zero, sub_zero, neg_zero] at e f
  have hz : h.im * (l + 2*d*h.re) = 0 := by linear_combination -f
  have hr := (mul_eq_zero.mp hz).resolve_left hp.ne'
  have he : l^2 + (2*d*h.im)^2 = 4*d := by
    linear_combination 4*d*e + (l+2*d*h.re)*hr
  linarith [sq_pos_of_pos (show 0 < 2*d*h.im by positivity)]

theorem bound {t : ℝ} (hd : 0 < d) (hl : l^2 < 4*d) (ht : 0 < t)
    (hp : 0 < h.im) (hq : h * (-spectralPoint l t - d * h) = 1) :
    ‖h - root d l‖ ≤ t * ‖root d l‖ / (d * (root d l).im) := by
  let k := root d l
  let b := spectralPoint l t + d * (h + k)
  have hk : 0 < k.im := root_im hd hl
  have hb : d * k.im ≤ ‖b‖ := by
    apply le_trans _ ((le_abs_self _).trans (Complex.abs_im_le_norm b))
    simp only [b, Complex.add_im, spectral_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, add_zero]
    nlinarith
  have e : (h-k)*b = (l-spectralPoint l t)*k := by
    have hr : k * (-(l:ℂ) - d * k) = 1 := root_eq hd hl
    unfold b
    linear_combination hr - hq
  apply (le_div_iff₀ (mul_pos hd hk)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left hb (norm_nonneg (h-k)))
  rw [← norm_mul, e, norm_mul]
  simp [k, spectralPoint, abs_of_pos ht]

theorem converge {f : ℝ → ℂ} (hd : 0 < d) (hl : l^2 < 4*d)
    (hp : ∀ t, 0 < t → 0 < (f t).im)
    (hq : ∀ t, 0 < t → f t * (-spectralPoint l t - d * f t) = 1) :
    Tendsto f (𝓝[>] 0) (𝓝 (root d l)) := by
  have hs : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (hs.mul_const ‖root d l‖).div_const (d * (root d l).im)
  rw [zero_mul, zero_div] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact bound hd hl ht (hp t ht) (hq t ht)

variable {V : Type*} {B : Types Unit} {D : TypedTree B V} {x y : V}

def forward (B : Types Unit) : ℝ := ↑(B.deg () - 1)

theorem forward_pos (E : Expanding B) : 0 < forward B := by
  have h := E.min_degree ()
  unfold forward
  exact_mod_cast (show 0 < B.deg () - 1 by omega)

theorem deleted {w : ℂ} {G : V → V → ℂ} {F : V → V → V → ℂ} (R : D.Resolvents w G F)
    (ha : D.graph.Adj x y) :
    F x y y * (-w - forward B * F x y y) = 1 := by
  obtain ⟨i, hi⟩ := D.nbr_onto ha.symm
  have e := R.deleted y i
  rw [hi] at e
  have h (j) : F y (D.nbr y j) (D.nbr y j) = F x y y :=
    R.cavity_type (D.nbr_adj _ _) ha (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  simp only [h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  simpa only [forward, Complex.ofReal_natCast, show D.ty y = () by rfl] using e

theorem cavity_limit (E : Expanding B) (hl : l^2 < 4 * forward B) (ha : D.graph.Adj x y) :
    Tendsto (fun t => D.column (D.cone x y) (spectralPoint l t) y y)
      (𝓝[>] 0) (𝓝 (root (forward B) l)) := by
  apply converge (forward_pos E) hl
  · intro t ht
    exact D.diagonal_positive _ (by simpa using ht) _
  · intro t ht
    exact deleted (D.columns (by simpa using ht)) ha

theorem diagonal_limit (E : Expanding B) (hl : l^2 < 4 * forward B) (x : V) :
    Tendsto (fun t => D.column univ (spectralPoint l t) x x) (𝓝[>] 0)
      (𝓝 ((-(l:ℂ) - (B.deg () : ℂ) * root (forward B) l)⁻¹)) := by
  have s := tendsto_finset_sum Finset.univ
    (fun i _ => cavity_limit (D := D) (x := x) (y := D.nbr x i) E hl (D.nbr_adj x i))
  have e := (spectral_boundary l).neg.sub s
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  have hn : -(l:ℂ) - (B.deg () : ℂ) * root (forward B) l ≠ 0 := by
    have hd : 0 < (B.deg () : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) (E.min_degree ())
    have hi := mul_pos hd (root_im (forward_pos E) hl)
    intro h
    have he := congrArg Complex.im h
    apply hi.ne'
    simpa only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, Complex.zero_im, zero_mul, add_zero, neg_zero,
      zero_sub, neg_eq_zero] using he
  apply (e.inv₀ hn).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hw : 0 < (spectralPoint l t).im := by simpa using ht
  exact (eq_inv_of_mul_eq_one_left ((D.columns hw).diagonal x)).symm

theorem necessary (E : Expanding B) (R : D.IsRegular l) : l^2 < 4 * forward B := by
  obtain ⟨x⟩ := D.tree.isConnected.nonempty
  let i : Fin (B.deg (D.ty x)) := ⟨0,lt_of_lt_of_le (by decide) (E.min_degree _)⟩
  let y := D.nbr x i
  have ha : D.graph.Adj x y := D.nbr_adj x i
  obtain ⟨h, hh, hp⟩ := R.2.cavity x y ha
  apply interior (forward_pos E) hp
  apply tendsto_nhds_unique_of_eventuallyEq
    (hh.mul ((spectral_boundary l).neg.sub (hh.const_mul (forward B : ℂ)))) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact deleted (D.columns (by simpa using ht)) ha

theorem regular_band (E : Expanding B) : D.IsRegular l ↔ l^2 < 4 * forward B := by
  refine ⟨necessary E, fun h => (TypedTree.regular_iff E).mpr ⟨?_, ?_⟩⟩
  · exact fun x => ⟨_, diagonal_limit E h x⟩
  · exact fun _ _ ha => ⟨_, cavity_limit E h ha, root_im (forward_pos E) h⟩

end GaussianWave.Band

end

/-!
# Concrete tests of Section 5 on the infinite cubic tree
-/

noncomputable section
namespace GaussianWave.Cubic
open Filter Set Topology

theorem regular (l : ℝ) : tree.IsRegular l ↔ l^2 < 8 := by
  rw [Band.regular_band expanding]
  norm_num [Band.forward, B]

theorem at_zero : tree.IsRegular 0 := (regular 0).mpr (by norm_num)

theorem not_endpoint : ¬ tree.IsRegular (Real.sqrt 8) := by
  rw [regular, Real.sq_sqrt (by norm_num)]
  exact lt_irrefl _

theorem not_exterior : ¬ tree.IsRegular 3 := by rw [regular]; norm_num

theorem variance (x : ℕ) : tree.covariance 0 x x = Real.sqrt 2 / 3 := by
  have h := Band.diagonal_limit (D := tree) (l := 0) expanding
    ((Band.regular_band expanding).mp at_zero) x
  have e : (-(0:ℂ) - (B.deg () : ℂ) * Band.root (Band.forward B) 0)⁻¹ =
      (Real.sqrt 2 : ℂ)/3 * Complex.I := by
    symm
    apply eq_inv_of_mul_eq_one_left
    have hr : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8:ℝ) = 2^2*2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hq : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    norm_num [Band.root, Band.forward, B, hr]
    ring_nf
    rw [Complex.I_sq, hq]
    norm_num
  have i := Complex.continuous_im.continuousAt.tendsto.comp h
  unfold TypedTree.covariance
  change limUnder _ _ = _
  rw [show (-(↑(0:ℝ) : ℂ) - (B.deg () : ℂ) * Band.root (Band.forward B) 0)⁻¹ =
    (Real.sqrt 2 : ℂ)/3 * Complex.I by simpa only [Complex.ofReal_zero] using e] at i
  simpa [Function.comp_def] using i.limUnder_eq

/-- At energy zero, existence and optimality with no spectral hypotheses. -/
theorem maximum :
    ∃ Y : Process tree, Y.Gaussian ∧ Y.Eigen (tree.covariance 0) ∧
      Y.FiniteStars (expanding.frames 0) ∧
      ∀ X : Process tree, X.Eigen (tree.covariance 0) → X.FiniteStars (expanding.frames 0) →
      X.delta expanding (expanding.frames 0) ≤ Y.delta expanding (expanding.frames 0) ∧
      (X.delta expanding (expanding.frames 0) = Y.delta expanding (expanding.frames 0) ↔
        X.SameStars Y) := section_five_of_regular expanding at_zero

end GaussianWave.Cubic

end

/-!
# Balanced two-law mixtures

The bounded-test variational characterization gives convexity of
relative entropy, hence finite differential entropy of mixtures with
finite second moments.
-/

noncomputable section
namespace GaussianWave
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ ν γ : Measure Ω}

def blend (μ ν : Measure Ω) : Measure Ω :=
  (2:ℝ≥0∞)⁻¹ • μ + (2:ℝ≥0∞)⁻¹ • ν

instance blend_prob [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (blend μ ν) where
  measure_univ := by simp [blend, ENNReal.inv_two_add_inv_two]

theorem blend_map {f : Ω → Ω'} (hf : Measurable f) :
    (blend μ ν).map f = blend (μ.map f) (ν.map f) := by
  rw [blend, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul]
  rfl

theorem integrable_blend {f : Ω → ℝ} (h : Integrable f μ) (k : Integrable f ν) :
    Integrable f (blend μ ν) :=
  (h.smul_measure (by simp : (2:ℝ≥0∞)⁻¹ ≠ ∞)).add_measure (k.smul_measure (by simp))

theorem integral_blend {f : Ω → ℝ} (h : Integrable f μ) (k : Integrable f ν) :
    (∫ x, f x ∂blend μ ν) = ((∫ x, f x ∂μ) + (∫ x, f x ∂ν)) / 2 := by
  rw [blend, integral_add_measure (h.smul_measure (by simp)) (k.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure]
  norm_num
  ring

theorem FiniteCost.blend_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure γ] (h : FiniteCost μ γ) (k : FiniteCost ν γ) :
    FiniteCost (blend μ ν) γ ∧ cost (blend μ ν) γ ≤ (cost μ γ + cost ν γ) / 2 := by
  apply cost_of_tests
  · intro s hs
    simp [blend, h.ac hs, k.ac hs]
  intro φ hφ
  unfold gain
  rw [integral_blend (hφ.integrable μ) (hφ.integrable ν)]
  have a := h.bound hφ
  have b := k.bound hφ
  unfold gain at a b
  linarith

theorem FiniteEntropy.blend_finite {d : ℕ} {α β : Measure (Vec d)}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] (h : FiniteEntropy α) (k : FiniteEntropy β)
    (A : SecondMoment α) (B : SecondMoment β) : FiniteEntropy (blend α β) := by
  have s : SecondMoment (blend α β) := integrable_blend A B
  haveI := normal_prob d zero_lt_one
  have g := normal_spherical d zero_lt_one
  have hr := Real.toNNReal_pos.mpr (show (0:ℝ) < 1 from zero_lt_one)
  exact (s.cost_iff g hr).mp (((A.cost_iff g hr).mpr h).blend_bound
    ((B.cost_iff g hr).mpr k)).1

end GaussianWave

end

/-!
# A strict competitor at every regular energy

Multiply the entire field by a single independent scalar, equally
likely to be 1/5 or 7/5. Its second moment is 1, its first moment 4/5.
The change preserves all eigenvector moments and type invariance,
while the first absolute moment distinguishes each star from the wave.
-/

noncomputable section
namespace GaussianWave.Process
open Matrix MeasureTheory ProbabilityTheory Filter Set Topology

variable {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T} {D : TypedTree B V}
    {l : ℝ} {C : Boundary B l} {K : V → V → ℝ} (X : Process D)

theorem restrict_scale {ι : Type*} (v : ι → V) (c : ℝ) :
    (scaleLaw X.μ c).map (restrictLabels v) = scaleLaw (X.μ.map (restrictLabels v)) c := by
  unfold scaleLaw
  rw [Measure.map_map (measurable_restrictLabels _) (measurable_const_smul _),
    Measure.map_map (measurable_const_smul _) (measurable_restrictLabels _)]
  rfl

def varied : Process D where
  μ := blend (scaleLaw X.μ (1/5)) (scaleLaw X.μ (7/5))
  prob := inferInstance
  invariant e he := by
    rw [blend_map (measurable_restrictLabels _), X.restrict_scale, X.restrict_scale,
      X.invariant e he]

theorem varied_integral (f : (V → ℝ) → ℝ) (hf : Measurable f) (hi : Integrable f X.μ)
    (p : ℝ → ℝ) (hp : ∀ (c : ℝ) (z : V → ℝ), f (c • z) = p c * f z) :
    (∫ z, f z ∂X.varied.μ) = ((p (1/5) + p (7/5))/2) * (∫ z, f z ∂X.μ) := by
  have h (c : ℝ) : Integrable f (scaleLaw X.μ c) := by
    rw [scaleLaw, integrable_map_measure hf.aestronglyMeasurable
      (measurable_const_smul _).aemeasurable]
    simpa only [Function.comp_def, hp] using hi.const_mul (p c)
  have e (c : ℝ) : (∫ z, f z ∂scaleLaw X.μ c) = p c * ∫ z, f z ∂X.μ := by
    rw [scaleLaw, integral_map (measurable_const_smul _).aemeasurable hf.aestronglyMeasurable]
    simp_rw [hp, integral_const_mul]
  rw [varied, integral_blend (h _) (h _), e, e]
  ring

variable (E : Expanding B) (H : D.StarKernel C K) (M : X.Eigen K)
include E H M

theorem varied_eigen : X.varied.Eigen K where
  centered v := by
    have hi := (X.square E H M v).integrable (by norm_num)
    rw [X.varied_integral _ (measurable_pi_apply _) hi id (by intros; rfl), M.centered, mul_zero]
  kernel v w := by
    have hi : Integrable (fun z => z v * z w) X.μ :=
      (X.square E H M v).integrable_mul (X.square E H M w)
    rw [X.varied_integral _ ((measurable_pi_apply _).mul (measurable_pi_apply _)) hi
      (fun c => c^2) (by intro c z; simp only [Pi.smul_apply, smul_eq_mul]; ring), M.kernel]
    norm_num

theorem varied_finite (F : Frames B l) (h : X.FiniteStars F) : X.varied.FiniteStars F := by
  intro x
  let A := (F (D.ty x)).Uᵀ
  let μ := (X.starLaw (x := x) rfl).map A.mulVec
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map
    (continuous_applyMatrix A).measurable.aemeasurable
  have s : SecondMoment μ := ((X.star_cov E H M (x := x) rfl).map A).second
  have k : FiniteEntropy μ := h x
  have e : X.varied.starLaw (x := x) rfl =
      blend (scaleLaw (X.starLaw (x := x) rfl) (1/5))
        (scaleLaw (X.starLaw (x := x) rfl) (7/5)) := by
    unfold starLaw varied
    rw [blend_map (measurable_restrictLabels _), X.restrict_scale, X.restrict_scale]
  rw [e, blend_map (continuous_applyMatrix _).measurable, scale_project, scale_project]
  exact (k.scale (by norm_num)).1.blend_finite (k.scale (by norm_num)).1 (s.scale _) (s.scale _)

theorem varied_distinct (x : V) :
    X.varied.starLaw (x := x) rfl ≠ X.starLaw (x := x) rfl := by
  have hi := (X.square E H M x).integrable (by norm_num)
  have hn : (∫ z, |z x| ∂X.μ) ≠ 0 := by
    intro h
    have e := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun z : V → ℝ => abs_nonneg (z x)) hi.abs).mp h
    have hz : (fun z => z x * z x) =ᵐ[X.μ] 0 := by
      filter_upwards [e] with z hz
      change |z x| = 0 at hz
      simp [abs_eq_zero.mp hz]
    apply (H.positive E x).ne'
    rw [← M.kernel, integral_congr_ae hz]
    simp
  have hv := X.varied_integral (fun z => |z x|) (measurable_pi_apply _).abs hi.abs
    abs (fun _ _ => abs_mul _ _)
  intro he
  have eq := congrArg (fun ν : Measure (Labels (B.deg (D.ty x))) => ∫ z, |z none| ∂ν) he
  dsimp only [starLaw] at eq
  rw [integral_map (measurable_restrictLabels _).aemeasurable
        (measurable_pi_apply _).abs.aestronglyMeasurable,
      integral_map (measurable_restrictLabels _).aemeasurable
        (measurable_pi_apply _).abs.aestronglyMeasurable] at eq
  change (∫ z, |z x| ∂X.varied.μ) = (∫ z, |z x| ∂X.μ) at eq
  rw [eq] at hv
  norm_num at hv
  exact hn (by linarith)

theorem varied_strict (F : Frames B l) (G : X.Gaussian) :
    X.varied.Eigen K ∧ X.varied.FiniteStars F ∧ X.varied.delta E F < X.delta E F := by
  have m := X.varied_eigen E H M
  have h := X.varied_finite E H M F (X.wave_finite E F H M G)
  obtain ⟨x⟩ := D.tree.isConnected.nonempty
  have c := X.varied.star_comparison X E F H m M G h
  exact ⟨m,h,lt_of_le_of_ne c.1 (fun e => X.varied_distinct E H M x (c.2.mp e x))⟩

end GaussianWave.Process

namespace GaussianWave
open Filter Set Topology

theorem strict_competitor {T V : Type*} [Fintype T] [DecidableEq T] {B : Types T}
    {D : TypedTree B V} {l : ℝ} (E : Expanding B) (h : D.IsRegular l) (F : Frames B l) :
    ∃ X Y : Process D, X.Eigen (D.covariance l) ∧ X.FiniteStars F ∧
      Y.Eigen (D.covariance l) ∧ Y.Gaussian ∧ Y.FiniteStars F ∧
      X.delta E F < Y.delta E F := by
  obtain ⟨Y,G,M,_,_⟩ := section_five_of_regular E h
  have hs : D.StarKernel (h.2.data.boundary E) (D.covariance l) := h.star_kernel E
  obtain ⟨m,f,c⟩ := Y.varied_strict E hs M F G
  exact ⟨Y.varied, Y, m, f, M, G, Y.wave_finite E F hs M G, c⟩

theorem Cubic.strict :
    ∃ X Y : Process Cubic.tree, X.Eigen (Cubic.tree.covariance 0) ∧
      X.FiniteStars (Cubic.expanding.frames 0) ∧ Y.Eigen (Cubic.tree.covariance 0) ∧
      Y.Gaussian ∧ Y.FiniteStars (Cubic.expanding.frames 0) ∧
      X.delta Cubic.expanding (Cubic.expanding.frames 0) <
      Y.delta Cubic.expanding (Cubic.expanding.frames 0) :=
  strict_competitor Cubic.expanding Cubic.at_zero _

end GaussianWave

end
