import GaussianWave.SpectralProjections
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Finite boundary exceptions of an algebraic Green’s function

An escaping branch would give the reciprocal polynomial a root at zero,
forcing its leading coefficient to vanish at the boundary point.
-/

noncomputable section
namespace GaussianWave.CavitySystem
open Polynomial Filter Topology Set Metric
open scoped Classical

variable {f : ℂ → ℂ}

theorem Branch.reversed (a : Branch f) :
    ∃ q : Two, q ≠ 0 ∧ ∀ z ∈ upper, atTwo (f z) z q = 0 := by
  obtain ⟨p,d,e⟩ := a.2
  refine ⟨Bivariate.swap p, (map_ne_zero_iff _ Bivariate.swap.injective).mpr d, ?_⟩
  intro z hz
  have t := Bivariate.aevalAeval_swap z (f z) p
  rw [coe_aevalAeval_eq_evalEval,coe_aevalAeval_eq_evalEval] at t
  rw [eval_two]
  exact t.trans ((eval_two z (f z) p).symm.trans (e z hz))

theorem outside_zeros {p : ℂ[X]} (h : p ≠ 0) :
    ∀ᶠ l : ℝ in cofinite, eval (l:ℂ) p ≠ 0 := by
  have e := (p.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn)
  filter_upwards [show ((Complex.ofReal ⁻¹' (↑p.roots.toFinset : Set ℂ))ᶜ) ∈
    (cofinite : Filter ℝ) by simpa [mem_cofinite] using e] with x hx
  exact fun t => hx (Multiset.mem_toFinset.mpr ((mem_roots h).mpr t))

def edgeValue (f : ℂ → ℂ) (l : ℝ) := limUnder (𝓝[upper] (l:ℂ)) f

theorem Branch.finite_limits (a : Branch f) :
    ∀ᶠ l : ℝ in cofinite, Tendsto f (𝓝[upper] (l:ℂ)) (𝓝 (edgeValue f l)) := by
  obtain ⟨q,d,e⟩ := a.reversed
  filter_upwards [outside_zeros (leadingCoeff_ne_zero.mpr d)] with l hl
  haveI : NeBot (𝓝[upper] (l:ℂ)) := (vertical_upper l).neBot
  by_cases h : ∃ c, MapClusterPt c (𝓝[upper] (l:ℂ)) f
  · obtain ⟨c,t⟩ := h
    rw [edgeValue,(a.extend t).limUnder_eq]
    exact a.extend t
  have u : Tendsto f (𝓝[upper] (l:ℂ)) (cocompact ℂ) := by
    intro s hs
    obtain ⟨K,hK,hKs⟩ := mem_cocompact.mp hs
    have m : ∀ᶠ z in 𝓝[upper] (l:ℂ), f z ∉ K := by
      by_contra! n
      obtain ⟨c,_,hc⟩ := hK.exists_mapClusterPt_of_frequently n
      exact h ⟨c,hc⟩
    exact m.mono fun z hz => hKs hz
  have v : Tendsto (fun z => (f z)⁻¹) (𝓝[upper] (l:ℂ)) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (by rwa [cobounded_eq_cocompact])
  have b : atTwo 0 (l:ℂ) q.reverse = 0 := by
    apply tendsto_nhds_unique ((continuous_two q.reverse).continuousAt.tendsto.comp
      (v.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      u.eventually (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz hn
    haveI := invertibleOfNonzero (show f z ≠ 0 from hn)
    exact (show atTwo (f z)⁻¹ z q.reverse = 0 by
      simpa only [invOf_eq_inv] using
        (eval₂_reverse_eq_zero_iff (evalRingHom z) (f z) q).mpr (e z hz)).symm
  exact (hl (by simpa only [atTwo,coe_eval₂RingHom,eval₂_at_zero,coeff_zero_reverse,
    coe_evalRingHom] using b)).elim

end GaussianWave.CavitySystem

end

/-!
# The conjugate and the imaginary part of a boundary branch

Use the ring of all functions on a set of real energies where the branch
has finite limits. Algebraicity over the polynomial ring is stable under
subtraction even though that function ring has zero divisors.
-/

noncomputable section
namespace GaussianWave.CavitySystem
open Polynomial Filter Topology Set Metric
open scoped Classical

open scoped ComplexConjugate

theorem conjugate_equation {g : ℝ → ℂ} {S : Set ℝ}
    (h : ∃ q : Two, q ≠ 0 ∧ ∀ l ∈ S, atTwo (g l) (l:ℂ) q = 0) :
    ∃ p : Two, p ≠ 0 ∧ ∀ l ∈ S, atTwo (conj (g l)) (l:ℂ) p = 0 := by
  obtain ⟨q,d,e⟩ := h
  refine ⟨q.map (mapRingHom (starRingEnd ℂ)),
    (Polynomial.map_eq_zero_iff (Polynomial.map_injective _ (starRingEnd ℂ).injective)).not.mpr d,?_⟩
  intro l hl
  have w : (evalRingHom (l:ℂ)).comp (mapRingHom (starRingEnd ℂ)) =
      (starRingEnd ℂ).comp (evalRingHom (l:ℂ)) := by
    apply RingHom.ext
    intro p
    change eval (l:ℂ) (p.map (starRingEnd ℂ)) = conj (eval (l:ℂ) p)
    rw [eval_map]
    simpa only [Complex.conj_ofReal] using eval₂_hom (p := p) (starRingEnd ℂ) (l:ℂ)
  simp only [atTwo,coe_eval₂RingHom,eval₂_map,w,← hom_eval₂]
  exact (congrArg conj (e l hl)).trans (map_zero _)

theorem difference_equation {g b : ℝ → ℂ} {S : Set ℝ}
    (h : ∃ q : Two, q ≠ 0 ∧ ∀ l ∈ S, atTwo (g l) (l:ℂ) q = 0)
    (k : ∃ p : Two, p ≠ 0 ∧ ∀ l ∈ S, atTwo (b l) (l:ℂ) p = 0) :
    ∃ r : Two, r ≠ 0 ∧ ∀ l ∈ S, atTwo (g l - b l) (l:ℂ) r = 0 := by
  let A : ℂ[X] →+* (S → ℂ) := Pi.ringHom fun l : S => evalRingHom (l.val:ℂ)
  letI : Algebra ℂ[X] (S → ℂ) := A.toAlgebra
  have m (q : Two) (u : S → ℂ) (l : S) :
      aeval u q l = atTwo (u l) (l.val:ℂ) q := by
    rw [aeval_def]
    exact hom_eval₂ q A (Pi.evalRingHom (fun _ : S => ℂ) l) u
  have z (u : ℝ → ℂ) (a : ∃ p : Two, p ≠ 0 ∧ ∀ l ∈ S, atTwo (u l) (l:ℂ) p = 0) :
      IsAlgebraic ℂ[X] (fun l : S => u l.val) := by
    obtain ⟨p,d,e⟩ := a
    exact ⟨p,d,funext fun l => (m p _ l).trans (e _ l.property)⟩
  obtain ⟨r,d,t⟩ := (z _ h).sub (z _ k)
  exact ⟨r,d,fun l hl => (m r _ ⟨l,hl⟩).symm.trans (congrFun t ⟨l,hl⟩)⟩

end GaussianWave.CavitySystem

end

/-!
# Stability of real boundary values away from finitely many points
-/

noncomputable section
namespace GaussianWave.CavitySystem
open Polynomial Filter Topology Set Metric
open scoped Classical

open scoped ComplexConjugate

theorem cofinite_near {P : ℝ → Prop} {x : ℝ} (h : ∀ᶠ y in cofinite, P y) (hx : P x) :
    ∀ᶠ y in 𝓝 x, P y :=
  isOpen_compl_iff.mpr (mem_cofinite.mp h).isClosed |>.mem_nhds
    (show x ∈ {y | P y}ᶜᶜ by simpa using hx) |>
    fun t => by simpa using t

variable {f : ℂ → ℂ}

theorem Branch.edge_equation (a : Branch f) :
    ∃ p : Two, p ≠ 0 ∧ ∀ᶠ l : ℝ in cofinite, atTwo (edgeValue f l) (l:ℂ) p = 0 := by
  obtain ⟨q,d,e⟩ := a.reversed
  refine ⟨q,d,?_⟩
  filter_upwards [a.finite_limits] with l hl
  haveI : NeBot (𝓝[upper] (l:ℂ)) := (vertical_upper l).neBot
  apply tendsto_nhds_unique ((continuous_two q).continuousAt.tendsto.comp
    (hl.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)))
  exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz => (e z hz).symm)

theorem Branch.imag_equation (a : Branch f) :
    ∃ p : Two, eval 0 p ≠ 0 ∧ ∀ᶠ l : ℝ in cofinite,
      (edgeValue f l).im ≠ 0 → atTwo (edgeValue f l - conj (edgeValue f l)) (l:ℂ) p = 0 := by
  obtain ⟨q,d,e⟩ := a.edge_equation
  let S := {l : ℝ | atTwo (edgeValue f l) (l:ℂ) q = 0}
  have h : ∃ p : Two, p ≠ 0 ∧ ∀ l ∈ S, atTwo (edgeValue f l) (l:ℂ) p = 0 :=
    ⟨q,d,fun _ v => v⟩
  obtain ⟨r,b,t⟩ := difference_equation h (conjugate_equation h)
  obtain ⟨p,u,v⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ b 0
  refine ⟨p,fun j => v (dvd_iff_isRoot.mpr j),?_⟩
  filter_upwards [e] with l hl
  intro n
  have y := t l hl
  rw [u,map_mul,map_pow] at y
  refine (mul_eq_zero.mp y).resolve_left (pow_ne_zero _ ?_)
  simp only [map_zero,sub_zero,atTwo,coe_eval₂RingHom,eval₂_X]
  exact sub_ne_zero.mpr fun w => n (Complex.conj_eq_iff_im.mp w.symm)

theorem Branch.real_near (a : Branch f) :
    ∀ᶠ l : ℝ in cofinite, (edgeValue f l).im = 0 →
        ∀ᶠ y in 𝓝 l, (edgeValue f y).im = 0 := by
  obtain ⟨p,d,e⟩ := a.imag_equation
  filter_upwards [a.finite_limits,e,outside_zeros d] with l t b n
  intro z
  have s : ContinuousAt (edgeValue f) l := by
    let S := {u : ℝ | Tendsto f (𝓝[upper] (u:ℂ)) (𝓝 (edgeValue f u))}
    exact (boundary_continuous (S := S) (g := f) (v := edgeValue f)
      (fun _ h => h) l t).continuousAt (cofinite_near a.finite_limits t)
  have w : ContinuousAt (fun y => atTwo (edgeValue f y - conj (edgeValue f y)) (y:ℂ) p) l :=
    (continuous_two p).continuousAt.comp ((s.sub (continuous_star.continuousAt.comp s)).prodMk_nhds
      Complex.continuous_ofReal.continuousAt)
  have m : atTwo (edgeValue f l - conj (edgeValue f l)) (l:ℂ) p ≠ 0 := by
    rw [Complex.conj_eq_iff_im.mpr z,sub_self]
    simpa only [atTwo,coe_eval₂RingHom,eval₂_at_zero,coe_evalRingHom,coeff_zero_eq_eval_zero] using n
  filter_upwards [cofinite_near e b,w.eventually_ne m] with y hy ny
  exact by_contradiction fun j => ny (hy j)

end GaussianWave.CavitySystem

end

/-!
# Adjoining the full diagonal to the physical finite system
-/

noncomputable section
namespace GaussianWave.TypedTree
open CavitySystem Filter Topology Set
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V)

def fullEntry (x : V) (z : ℂ) := D.column univ z x x

def ports (x : V) : Option D.EndTypes → Type
  | none => Fin (B.deg (D.ty x))
  | some e => ↥(D.exits e)

instance portFinite (x : V) (i : Option D.EndTypes) : Fintype (D.ports x i) := by
  cases i <;> simp only [ports] <;> infer_instance

def onward (x : V) : ∀ i, D.ports x i → Option D.EndTypes
  | none, j => some (D.direction (D.nbr_adj x j))
  | some e, j => some (D.nextDir e j)

def augmented (x : V) (z : ℂ) : Option D.EndTypes → ℂ
  | none => D.fullEntry x z
  | some e => D.message z e

theorem physical_augmented (x : V) {z : ℂ} (hz : z ∈ upper) :
    Physical (D.onward x) z (D.augmented x z) := by
  refine ⟨hz,?_,?_⟩
  · rintro (_|e)
    · exact D.diagonal_positive _ hz _
    · exact (D.physical_message hz).2.1 e
  funext i
  cases i with
  | some e => exact congrFun (D.physical_message hz).2.2 e
  | none =>
    change D.fullEntry x z * (-z - ∑ j, D.message z (D.direction (D.nbr_adj x j))) - 1 = 0
    simp_rw [D.reads hz]
    exact sub_eq_zero.mpr ((D.columns hz).diagonal x)

theorem algebraic_diagonal (x : V) : Branch (D.fullEntry x) := by
  obtain ⟨q,d,b⟩ := algebraic (D.onward x) none
  refine ⟨?_,q,d,fun z hz => b _ _ (D.physical_augmented x hz)⟩
  intro z hz
  exact ((coordinate x).continuous.continuousAt.comp
    (D.column_continuous _ (D.outside_spectrum _ hz) x)).continuousWithinAt

def finiteBoundary (l : ℝ) : Prop :=
  (∀ x, Tendsto (D.fullEntry x) (𝓝[upper] (l:ℂ))
    (𝓝 (edgeValue (D.fullEntry x) l))) ∧
  (∀ x y, D.graph.Adj x y → Tendsto (D.cavityEntry x y) (𝓝[upper] (l:ℂ))
    (𝓝 (edgeValue (D.cavityEntry x y) l)))

theorem finite_boundary (E : Expanding B) : ∀ᶠ l in cofinite, D.finiteBoundary l := by
  have s := eventually_all.mpr fun i => (D.algebraic_diagonal (D.root E i)).finite_limits
  have t := eventually_all.mpr fun e : D.EndTypes =>
    (D.algebraic_cavity (D.nbr_adj (D.baseVertex e) (D.parentPort e)).symm).finite_limits
  filter_upwards [s,t] with l hs ht
  haveI : NeBot (𝓝[upper] (l:ℂ)) := (vertical_upper l).neBot
  constructor
  · intro x
    have a : Tendsto (D.fullEntry x) (𝓝[upper] (l:ℂ))
        (𝓝 (edgeValue (D.fullEntry (D.root E (D.ty x))) l)) := by
      apply (hs (D.ty x)).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (D.columns hz).diagonal_type (D.root_type E (D.ty x))
    rw [edgeValue,a.limUnder_eq]
    exact a
  · intro x y p
    have a := ht (D.direction p)
    have b := a.congr' (f₂ := D.cavityEntry x y)
      (eventually_mem_nhdsWithin.mono fun z hz => D.reads hz p)
    rw [edgeValue,b.limUnder_eq]
    exact b

theorem finite_boundary_continuous (E : Expanding B) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ l ∉ S, D.finiteBoundary l ∧
      (∀ x, ContinuousAt (edgeValue (D.fullEntry x)) l) ∧
      ∀ x y, D.graph.Adj x y → ContinuousAt (edgeValue (D.cavityEntry x y)) l := by
  refine ⟨{l | D.finiteBoundary l}ᶜ,mem_cofinite.mp (D.finite_boundary E),?_⟩
  intro l hl
  have b : D.finiteBoundary l := not_not.mp hl
  have n := cofinite_near (D.finite_boundary E) b
  refine ⟨b,fun x => ?_,fun x y p => ?_⟩
  · exact (boundary_continuous (g := D.fullEntry x) (v := edgeValue (D.fullEntry x))
      (S := {l | D.finiteBoundary l}) (fun _ h => h.1 x) l b).continuousAt n
  · exact (boundary_continuous (g := D.cavityEntry x y) (v := edgeValue (D.cavityEntry x y))
      (S := {l | D.finiteBoundary l}) (fun _ h => h.2 x y p) l b).continuousAt n

end GaussianWave.TypedTree

end

/-!
# Transport along every non-returning step

Stationarity of directed slot weights turns a one-sided implication into
an equivalence, including multiplicities and edges between equal types.
-/

noncomputable section
namespace GaussianWave.Types
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {B : Types I}

theorem step_equality (E : Expanding B) (f : I → I → ℝ)
    (h : ∀ a (i j : Fin (B.deg a)), j ≠ i → f (B.dst a i) a ≤ f a (B.dst a j)) :
    ∀ a (i j : Fin (B.deg a)), j ≠ i → f (B.dst a i) a = f a (B.dst a j) := by
  let c (a : I) : ℝ := B.deg a - (1 : ℝ)
  have p (a : I) : 0 < c a := sub_pos.mpr (by exact_mod_cast E.min_degree a)
  let g (a : I) (i : Fin (B.deg a)) := f a (B.dst a i)
  let b (a : I) (i : Fin (B.deg a)) := f (B.dst a i) a
  let u (a : I) (i : Fin (B.deg a)) :=
    ∑ j ∈ Finset.univ.erase i, (g a j - b a i)
  have nn (a : I) (i : Fin (B.deg a)) : 0 ≤ u a i :=
    Finset.sum_nonneg fun j hj => sub_nonneg.mpr (h a i j (Finset.mem_erase.mp hj).1)
  have m (a : I) (i : Fin (B.deg a)) :
      u a i = (∑ j, g a j) - g a i - c a * b a i := by
    unfold u c
    rw [Finset.sum_sub_distrib,Finset.sum_const,
      nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
      Nat.cast_sub (le_trans (by decide) (E.min_degree a)),Nat.cast_one,
      Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  have v : B.total (fun a i => u a i / c a) = 0 := by
    have y := B.total_antisymm (fun a i => g a i - b a i)
      (by intro a i d j x y; simp only [g,b,x,y]; ring)
    rw [← y]
    unfold total
    refine Finset.sum_congr rfl fun a _ => congrArg (B.w a * ·) ?_
    simp_rw [m]
    rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,← Finset.mul_sum,Finset.sum_sub_distrib,
      div_eq_iff (p a).ne']
    unfold c
    ring
  have w := (B.total_zero_iff (fun a i => div_nonneg (nn a i) (p a).le)).mp v
  intro a i j d
  have t := (div_eq_zero_iff.mp (w a i)).resolve_right (p a).ne'
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ.erase i) (f := fun k => g a k - b a i)
    (fun k hk => sub_nonneg.mpr (h a i k (Finset.mem_erase.mp hk).1))).mp t j
    (Finset.mem_erase.mpr ⟨d,Finset.mem_univ _⟩))).symm

theorem directed_constant (E : Expanding B) (P : I → I → Prop)
    (h : ∀ a (i j : Fin (B.deg a)), j ≠ i → P (B.dst a i) a → P a (B.dst a j)) :
    ∃ b : Prop, ∀ a (i : Fin (B.deg a)), P a (B.dst a i) ↔ b := by
  let f := fun a b => if P a b then (1 : ℝ) else 0
  have v := step_equality E f (by
    intro a i j d
    by_cases n : P (B.dst a i) a
    · simp [f,n,h a i j d n]
    · simp only [f,if_neg n]
      split <;> norm_num)
  have e (a : I) (i j : Fin (B.deg a)) (d : j ≠ i) :
      P (B.dst a i) a ↔ P a (B.dst a j) := by
    by_cases x : P (B.dst a i) a
    · simp [x,h a i j d x]
    · have y := v a i j d
      by_cases z : P a (B.dst a j)
      · simp [f,x,z] at y
      · simp [x,z]
  obtain ⟨r,p⟩ := E.branch
  let i₀ : Fin (B.deg r) := ⟨0,by omega⟩
  let b := P r (B.dst r i₀)
  let Q (a : I) := ∀ i : Fin (B.deg a), (P a (B.dst a i) ↔ b) ∧ (P (B.dst a i) a ↔ b)
  have q : Q r := by
    have g (i : Fin (B.deg r)) : P r (B.dst r i) ↔ b := by
      obtain ⟨j,m,d⟩ := Finset.exists_mem_ne (s := Finset.univ.erase i)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
            omega) i₀
      exact (e r j i (Finset.mem_erase.mp m).1.symm).symm.trans (e r j i₀ d.symm)
    intro i
    obtain ⟨j,_,d⟩ := Finset.exists_mem_ne (s := Finset.univ)
      (by rw [Finset.card_univ,Fintype.card_fin]; omega) i
    exact ⟨g i,(e r i j d).trans (g j)⟩
  have u (a : I) : Q a := by
    induction E.connected r a with
    | refl => exact q
    | @tail a x _ t ih =>
      obtain ⟨i,s⟩ := t
      obtain ⟨j,k⟩ := B.opposite s
      have y := ih i
      rw [s] at y
      intro m
      by_cases d : m = j
      · subst m
        rw [k]
        exact And.intro y.2 y.1
      · have r₁ := e x j m d
        have r₂ := e x m j (Ne.symm d)
        rw [k] at r₁ r₂
        exact ⟨r₁.symm.trans y.1,r₂.trans y.2⟩
  exact ⟨b,fun a i => (u a i).1⟩

end GaussianWave.Types

end

/-!
# The imaginary part dichotomy on the actual cover
-/

noncomputable section
namespace GaussianWave.TypedTree
open CavitySystem Filter Topology Set
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V)

variable {l : ℝ}
namespace finiteBoundary

variable {D} (h : D.finiteBoundary l)
include h

theorem nonneg {x y : V} (e : D.graph.Adj x y) :
    0 ≤ (edgeValue (D.cavityEntry x y) l).im := by
  haveI : NeBot (𝓝[upper] (l:ℂ)) := (vertical_upper l).neBot
  apply ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (h.2 x y e))
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (D.diagonal_positive _ hz _).le

theorem forward_zero (x : V) (i j : Fin (B.deg (D.ty x))) (d : j ≠ i)
    (n : (edgeValue (D.cavityEntry (D.nbr x i) x) l).im = 0) :
    (edgeValue (D.cavityEntry x (D.nbr x j)) l).im = 0 := by
  haveI : NeBot (𝓝[upper] (l:ℂ)) := (vertical_upper l).neBot
  let u := edgeValue (D.cavityEntry (D.nbr x i) x) l
  let g (k : Fin (B.deg (D.ty x))) := edgeValue (D.cavityEntry x (D.nbr x k)) l
  have q : u * (-(l:ℂ) - ∑ k ∈ Finset.univ.erase i, g k) = 1 := by
    have s : Tendsto (fun z : ℂ => z) (𝓝[upper] (l:ℂ)) (𝓝 (l:ℂ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique ((h.2 _ _ (D.nbr_adj x i).symm).mul (s.neg.sub
      (tendsto_finset_sum (Finset.univ.erase i) (fun k _ => h.2 _ _ (D.nbr_adj x k)))))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ((D.columns hz).deleted x i).symm
  have y := congrArg Complex.im (eq_inv_of_mul_eq_one_right q)
  change u.im = 0 at n
  simp only [Complex.sub_im,Complex.neg_im,Complex.ofReal_im,Complex.im_sum,
    Complex.inv_im,n,neg_zero,zero_div,zero_sub,neg_eq_zero] at y
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ.erase i) (f := fun k => (g k).im)
    (fun k _ => h.nonneg (D.nbr_adj x k))).mp y j (Finset.mem_erase.mpr ⟨d,Finset.mem_univ _⟩)

theorem directed_dichotomy (E : Expanding B) : ∃ b : Prop, ∀ x y, D.graph.Adj x y →
    ((edgeValue (D.cavityEntry x y) l).im = 0 ↔ b) := by
  haveI : NeBot (𝓝[upper] (l:ℂ)) := (vertical_upper l).neBot
  let P (a b : I) := ∃ x y, D.graph.Adj x y ∧ D.ty x = a ∧ D.ty y = b ∧
    (edgeValue (D.cavityEntry x y) l).im = 0
  have q {x y : V} (p : D.graph.Adj x y) :
      P (D.ty x) (D.ty y) ↔ (edgeValue (D.cavityEntry x y) l).im = 0 := by
    refine ⟨?_,fun t => ⟨x,y,p,rfl,rfl,t⟩⟩
    rintro ⟨u,v,s,a,b,n⟩
    have m : edgeValue (D.cavityEntry u v) l = edgeValue (D.cavityEntry x y) l := by
      apply tendsto_nhds_unique (h.2 u v s)
      apply (h.2 x y p).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (D.columns hz).cavity_type p s a.symm b.symm
    rwa [← m]
  have t : ∀ a (i j : Fin (B.deg a)), j ≠ i → P (B.dst a i) a → P a (B.dst a j) := by
    intro a
    obtain ⟨x,rfl⟩ := D.types_onto E a
    intro i j d
    rw [← D.nbr_ty,← D.nbr_ty,q (D.nbr_adj x i).symm,q (D.nbr_adj x j)]
    exact h.forward_zero x i j d
  obtain ⟨b,s⟩ := Types.directed_constant E P t
  refine ⟨b,fun x y p => ?_⟩
  rw [← q p]
  obtain ⟨i,rfl⟩ := D.nbr_onto p
  rw [D.nbr_ty]
  exact s _ _

theorem exceptional_real (E : Expanding B) (r : ¬D.IsRegular l) (x : V) :
    (edgeValue (D.fullEntry x) l).im = 0 := by
  haveI : NeBot (𝓝[upper] (l:ℂ)) := (vertical_upper l).neBot
  obtain ⟨b,d⟩ := h.directed_dichotomy E
  have t : b := by
    by_contra u
    apply r
    refine (D.regular_cavities E).mpr fun y z p =>
      ⟨_,(h.2 y z p).comp (vertical_upper l),lt_of_le_of_ne (h.nonneg p) ?_⟩
    exact fun n => u ((d y z p).mp n.symm)
  have q : edgeValue (D.fullEntry x) l *
      (-(l:ℂ) - ∑ i, edgeValue (D.cavityEntry x (D.nbr x i)) l) = 1 := by
    have s : Tendsto (fun z : ℂ => z) (𝓝[upper] (l:ℂ)) (𝓝 (l:ℂ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique ((h.1 x).mul (s.neg.sub
      (tendsto_finset_sum Finset.univ (fun i _ => h.2 _ _ (D.nbr_adj x i)))))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ((D.columns hz).diagonal x).symm
  rw [eq_inv_of_mul_eq_one_left q,Complex.inv_im,Complex.sub_im,Complex.im_sum]
  simp [fun i => (d _ _ (D.nbr_adj x i)).mpr t]

end finiteBoundary

theorem real_interval (E : Expanding B) :
    ∀ᶠ l : ℝ in cofinite, ¬D.IsRegular l → ∀ᶠ u in 𝓝 l,
      D.finiteBoundary u ∧ ∀ x : V, (edgeValue (D.fullEntry x) u).im = 0 := by
  have p := eventually_all.mpr fun i => (D.algebraic_diagonal (D.root E i)).real_near
  filter_upwards [D.finite_boundary E,p] with l t y
  intro n
  have a := eventually_all.mpr fun i => y i (t.exceptional_real E n _)
  filter_upwards [cofinite_near (D.finite_boundary E) t,a] with u w b
  refine ⟨w,fun x => ?_⟩
  haveI : NeBot (𝓝[upper] (u:ℂ)) := (vertical_upper u).neBot
  have m : edgeValue (D.fullEntry x) u = edgeValue (D.fullEntry (D.root E (D.ty x))) u := by
    apply tendsto_nhds_unique (w.1 x)
    apply (w.1 (D.root E (D.ty x))).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (D.columns hz).diagonal_type (D.root_type E _)
  rw [m]
  exact b _

end GaussianWave.TypedTree

end

/-!
# Vanishing spectral mass on a real interval of boundary values
-/

noncomputable section
namespace GaussianWave.TypedTree
open CavitySystem Filter Topology Set
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V)

open MeasureTheory IntervalApprox Real

variable {a b l : ℝ} (x : V)

theorem poisson_unit (z : ℂ) (p : z ∈ upper) :
    poisson (D.spectralMeasure (unitVector x)) z.im z.re = (D.fullEntry x z).im := by
  have h : 0 < z.im := p
  have e : spectralPoint z.re z.im = z := Complex.re_add_im _
  have q : pKernel z.im z.re = fun t => window z.re z.im t / z.im := by
    funext t
    rw [pKernel,window]
    have u : 0 < (t-z.re)^2 + z.im^2 := by positivity
    field_simp
  rw [poisson,q,integral_div,D.eval_unit _ (continuous_window z.re h)]
  simp only [D.window_full z.re h,noiseK,imEntry,e,fullEntry]
  field_simp

theorem finite_atom (p : D.finiteBoundary l) :
    (D.spectralMeasure (unitVector x)).real {l} = 0 := by
  have a : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have q := a.mul (Complex.continuous_im.continuousAt.tendsto.comp
    ((p.1 x).comp (vertical_upper l)))
  rw [zero_mul] at q
  refine tendsto_nhds_unique_of_eventuallyEq (integral_atom _ l) q ?_
  filter_upwards [self_mem_nhdsWithin] with η (h : 0 < η)
  rw [D.eval_unit _ (continuous_window l h),D.window_full l h]
  rfl

theorem real_gap (e : a < b) (r : ∀ t ∈ Icc a b,
    D.finiteBoundary t ∧ (edgeValue (D.fullEntry x) t).im = 0) :
    D.spectralMeasure (unitVector x) (Icc a b) = 0 := by
  let μ := D.spectralMeasure (unitVector x)
  have v (ε : ℝ) (p : 0 < ε) : ∀ᶠ η in 𝓝[>] 0,
      ∀ t ∈ Ioc a b, |poisson μ η t - 0| ≤ ε := by
    let P (η t : ℝ) := 0 < η → |poisson μ η t - 0| ≤ ε
    have q : ∀ᶠ η in 𝓝 (0:ℝ), ∀ t ∈ Icc a b, P η t := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht
      obtain ⟨u,w⟩ := r t ht
      have s := Complex.continuous_im.continuousAt.tendsto.comp (u.1 x)
      rw [w] at s
      have g : Tendsto (fun z : ℝ × ℝ => spectralPoint z.2 z.1) (𝓝 (0,t)) (𝓝 (t:ℂ)) := by
        have y : Continuous (fun z : ℝ × ℝ => spectralPoint z.2 z.1) := by
          unfold spectralPoint
          fun_prop
        simpa [spectralPoint] using y.tendsto (0,t)
      filter_upwards [g.eventually (eventually_nhdsWithin_iff.mp
        (Metric.tendsto_nhds.mp s ε p))] with z hz
      intro m
      have y : spectralPoint z.2 z.1 ∈ upper := by simpa [upper] using m
      have d := hz y
      rw [Real.dist_eq] at d
      change |(D.fullEntry x (spectralPoint z.2 z.1)).im - 0| < ε at d
      rw [← D.poisson_unit x _ y] at d
      simpa [μ,spectralPoint] using d.le
    filter_upwards [mem_nhdsWithin_of_mem_nhds q,self_mem_nhdsWithin] with η h k
    exact fun t ht => h t (Ioc_subset_Icc_self ht) k
  have z : |π * μ.real (Icc a b) / (b-a) - 0| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    exact le_of_forall_pos_le_add fun ε p => by
      rw [zero_add]
      exact density_bound μ e (D.finite_atom x (r _ (left_mem_Icc.mpr e.le)).1)
        (D.finite_atom x (r _ (right_mem_Icc.mpr e.le)).1) (v ε p)
  have u := (mul_eq_zero.mp ((div_eq_zero_iff.mp
    (sub_eq_zero.mp (abs_eq_zero.mp z))).resolve_right (sub_ne_zero.mpr e.ne'))).resolve_left
      Real.pi_pos.ne'
  simpa [μ,measureReal_def,ENNReal.toReal_eq_zero_iff,measure_ne_top] using u

end GaussianWave.TypedTree

end

/-!
# Finitely many nonregular points of the tree spectrum

If every diagonal spectral measure vanishes on an interval, the square
norm formula for continuous functions of A forces an interior test to
annihilate every unit source. Self-adjointness then forces it to vanish.
-/

noncomputable section
namespace GaussianWave.TypedTree
open CavitySystem Filter Topology Set
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V)

open MeasureTheory
open scoped InnerProductSpace

theorem spectral_square (v : Waves V) {f : ℝ → ℝ} (c : Continuous f) :
    (∫ t, f t ^ 2 ∂D.spectralMeasure v) = ‖cfc f D.A v‖^2 := by
  simp only [sq]
  rw [D.spectral_eval v (c.mul c),cfc_mul f f D.A c.continuousOn c.continuousOn]
  have h : IsSelfAdjoint (cfc f D.A) := cfc_predicate f D.A
  have y : ⟪cfc f D.A v,cfc f D.A v⟫_ℂ = ⟪v,cfc f D.A (cfc f D.A v)⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h v (cfc f D.A v)
  exact (congrArg Complex.re y.symm).trans (by
    simpa only [sq] using inner_self_eq_norm_sq (𝕜 := ℂ) (cfc f D.A v))

theorem spectral_zero {f : ℝ → ℝ} (c : Continuous f)
    (z : ∀ x : V, ∀ᵐ t ∂D.spectralMeasure (unitVector x), f t = 0) :
    cfc f D.A = 0 := by
  have e (x : V) : cfc f D.A (unitVector x) = 0 := by
    have n : ‖cfc f D.A (unitVector x)‖^2 = 0 := by
      rw [← D.spectral_square _ c]
      apply integral_eq_zero_of_ae
      filter_upwards [z x] with t ht
      simp [ht]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp n)
  have h : IsSelfAdjoint (cfc f D.A) := cfc_predicate f D.A
  apply ContinuousLinearMap.ext
  intro v
  refine lp.ext (funext fun x => ?_)
  have y : ⟪cfc f D.A (unitVector x),v⟫_ℂ = ⟪unitVector x,cfc f D.A v⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h _ _
  rw [e,inner_zero_left,unitVector,lp.inner_single_left] at y
  change 0 = (cfc f D.A v) x * star (1:ℂ) at y
  rw [star_one,mul_one] at y
  exact y.symm

theorem support_diagonals {l a b : ℝ} (p : l ∈ spectrum ℝ D.A) (m : l ∈ Ioo a b) :
    ∃ x : V, D.spectralMeasure (unitVector x) (Icc a b) ≠ 0 := by
  by_contra! n
  let f (t : ℝ) := max 0 (min (t-a) (b-t))
  have c : Continuous f := by unfold f; fun_prop
  have h : cfc f D.A = 0 := by
    apply D.spectral_zero c
    intro x
    have z : ∀ᵐ t ∂D.spectralMeasure (unitVector x), t ∉ Icc a b := by
      rw [ae_iff]
      simpa using n x
    filter_upwards [z] with t ht
    apply max_eq_left
    by_contra! e
    exact ht ⟨(sub_pos.mp (lt_min_iff.mp e).1).le,(sub_pos.mp (lt_min_iff.mp e).2).le⟩
  have q := norm_apply_le_norm_cfc f D.A p c.continuousOn (D.self_adjoint univ)
  rw [h,norm_zero,Real.norm_eq_abs] at q
  exact (lt_max_of_lt_right (lt_min (sub_pos.mpr m.1) (sub_pos.mpr m.2)) :
    (0:ℝ) < f l).not_ge ((le_abs_self _).trans q)

/-- Precisely the nonregular points *in* the spectrum. -/
def nonregular := {l : ℝ | (l:ℂ) ∈ spectrum ℂ D.A ∧ ¬D.IsRegular l}

theorem nonregular_finite (E : Expanding B) : D.nonregular.Finite := by
  suffices h : ∀ᶠ l : ℝ in cofinite, l ∉ D.nonregular by
    simpa [mem_cofinite] using (show D.nonregularᶜ ∈ cofinite from h)
  filter_upwards [D.real_interval E] with l hl
  rintro ⟨p,r⟩
  obtain ⟨a,b,_,m,t⟩ := exists_Icc_mem_subset_of_mem_nhds (hl r)
  have y := Icc_mem_nhds_iff.mp m
  obtain ⟨x,hx⟩ := D.support_diagonals ((spectrum.algebraMap_mem_iff ℂ).mp p) y
  exact hx (D.real_gap x (y.1.trans y.2) (fun s hs => ⟨(t hs).1,(t hs).2 x⟩))

end GaussianWave.TypedTree

end
