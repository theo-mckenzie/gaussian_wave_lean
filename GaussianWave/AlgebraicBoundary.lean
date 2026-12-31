import GaussianWave.WaveContinuity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Algebraic dependence and a one-parameter specialization

The equations, spectral parameter and one coordinate give n+2 polynomials
in n+1 variables. Perturbing all equations on a single line avoids the risk
that direct restriction to the zero fiber annihilates the polynomial relation.
-/

noncomputable section
namespace GaussianWave.CavitySystem
open Polynomial Filter Topology Fintype
open scoped Classical

variable {ι : Type} [Fintype ι]

abbrev Equations (ι : Type) := Option (Option ι)
abbrev Source (ι : Type) := MvPolynomial (Option ι) ℂ
abbrev Target (ι : Type) := MvPolynomial (Equations ι) ℂ
abbrev Two := (ℂ[X])[X]
abbrev Three := Two[X]

theorem dependence (F : Equations ι → Source ι) :
    ∃ p : Target ι, MvPolynomial.aeval F p = 0 ∧ p ≠ 0 := by
  by_contra! h
  have t : AlgebraicIndependent ℂ F := algebraicIndependent_iff.mpr h
  have d := t.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fintype,
    Cardinal.mk_fintype] at d
  have q : card (Equations ι) ≤ card (Option ι) := by exact_mod_cast d
  simp [Equations] at q

def cfg {R : Type} (z w : R) (a : ι → R) : Equations ι → R
  | none => z
  | some none => w
  | some (some i) => a i

def atTwo (z w : ℂ) : Two →+* ℂ := eval₂RingHom (evalRingHom w) z
def atThree (t z w : ℂ) : Three →+* ℂ := eval₂RingHom (atTwo z w) t

def specialize (a : ι → ℂ) : Target ι →+* Three :=
  MvPolynomial.eval₂Hom (R := ℂ) (S₁ := Three) (C.comp (C.comp (C : ℂ →+* ℂ[X])))
    (cfg (R := Three) (C X) (C (C X)) (fun i => X * C (C (C (a i)))))

omit [Fintype ι] in
theorem specialized (a : ι → ℂ) (t z w : ℂ) (p : Target ι) :
    atThree t z w (specialize a p) = MvPolynomial.eval (cfg z w (t • a)) p := by
  suffices (atThree t z w).comp (specialize a) = MvPolynomial.eval (cfg z w (t • a)) from
    DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [specialize,atThree,atTwo]
  · rintro (_ | _ | i)
    all_goals simp [specialize,atThree,atTwo,cfg,mul_comm]

omit [Fintype ι] in
theorem nontrivial_line {p : Target ι} (h : p ≠ 0) :
    ∃ a : ι → ℂ, specialize a p ≠ 0 := by
  by_contra! e
  apply h
  apply MvPolynomial.funext
  intro x
  let a := fun i => x (some (some i))
  have r : cfg (x none) (x (some none)) ((1:ℂ) • a) = x := by
    funext j
    rcases j with _ | (_ | j)
    all_goals simp [cfg,a]
  have k := specialized a 1 (x none) (x (some none)) p
  rw [e,r,map_zero] at k
  exact k.symm.trans (map_zero _).symm

theorem continuous_two (p : Two) : Continuous (fun x : ℂ × ℂ => atTwo x.1 x.2 p) := by
  simp only [atTwo,coe_eval₂RingHom,eval₂_eq_sum_range,coe_evalRingHom]
  exact continuous_finset_sum _ fun i _ =>
    ((p.coeff i).continuous.comp continuous_snd).mul (continuous_fst.pow _)

theorem continuous_three (p : Three) :
    Continuous (fun x : ℂ × ℂ × ℂ => atThree x.1 x.2.1 x.2.2 p) := by
  simp only [atThree,coe_eval₂RingHom,eval₂_eq_sum_range]
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_two _).comp continuous_snd).mul (continuous_fst.pow _)

end GaussianWave.CavitySystem

end

/-!
# A nonzero equation on the unperturbed fiber
-/

noncomputable section
namespace GaussianWave.CavitySystem
open Polynomial Filter Topology Fintype
open scoped Classical

variable {ι : Type}

def CanVary (p : Target ι) (a : ι → ℂ) (z u : ℂ) :=
  ∃ w : ℂ → ℂ, Tendsto w (𝓝 (0:ℂ)) (𝓝 u) ∧
    ∀ᶠ t in 𝓝 (0:ℂ), MvPolynomial.eval (cfg z (w t) (t • a)) p = 0

set_option maxHeartbeats 510000 in
theorem fiber {p : Target ι} (h : p ≠ 0) :
    ∃ q : Two, q ≠ 0 ∧ ∀ z u, (∀ a, CanVary p a z u) → atTwo z u q = 0 := by
  obtain ⟨a,ha⟩ := nontrivial_line h
  obtain ⟨r,e,d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ ha 0
  have nd : ¬ IsRoot r 0 := fun w => d (dvd_iff_isRoot.mpr w)
  refine ⟨eval 0 r,nd,?_⟩
  intro z u c
  obtain ⟨w,t,b⟩ := c a
  have f : Tendsto (fun t => (t,z,w t)) (𝓝 (0:ℂ)) (𝓝 (0,z,u)) :=
    tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds t)
  have l : Tendsto (fun t => atThree t z (w t) r) (𝓝[≠] (0:ℂ)) (𝓝 (atThree 0 z u r)) :=
    ((continuous_three r).tendsto _).comp
      (f.mono_left nhdsWithin_le_nhds)
  have k : atThree 0 z u r = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq l tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds b] with s hs v
    rw [← specialized,e,map_mul,map_pow] at v
    have y : atThree s z (w s) (X-C 0) = s := by simp [atThree]
    rw [y] at v
    exact (mul_eq_zero.mp v).resolve_left (pow_ne_zero _ (show s ≠ 0 from hs))
  rw [← eval₂_at_apply (atTwo z u),map_zero]
  exact k

end GaussianWave.CavitySystem

end

/-!
# The universal polynomial identity of a finite cavity system
-/

noncomputable section
namespace GaussianWave.CavitySystem
open Polynomial Filter Topology Fintype
open scoped Classical

variable {ι : Type} [Fintype ι]
variable {J : ι → Type} [∀ i, Fintype (J i)] (A : ∀ i, J i → ι)

def residual {R : Type} [CommRing R] (z : R) (w : ι → R) (i : ι) : R :=
  w i * (-z - ∑ j, w (A i j)) - 1

def equations (k : ι) : Equations ι → Source ι :=
  cfg (MvPolynomial.X none) (MvPolynomial.X (some k))
    (residual A (MvPolynomial.X none) (fun i => MvPolynomial.X (some i)))

def assign (z : ℂ) (w : ι → ℂ) : Option ι → ℂ
  | none => z
  | some i => w i

omit [Fintype ι] in
theorem substitute (k : ι) (z : ℂ) (w : ι → ℂ) (p : Target ι) :
    MvPolynomial.eval (cfg z (w k) (residual A z w)) p =
      MvPolynomial.eval (assign z w) (MvPolynomial.aeval (equations A k) p) := by
  suffices MvPolynomial.eval (cfg z (w k) (residual A z w)) =
      (MvPolynomial.eval (assign z w)).comp (MvPolynomial.aeval (equations A k)).toRingHom from
    DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [MvPolynomial.algebraMap_eq]
  · rintro (_ | _ | i)
    all_goals simp [equations,assign,residual,cfg]

def Physical (z : ℂ) (w : ι → ℂ) : Prop :=
  0 < z.im ∧ (∀ i, 0 < (w i).im) ∧ residual A z w = 0

omit [Fintype ι] in
theorem Physical.eqn {z : ℂ} {w : ι → ℂ} (h : Physical A z w) (i : ι) :
    w i * (-z - ∑ j, w (A i j)) = 1 :=
  sub_eq_zero.mp (congrFun h.2.2 i)

omit [Fintype ι] in
theorem Physical.budget {z : ℂ} {w : ι → ℂ} (h : Physical A z w) (i : ι) :
    (w i).im = ‖w i‖^2 * (z.im + ∑ j, (w (A i j)).im) := by
  have t := congrArg Complex.im (congrArg (fun u => star (w i) * u) (h.eqn A i))
  simp only [← mul_assoc,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,mul_one,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,
    Complex.sub_im,Complex.neg_im,Complex.conj_im,Complex.im_sum] at t
  linear_combination t

end GaussianWave.CavitySystem

end

/-!
# Nonsingularity in the upper half-plane

Taking a coordinate maximizing the norm divided by the imaginary part
gives a strict contradiction using the positive spectral height.
-/

noncomputable section
namespace GaussianWave.CavitySystem
open Polynomial Filter Topology Fintype
open scoped Classical

variable {ι : Type} [Fintype ι]
variable {J : ι → Type} [∀ i, Fintype (J i)] (A : ∀ i, J i → ι)
variable {z : ℂ} {w : ι → ℂ}

theorem Physical.trivial (h : Physical A z w) {v : ι → ℂ}
    (e : ∀ i, v i = (w i)^2 * ∑ j, v (A i j)) : v = 0 := by
  by_contra hne
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hne
  obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ
    (fun k => ‖v k‖ / (w k).im) ⟨u,Finset.mem_univ _⟩
  let c := ‖v i‖ / (w i).im
  have cp : 0 < c := lt_of_lt_of_le
    (div_pos (norm_pos_iff.mpr hu) (h.2.1 u)) (m _ (Finset.mem_univ _))
  have wp : 0 < ‖w i‖^2 := pow_pos (norm_pos_iff.mpr
    (left_ne_zero_of_mul_eq_one (h.eqn A i))) _
  have y : ‖∑ j, v (A i j)‖ ≤ c * (∑ j, (w (A i j)).im) := by
    rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun j _ => (div_le_iff₀ (h.2.1 _)).mp (m _ (Finset.mem_univ _))
  have t : ‖v i‖ < ‖v i‖ := calc
    ‖v i‖ = ‖w i‖^2 * ‖∑ j, v (A i j)‖ := by rw [e i, norm_mul,norm_pow]
    _ < ‖w i‖^2 * (c * (z.im + ∑ j, (w (A i j)).im)) :=
      mul_lt_mul_of_pos_left (y.trans_lt
        (mul_lt_mul_of_pos_left (lt_add_of_pos_left _ h.1) cp)) wp
    _ = c * (w i).im := by rw [mul_left_comm,h.budget A i]
    _ = ‖v i‖ := div_mul_cancel₀ _ (h.2.1 i).ne'
  exact (lt_irrefl _ t)

def coord (i : ι) : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i

def row (i : ι) : (ι → ℂ) →L[ℂ] ℂ := ∑ j, coord (A i j)

omit [Fintype ι] in
theorem row_eq (i : ι) (u : ι → ℂ) : row A i u = ∑ j, u (A i j) := by
  simp [row,coord,ContinuousLinearMap.sum_apply]

def differential (z : ℂ) (w : ι → ℂ) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    w i • (0 - row A i) + (-z - row A i w) • coord i - 0

theorem derivative (z : ℂ) (w : ι → ℂ) :
    HasStrictFDerivAt (residual A z) (differential A z w) w := by
  have d : residual A z = fun u i => coord i u * (-z - row A i u) - 1 := by
    ext u i
    simp [residual,row_eq,coord]
  rw [d]
  apply hasStrictFDerivAt_pi.mpr
  intro i
  exact ((coord i).hasStrictFDerivAt.mul ((hasStrictFDerivAt_const (-z) w).sub
    (row A i).hasStrictFDerivAt)).sub (hasStrictFDerivAt_const 1 w)

theorem Physical.injective (h : Physical A z w) :
    Function.Injective (differential A z w) := by
  intro x y f
  apply sub_eq_zero.mp
  apply h.trivial A
  intro i
  have g := congrFun (show differential A z w (x-y) = 0 by rw [map_sub,f,sub_self]) i
  simp only [differential,ContinuousLinearMap.pi_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,
    row_eq,smul_eq_mul,coord,ContinuousLinearMap.proj_apply,Pi.zero_apply] at g
  linear_combination w i * g - (x-y) i * (h.eqn A i)

end GaussianWave.CavitySystem

end

/-!
# Algebraicity of every physical cavity coordinate
-/

noncomputable section
namespace GaussianWave.CavitySystem
open Polynomial Filter Topology Fintype
open scoped Classical

variable {ι : Type} [Fintype ι]
variable {J : ι → Type} [∀ i, Fintype (J i)] (A : ∀ i, J i → ι)

theorem varies {z : ℂ} {w : ι → ℂ} (h : Physical A z w)
    (k : ι) {p : Target ι} (e : MvPolynomial.aeval (equations A k) p = 0) (a : ι → ℂ) :
    CanVary p a z (w k) := by
  let L := (LinearEquiv.ofInjectiveEndo (differential A z w).toLinearMap
    (h.injective A)).toContinuousLinearEquiv
  have d : HasStrictFDerivAt (residual A z) (L : (ι → ℂ) →L[ℂ] (ι → ℂ)) w := derivative A z w
  let g := d.localInverse (residual A z) L w
  have t : Tendsto (fun t : ℂ => t • a) (𝓝 0) (𝓝 (residual A z w)) := by
    rw [h.2.2]
    simpa only [zero_smul] using (tendsto_id (x := 𝓝 (0:ℂ))).smul_const a
  refine ⟨fun t => g (t • a) k,
    (continuous_apply k).continuousAt.tendsto.comp (d.localInverse_tendsto.comp t),?_⟩
  filter_upwards [t.eventually d.eventually_right_inverse] with u hu
  have b := substitute A k z (g (u • a)) p
  change residual A z (g (u • a)) = u • a at hu
  rw [hu,e,map_zero] at b
  exact b

theorem algebraic (k : ι) : ∃ q : Two, q ≠ 0 ∧ ∀ z w, Physical A z w → atTwo z (w k) q = 0 := by
  obtain ⟨p,e,h⟩ := dependence (equations A k)
  obtain ⟨q,d,m⟩ := fiber h
  exact ⟨q,d,fun z w b => m z (w k) (varies A b k e)⟩

end GaussianWave.CavitySystem

end

/-!
# Boundary limits of algebraic branches

First remove all common powers of z-l. A circle about any proposed
cluster point can avoid the finite root set at l. Compactness then
excludes solutions on that circle at all nearby spectral parameters.
-/

noncomputable section
namespace GaussianWave.CavitySystem
open Polynomial Filter Topology Set Metric
open scoped Classical

def upper := {z : ℂ | 0 < z.im}

def Branch (f : ℂ → ℂ) :=
  ContinuousOn f upper ∧ ∃ p : Two, p ≠ 0 ∧ ∀ z ∈ upper, atTwo z (f z) p = 0

variable {f : ℂ → ℂ} {l : ℝ}

theorem Branch.remove (a : Branch f) (l : ℝ) :
    ∃ q : Two, eval (C (l:ℂ)) q ≠ 0 ∧ ∀ z ∈ upper, atTwo z (f z) q = 0 := by
  obtain ⟨p,d,e⟩ := a.2
  obtain ⟨q,g,r⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ d (C (l:ℂ))
  refine ⟨q,fun t => r (dvd_iff_isRoot.mpr t),?_⟩
  intro z hz
  have y := e z hz
  rw [g,map_mul,map_pow] at y
  refine (mul_eq_zero.mp y).resolve_left (pow_ne_zero _ ?_)
  simp only [atTwo,coe_eval₂RingHom,eval₂_sub,eval₂_X,eval₂_C,coe_evalRingHom,eval_C]
  apply sub_ne_zero.mpr
  intro h
  exact (show 0 < z.im from hz).ne (by simp [h])

theorem eval_two (x u : ℂ) (q : Two) : atTwo x u q = eval u (eval (C x) q) := by
  have h := eval₂_at_apply (p := q) (evalRingHom u) (C x)
  rw [coe_evalRingHom,eval_C] at h
  exact h

theorem Branch.clear (a : Branch f) (l : ℝ) (c : ℂ) {ε : ℝ} (e : 0 < ε) :
    ∃ r ∈ Ioo 0 ε, ∀ᶠ z in 𝓝 (l:ℂ), z ∈ upper → dist (f z) c ≠ r := by
  obtain ⟨q,d,b⟩ := a.remove l
  let p := eval (C (l:ℂ)) q
  obtain ⟨r,hr,h⟩ := (Ioo_infinite e).exists_notMem_finset
    (p.roots.toFinset.image fun x => dist x c)
  let S := sphere c r
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let T := {t : ℂ × S | atTwo t.1 t.2.val q = 0}
  have m : IsClosed T := isClosed_eq ((continuous_two q).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const
  have y : (l:ℂ) ∉ Prod.fst '' T := by
    rintro ⟨⟨z,u⟩,v,rfl⟩
    change atTwo (l:ℂ) u.val q = 0 at v
    rw [eval_two] at v
    exact h (Finset.mem_image.mpr ⟨u.val,Multiset.mem_toFinset.mpr ((mem_roots d).mpr v),
      u.property⟩)
  refine ⟨r,hr,?_⟩
  filter_upwards [(isClosedMap_fst_of_compactSpace _ m).isOpen_compl.mem_nhds y] with z hz
  exact fun p w => hz ⟨(z,⟨f z,w⟩),b z p,rfl⟩

end GaussianWave.CavitySystem

end

/-!
# From a single vertical cluster point to a full boundary limit
-/

noncomputable section
namespace GaussianWave.CavitySystem
open Polynomial Filter Topology Set Metric
open scoped Classical

variable {f : ℂ → ℂ} {l : ℝ} {c : ℂ}

theorem vertical_upper (l : ℝ) : Tendsto (spectralPoint l) (𝓝[>] 0) (𝓝[upper] (l:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨spectral_boundary l,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa [upper] using ht

theorem Branch.extend (a : Branch f) (h : MapClusterPt c (𝓝[upper] (l:ℂ)) f) :
    Tendsto f (𝓝[upper] (l:ℂ)) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨r,hr,t⟩ := a.clear l c e
  obtain ⟨d,p,q⟩ := Metric.mem_nhds_iff.mp t
  let S := ball (l:ℂ) d ∩ upper
  have u : Convex ℝ upper := convex_halfSpace_gt Complex.imLm.isLinear 0
  have v : IsPreconnected S := ((convex_ball _ _).inter u).isPreconnected
  have y : S ∈ 𝓝[upper] (l:ℂ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ p)) self_mem_nhdsWithin
  obtain ⟨x,hx,hS⟩ := ((h.frequently (ball_mem_nhds c hr.1)).and_eventually y).exists
  have b : ContinuousOn (fun z => dist (f z) c) S :=
    continuous_dist.comp_continuousOn ((a.1.mono inter_subset_right).prodMk continuousOn_const)
  filter_upwards [y] with z hz
  by_contra! n
  obtain ⟨w,hw,hw'⟩ := v.intermediate_value hS hz b
    (show r ∈ Icc (dist (f x) c) (dist (f z) c) from
      ⟨(mem_ball.mp hx).le,hr.2.le.trans n⟩)
  exact q hw.1 hw.2 hw'

theorem Branch.joint (a : Branch f)
    (h : Tendsto (f ∘ spectralPoint l) (𝓝[>] 0) (𝓝 c)) :
    Tendsto f (𝓝[upper] (l:ℂ)) (𝓝 c) :=
  a.extend (MapClusterPt.of_comp (vertical_upper l) h.mapClusterPt)

theorem nearby {X : Type} [TopologicalSpace X] {g : ℂ → X} {x : X}
    (h : Tendsto g (𝓝[upper] (l:ℂ)) (𝓝 x)) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∀ᶠ y : ℝ in 𝓝 l, ∀ᶠ t in 𝓝[>] (0:ℝ), g (spectralPoint y t) ∈ s := by
  have b := eventually_nhdsWithin_iff.mp (h.eventually hs)
  filter_upwards [(Complex.continuous_ofReal.tendsto l).eventually
    (eventually_eventually_nhds.mpr b)] with y hy
  exact (vertical_upper y).eventually (eventually_nhdsWithin_iff.mpr hy)

theorem boundary_continuous {g : ℂ → ℂ} {S : Set ℝ} {v : ℝ → ℂ}
    (h : ∀ x ∈ S, Tendsto g (𝓝[upper] (x:ℂ)) (𝓝 (v x))) : ContinuousOn v S := by
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (nearby (h x hx) (closedBall_mem_nhds _ (half_pos p)))]
    with y hy e
  exact (mem_closedBall.mp (isClosed_closedBall.mem_of_tendsto
    ((h _ hy).comp (vertical_upper y)) e)).trans_lt (half_lt_self p)

end GaussianWave.CavitySystem

end

/-!
# Positive finite vertical limits persist in a neighborhood
-/

noncomputable section
namespace GaussianWave.CavitySystem
open Polynomial Filter Topology Set Metric
open scoped Classical

def Good (f : ℂ → ℂ) (l : ℝ) :=
  ∃ c : ℂ, Tendsto (f ∘ spectralPoint l) (𝓝[>] 0) (𝓝 c) ∧ 0 < c.im

theorem Branch.open_good {f : ℂ → ℂ} (a : Branch f) : IsOpen {l | Good f l} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro l ⟨c,h,p⟩
  have m : upper ∈ 𝓝 c := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds p
  obtain ⟨r,hr,u⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
  have n := nearby (a.joint h) (closedBall_mem_nhds c hr)
  filter_upwards [n] with y hy
  obtain ⟨z,hz,t⟩ := (isCompact_closedBall c r).exists_mapClusterPt
    (f := 𝓝[>] (0:ℝ)) (u := f ∘ spectralPoint y) (le_principal_iff.mpr hy)
  exact ⟨z,(a.extend (MapClusterPt.of_comp (vertical_upper y) t)).comp (vertical_upper y),u hz⟩

end GaussianWave.CavitySystem

end

/-!
# The actual cone resolvents solve a finite polynomial system
-/

noncomputable section
namespace GaussianWave.TypedTree
open CavitySystem Filter Topology Set
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V)

def EndTypes := {e : I × I // ∃ y, ∃ i : Fin (B.deg (D.ty y)),
    D.ty (D.nbr y i) = e.1 ∧ D.ty y = e.2}

instance : Fintype D.EndTypes := Fintype.ofFinite {e : I × I // ∃ y,
    ∃ i : Fin (B.deg (D.ty y)), D.ty (D.nbr y i) = e.1 ∧ D.ty y = e.2}

def direction {x y : V} (p : D.graph.Adj x y) : D.EndTypes :=
  ⟨(D.ty x,D.ty y),by
    obtain ⟨i,e⟩ := D.nbr_onto p.symm
    exact ⟨y,i,congrArg D.ty e,rfl⟩⟩

def baseVertex (e : D.EndTypes) := e.property.choose

def parentPort (e : D.EndTypes) : Fin (B.deg (D.ty (D.baseVertex e))) :=
  e.property.choose_spec.choose

def incoming (e : D.EndTypes) := D.nbr (D.baseVertex e) (D.parentPort e)

def exits (e : D.EndTypes) := Finset.univ.erase (D.parentPort e)

def nextDir (e : D.EndTypes) (j : D.exits e) : D.EndTypes :=
  D.direction (D.nbr_adj (D.baseVertex e) j.val)

def message (z : ℂ) (e : D.EndTypes) :=
  D.column (D.cone (D.incoming e) (D.baseVertex e)) z (D.baseVertex e) (D.baseVertex e)

def cavityEntry (x y : V) (z : ℂ) := D.column (D.cone x y) z y y

theorem reads {z : ℂ} (hz : z ∈ upper) {x y : V} (p : D.graph.Adj x y) :
    D.message z (D.direction p) = D.cavityEntry x y z := by
  let e := D.direction p
  exact (D.columns hz).cavity_type (D.nbr_adj (D.baseVertex e) (D.parentPort e)).symm p
    e.property.choose_spec.choose_spec.1 e.property.choose_spec.choose_spec.2

theorem physical_message {z : ℂ} (hz : z ∈ upper) :
    Physical D.nextDir z (D.message z) := by
  refine ⟨hz,fun e => D.diagonal_positive _ hz _,?_⟩
  funext e
  change D.message z e * (-z - ∑ j : D.exits e, D.message z (D.nextDir e j)) - 1 = 0
  have t : (∑ j : D.exits e, D.message z (D.nextDir e j)) =
      ∑ i ∈ D.exits e, D.cavityEntry (D.baseVertex e) (D.nbr (D.baseVertex e) i) z := by
    rw [← Finset.sum_coe_sort (D.exits e)]
    exact Finset.sum_congr rfl fun j _ => D.reads hz (D.nbr_adj (D.baseVertex e) j.val)
  rw [t]
  exact sub_eq_zero.mpr ((D.columns hz).deleted (D.baseVertex e) (D.parentPort e))

theorem algebraic_cavity {x y : V} (p : D.graph.Adj x y) : Branch (D.cavityEntry x y) := by
  obtain ⟨q,d,b⟩ := algebraic D.nextDir (D.direction p)
  refine ⟨?_,q,d,?_⟩
  · intro z hz
    exact ((coordinate y).continuous.continuousAt.comp
      (D.column_continuous _ (D.outside_spectrum _ hz) y)).continuousWithinAt
  intro z hz
  rw [← D.reads hz p]
  exact b _ _ (D.physical_message hz)

end GaussianWave.TypedTree

end

/-!
# Openness of the regular set for an expanding tree
-/

noncomputable section
namespace GaussianWave.TypedTree
open CavitySystem Filter Topology Set
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V)
variable (E : Expanding B) {l : ℝ}

include E

theorem regular_cavities :
    D.IsRegular l ↔ ∀ x y, D.graph.Adj x y → Good (D.cavityEntry x y) l := by
  refine ⟨fun r => r.2.cavity, fun h => (regular_iff E).mpr ⟨?_,h⟩⟩
  intro x
  choose u t p using fun i => h x _ (D.nbr_adj x i)
  have m : 0 < (∑ i, u i).im := by
    rw [Complex.im_sum]
    apply Finset.sum_pos (fun i _ => p i)
    exact ⟨⟨0,lt_of_lt_of_le (by decide) (E.min_degree _)⟩,Finset.mem_univ _⟩
  have n : -(l:ℂ) - ∑ i, u i ≠ 0 := by
    intro eq
    have e := congrArg Complex.im eq
    simp only [Complex.sub_im,Complex.neg_im,Complex.ofReal_im,Complex.zero_im] at e
    linarith
  refine ⟨_,(((spectral_boundary l).neg.sub (tendsto_finset_sum Finset.univ
    (fun i _ => t i))).inv₀ n).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have b : 0 < (spectralPoint l t).im := by simpa using ht
  exact (eq_inv_of_mul_eq_one_left ((D.columns b).diagonal x)).symm

theorem open_regular : IsOpen {l | D.IsRegular l} := by
  apply isOpen_iff_mem_nhds.mpr
  intro l hl
  have w : ∀ᶠ u : ℝ in 𝓝 l, ∀ e : D.EndTypes,
      Good (D.cavityEntry (D.incoming e) (D.baseVertex e)) u := by
    apply eventually_all.mpr
    intro e
    have p := (D.nbr_adj (D.baseVertex e) (D.parentPort e)).symm
    exact (D.algebraic_cavity p).open_good.mem_nhds ((D.regular_cavities E).mp hl _ _ p)
  filter_upwards [w] with t ht
  apply (D.regular_cavities E).mpr
  intro x y p
  obtain ⟨c,b,v⟩ := ht (D.direction p)
  refine ⟨c,b.congr' ?_,v⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact D.reads (z := spectralPoint t s) (by simpa [upper] using hs) p

end GaussianWave.TypedTree

end

/-!
# Joint Green limits and entrywise continuity on the regular set
-/

noncomputable section
namespace GaussianWave.TypedTree
open CavitySystem Filter Topology Set
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    (D : TypedTree B V)
open SimpleGraph SimpleGraph.Walk
variable (E : Expanding B) {l : ℝ} (h : D.IsRegular l) {x y : V}

theorem joint_cavity (p : D.graph.Adj x y) :
    Tendsto (D.cavityEntry x y) (𝓝[upper] (l:ℂ)) (𝓝 (h.2.data.h x y)) :=
  (D.algebraic_cavity p).joint (h.2.data.limit_h p).1

theorem joint_diagonal (x : V) :
    Tendsto (fun z => D.column univ z x x) (𝓝[upper] (l:ℂ)) (𝓝 (h.2.data.g x)) := by
  have t := h.2.data.degree_diagonal x
  rw [eq_inv_of_mul_eq_one_left t]
  have b : Tendsto (fun z : ℂ => z) (𝓝[upper] (l:ℂ)) (𝓝 (l:ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ((b.neg.sub (tendsto_finset_sum Finset.univ (fun i _ => D.joint_cavity h
    (D.nbr_adj x i)))).inv₀ (right_ne_zero_of_mul_eq_one t)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (eq_inv_of_mul_eq_one_left ((D.columns hz).diagonal x)).symm

theorem joint_path (p : D.graph.Walk x y) (hp : p.IsPath) :
    Tendsto (fun z => D.column univ z y x) (𝓝[upper] (l:ℂ))
      (𝓝 (D.green (h.2.data.boundary E) y x)) := by
  induction p with
  | @nil u =>
    rw [D.green_self, TypedTree.diagonal, h.2.data.boundary_g]
    exact D.joint_diagonal h _
  | @cons u v z ha q ih =>
    have e : D.path u z = cons ha (D.path v z) := by
      rw [D.path_eq hp, D.path_eq hp.of_cons]
    rw [D.green_symm,D.green_branch _ ha e,D.green_symm _ v z,
      TypedTree.cavity,h.2.data.boundary_h E ha.symm]
    apply ((D.joint_cavity h ha.symm).neg.mul (ih hp.of_cons)).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ((D.columns hw).along ha.symm e).symm

def greenLimit (l : ℝ) (x y : V) := limUnder (𝓝[>] (0:ℝ))
  (fun t => D.column univ (spectralPoint l t) x y)

include E h in
theorem joint_green (x y : V) :
    Tendsto (fun z => D.column univ z x y) (𝓝[upper] (l:ℂ)) (𝓝 (D.greenLimit l x y)) := by
  have a := D.joint_path E h (D.path y x) (D.simple y x)
  have e : D.greenLimit l x y = _ := (a.comp (vertical_upper l)).limUnder_eq
  rw [e]
  exact a

include E in
theorem covariance_continuous (Λ : Set ℝ) (r : ∀ l ∈ Λ, D.IsRegular l) :
    Types.Parts.CovarianceContinuous D Λ := by
  intro x y
  have u : ContinuousOn (fun l => D.greenLimit l x y) Λ :=
    boundary_continuous (fun l hl => D.joint_green E (r l hl) x y)
  apply (Complex.continuous_im.comp_continuousOn u).congr
  intro l hl
  exact (Complex.continuous_im.continuousAt.tendsto.comp
    ((D.joint_green E (r l hl) x y).comp (vertical_upper l))).limUnder_eq

end GaussianWave.TypedTree

end
