import GaussianWave.DegreeMatrix

/-! Contraction of the two-step cavity product in the upper half-plane
and the reverse discriminant criterion for boundary roots. -/
noncomputable section
namespace GaussianWave.Biregular
open CavitySystem Filter Topology Set
open scoped Classical
variable {p q l : ℝ} {u v z : ℂ}

theorem im_equation (h : u * (-z - (p:ℂ)*v) = 1) :
    u.im = ‖u‖^2 * (z.im + p * v.im) := by
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,
    Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im] at a b
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  linear_combination u.re*b - u.im*a

theorem product_bound (aq : 0 < q)
    (e : 0 < z.im) (s : 0 < u.im) (t : 0 < v.im)
    (h : u * (-z - (p:ℂ)*v) = 1) (g : v * (-z - (q:ℂ)*u) = 1) :
    p*q*‖u*v‖^2 ≤ 1 := by
  have a : ‖u‖^2 * (p*v.im) ≤ u.im :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left e.le) (sq_nonneg _)).trans_eq
      (im_equation h).symm
  have b : ‖v‖^2 * (q*u.im) ≤ v.im :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left e.le) (sq_nonneg _)).trans_eq
      (im_equation g).symm
  apply (mul_le_mul_iff_left₀ (mul_pos s t)).mp
  rw [norm_mul]
  linear_combination mul_le_mul a b (by positivity) s.le

theorem product_poly
    (h : u * (-z - (p:ℂ)*v) = 1) (g : v * (-z - (q:ℂ)*u) = 1) :
    (1 + p*(u*v)) * (1 + q*(u*v)) = z^2 * (u*v) := by
  linear_combination -(1+q*(u*v))*h + z*u*g

theorem negative_disc (n : l ≠ 0) (k : q ≠ 0)
    (h : quadratic p q (l:ℂ) u = 0) (e : 0 < u.im) :
    (l^2 + q - p)^2 < 4*q*l^2 := by
  unfold quadratic at h
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.zero_re,Complex.zero_im] at a b
  have t : u.im * (2*q*l*u.re + (l^2+q-p)) = 0 := by linear_combination b
  have w := (mul_eq_zero.mp t).resolve_left e.ne'
  have y : (l^2 + q - p)^2 + (2*q*l*u.im)^2 = 4*q*l^2 := by
    linear_combination -4*q*l*a + (l^2+q-p+2*q*l*u.re)*w
  linarith [sq_pos_of_ne_zero (show 2*q*l*u.im ≠ 0 from
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero k) n) e.ne')]

theorem of_negative_disc (a : 0 < p) (b : 0 < q)
    (h : (l^2 + q - p)^2 < 4*q*l^2) : inside p q l := by
  have r : 4*q*l^2 - (l^2 + q - p)^2 =
      (l^2-(Real.sqrt p-Real.sqrt q)^2)*((Real.sqrt p+Real.sqrt q)^2-l^2) := by
    have k := Real.sq_sqrt a.le
    have j := Real.sq_sqrt b.le
    generalize hx : Real.sqrt p = s at *
    generalize hy : Real.sqrt q = t at *
    rw [← k,← j]
    ring
  have x := sub_pos.mpr h
  rw [r,← sq_abs l] at x
  have c := Real.sqrt_pos.mpr a
  have d := Real.sqrt_pos.mpr b
  rcases mul_pos_iff.mp x with z|z
  · constructor
    · nlinarith [z.1,abs_nonneg l]
    nlinarith [z.2,abs_nonneg l]
  nlinarith [z.1,z.2,mul_pos c d]

end GaussianWave.Biregular

end

/-! A common pair of equations for regular and biregular trees. -/
noncomputable section
namespace GaussianWave.Biregular
open CavitySystem Filter Topology Set
open scoped Classical
variable {p q l : ℝ} {u v z : ℂ}
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {x y : V}

theorem full_pair (a : D.graph.Adj x y) (hz : z ∈ upper) :
    D.fullEntry y z * (1 - D.cavityEntry x y z * D.cavityEntry y x z) =
      D.cavityEntry x y z := by
  obtain ⟨i,hi⟩ := D.nbr_onto a.symm
  have f : D.fullEntry y z * (-z - ∑ j, D.cavityEntry y (D.nbr y j) z) = 1 :=
    (D.columns hz).diagonal y
  have t : D.cavityEntry (D.nbr y i) y z *
      (-z - ∑ j ∈ Finset.univ.erase i, D.cavityEntry y (D.nbr y j) z) = 1 :=
    (D.columns hz).deleted y i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at f
  rw [hi] at f t
  linear_combination D.cavityEntry x y z * f - D.fullEntry y z * t

structure Alternation (D : TypedTree B V) (p q : ℝ) where
  expand : Expanding B
  positive : 0 < q
  order : q ≤ p
  branch : 1 < p*q
  f : V → ℝ
  ends : ∀ {x y}, D.graph.Adj x y →
    (f y = p ∧ f x = q) ∨ (f y = q ∧ f x = p)
  deleted : ∀ {x y z}, z ∈ upper → D.graph.Adj x y →
    D.cavityEntry x y z * (-z - (f y : ℂ)*D.cavityEntry y x z) = 1

namespace Alternation
variable (S : Alternation D p q)
include S

theorem pos : 0 < p := S.positive.trans_le S.order

theorem neighbor (y : V) : ∃ x, D.graph.Adj x y :=
  ⟨_,(D.nbr_adj y ⟨0,lt_of_lt_of_le (by decide) (S.expand.min_degree _)⟩).symm⟩

theorem f_pos (x : V) : 0 < S.f x := by
  obtain ⟨y,a⟩ := S.neighbor x
  rcases S.ends a with t|t <;> rw [t.1]
  · exact S.pos
  exact S.positive

theorem poly (a : D.graph.Adj x y) (z : ℂ) (hz : z ∈ upper) :
    quadratic (S.f y) (S.f x) z (D.cavityEntry x y z) = 0 :=
  eliminate (S.deleted hz a) (S.deleted hz a.symm)

theorem bound (a : D.graph.Adj x y) (hz : z ∈ upper) :
    p*q*‖D.cavityEntry x y z * D.cavityEntry y x z‖^2 ≤ 1 := by
  have e : p*q = S.f y * S.f x := by
    rcases S.ends a with ⟨d,c⟩|⟨d,c⟩ <;> rw [d,c]
    ring
  rw [e]
  exact product_bound (S.f_pos x) hz (D.diagonal_positive _ hz _)
    (D.diagonal_positive _ hz _) (S.deleted hz a) (S.deleted hz a.symm)

theorem cavity_limit (n : l ≠ 0) (a : D.graph.Adj x y) :
    Tendsto (D.cavityEntry x y) (𝓝[upper] (l:ℂ)) (𝓝 (edgeValue (D.cavityEntry x y) l)) :=
  quadratic_limit (D.algebraic_cavity a) (S.poly a) (S.f_pos x).ne' n

theorem full_limit (n : l ≠ 0) (a : D.graph.Adj x y) :
    let u := edgeValue (D.cavityEntry x y) l
    let v := edgeValue (D.cavityEntry y x) l
    Tendsto (D.fullEntry y) (𝓝[upper] (l:ℂ)) (𝓝 (u / (1-u*v))) := by
  intro u v
  haveI : NeBot (𝓝[upper] (l:ℂ)) := (vertical_upper l).neBot
  have t := S.cavity_limit n a
  have e := t.mul (S.cavity_limit n a.symm)
  have b : p*q*‖u*v‖^2 ≤ 1 := le_of_tendsto ((e.norm.pow 2).const_mul (p*q))
    (eventually_mem_nhdsWithin.mono fun _ h => S.bound a h)
  have h : 1 - u*v ≠ 0 := by
    intro w
    rw [← sub_eq_zero.mp w,norm_one,one_pow,mul_one] at b
    exact S.branch.not_ge b
  apply (t.div (e.const_sub 1) h).congr'
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  have c := S.bound a hz
  have w : 1 - D.cavityEntry x y z * D.cavityEntry y x z ≠ 0 := by
    intro s
    rw [← sub_eq_zero.mp s,norm_one,one_pow,mul_one] at c
    exact S.branch.not_ge c
  exact (div_eq_iff w).mpr (full_pair a hz).symm

theorem finite (n : l ≠ 0) : D.finiteBoundary l := by
  refine ⟨fun y => ?_,fun _ _ a => S.cavity_limit n a⟩
  obtain ⟨x,a⟩ := S.neighbor y
  haveI : NeBot (𝓝[upper] (l:ℂ)) := (vertical_upper l).neBot
  have e := S.full_limit n a
  rwa [edgeValue,e.limUnder_eq]

end Alternation

end GaussianWave.Biregular

end

/-! Off zero, regularity is the strict band condition and spectral
membership is the closed band condition. -/
noncomputable section
namespace GaussianWave.Biregular
open CavitySystem Filter Topology Set
open scoped Classical
variable {p q l : ℝ} {u v z : ℂ}
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {x y : V}
namespace Alternation
variable (S : Alternation D p q)
include S

theorem regular_iff (n : l ≠ 0) : D.IsRegular l ↔ inside p q l := by
  rw [D.regular_cavities S.expand]
  constructor
  · intro t
    obtain ⟨y⟩ := D.tree.isConnected.nonempty
    obtain ⟨x,a⟩ := S.neighbor y
    obtain ⟨w,k,h⟩ := t x y a
    have e : quadratic (S.f y) (S.f x) (l:ℂ) w = 0 := by
      have u : Continuous (fun z : ℂ × ℂ => quadratic (S.f y) (S.f x) z.1 z.2) := by
        unfold quadratic
        fun_prop
      apply tendsto_nhds_unique ((u.tendsto ((l:ℂ),w)).comp
        ((spectral_boundary l).prodMk_nhds k))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact (S.poly a (spectralPoint l r) (by change 0 < (spectralPoint l r).im; simpa using hr)).symm
    have v := negative_disc n (S.f_pos x).ne' e h
    apply of_negative_disc S.pos S.positive
    rcases S.ends a with ⟨u,b⟩|⟨u,b⟩ <;> rw [u,b] at v
    · exact v
    linarith
  intro h x y a
  refine good_root (D.algebraic_cavity a) (S.poly a)
    (fun _ hz => D.diagonal_positive _ hz _) (S.f_pos x).ne' n ?_
  have e := discriminant S.pos S.positive h S.order
  rcases S.ends a with ⟨u,b⟩|⟨u,b⟩ <;> rw [u,b]
  · exact e
  linarith

theorem inside_spectrum (h : Real.sqrt p - Real.sqrt q ≤ |l|)
    (k : |l| ≤ Real.sqrt p + Real.sqrt q) : (l:ℂ) ∈ spectrum ℂ D.A := by
  let f (x : ℝ) := if l < 0 then -x else x
  have c : Continuous f := by unfold f; split <;> fun_prop
  have e : f |l| = l := by
    unfold f
    split
    next t => rw [abs_of_neg t,neg_neg]
    next t => exact abs_of_nonneg (le_of_not_gt t)
  have a : IsClosed {t : ℝ | (f t : ℂ) ∈ spectrum ℂ D.A} :=
    (spectrum.isClosed D.A).preimage (Complex.continuous_ofReal.comp c)
  have v : Ioo (Real.sqrt p - Real.sqrt q) (Real.sqrt p + Real.sqrt q) ⊆
      {t : ℝ | (f t : ℂ) ∈ spectrum ℂ D.A} := by
    intro t ht
    have b : inside p q (f t) := by
      have z : 0 ≤ t := (sub_nonneg.mpr (Real.sqrt_le_sqrt S.order)).trans ht.1.le
      have m : |f t| = t := by unfold f; split <;> simp [abs_of_nonneg z]
      exact ⟨m.symm ▸ ht.1,m.symm ▸ ht.2⟩
    exact ((S.regular_iff (inside_nonzero S.order b)).mpr b).1
  have t := closure_minimal v a
  have b := Real.sqrt_pos.mpr S.positive
  rw [closure_Ioo (by linarith)] at t
  have j : (f |l| : ℂ) ∈ spectrum ℂ D.A := t ⟨h,k⟩
  rwa [e] at j

theorem spectrum_iff (n : l ≠ 0) :
    (l:ℂ) ∈ spectrum ℂ D.A ↔
      Real.sqrt p - Real.sqrt q ≤ |l| ∧ |l| ≤ Real.sqrt p + Real.sqrt q := by
  refine ⟨fun a => ?_,fun h => S.inside_spectrum h.1 h.2⟩
  by_contra k
  have t : ∀ᶠ m in 𝓝 l, m ≠ 0 ∧ ¬inside p q m := by
    have v := (isClosed_Icc.preimage continuous_abs).isOpen_compl.mem_nhds
      (show l ∈ ((fun x : ℝ => |x|) ⁻¹' Icc (Real.sqrt p - Real.sqrt q)
        (Real.sqrt p + Real.sqrt q))ᶜ from k)
    filter_upwards [eventually_ne_nhds n,v] with m b j
    exact ⟨b,fun u => j ⟨u.1.le,u.2.le⟩⟩
  obtain ⟨u,v,_,m,h⟩ := exists_Icc_mem_subset_of_mem_nhds t
  have y := Icc_mem_nhds_iff.mp m
  obtain ⟨x,e⟩ := D.support_diagonals ((spectrum.algebraMap_mem_iff ℂ).mp a) y
  apply e
  apply D.real_gap x (y.1.trans y.2)
  intro s hs
  have w := S.finite (h hs).1
  exact ⟨w,w.exceptional_real S.expand (fun r => (h hs).2 ((S.regular_iff (h hs).1).mp r)) _⟩

theorem exception_iff (n : l ≠ 0) :
    l ∈ D.nonregular ↔ |l| = Real.sqrt p - Real.sqrt q ∨ |l| = Real.sqrt p + Real.sqrt q := by
  change (l:ℂ) ∈ spectrum ℂ D.A ∧ ¬D.IsRegular l ↔ _
  rw [S.spectrum_iff n,S.regular_iff n,inside]
  have e := Real.sqrt_pos.mpr S.positive
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    by_cases m : |l| = Real.sqrt p - Real.sqrt q
    · exact Or.inl m
    exact Or.inr (le_antisymm v (le_of_not_gt fun a => h ⟨lt_of_le_of_ne u (Ne.symm m),a⟩))
  rintro (h|h) <;> rw [h] <;> constructor <;> [constructor;intro a;constructor;intro a] <;>
    linarith

end Alternation

end GaussianWave.Biregular

end

/-! The two regular-tree endpoints and the alternating specialization. -/
noncomputable section
namespace GaussianWave.Biregular
open CavitySystem Filter Topology Set
open scoped Classical
variable {p q l : ℝ} {u v z : ℂ}

namespace Data
variable {B : Types Bool} {V : Type} (b : Data B) (D : TypedTree B V)
def alternating (b : Data B) : Alternation D (forward B true) (forward B false) where
  expand := b.expanding
  positive := b.positive false
  order := b.sorted
  branch := by
    have a : 2 ≤ forward B true := by
      unfold forward
      exact_mod_cast (show 2 ≤ B.deg true - 1 by have := b.large; omega)
    have d : 1 ≤ forward B false := by
      unfold forward
      exact_mod_cast (show 1 ≤ B.deg false - 1 by have := b.small; omega)
    nlinarith
  f x := forward B (D.ty x)
  ends := by
    intro x y h
    rw [b.opposite h]
    cases D.ty x <;> simp
  deleted := fun h a => b.deleted h a

include b in
theorem spectrum_nonzero (n : l ≠ 0) :
    (l:ℂ) ∈ spectrum ℂ D.A ↔
    Real.sqrt (forward B true) - Real.sqrt (forward B false) ≤ |l| ∧
      |l| ≤ Real.sqrt (forward B true) + Real.sqrt (forward B false) :=
  (b.alternating D).spectrum_iff n

include b in
theorem equal_exception (d : B.deg false = B.deg true) :
    D.nonregular = {-2 * Real.sqrt (forward B true), 2 * Real.sqrt (forward B true)} := by
  ext l
  have u := Real.sqrt_pos.mpr (b.positive true)
  by_cases h : l = 0
  · subst l
    simp only [TypedTree.nonregular,mem_setOf_eq,b.at_zero d D,not_true,and_false,
      mem_insert_iff,mem_singleton_iff,false_iff,not_or]
    constructor <;> linarith
  rw [(b.alternating D).exception_iff h,same_forward d false,sub_self,
      abs_eq_zero,or_iff_right h,mem_insert_iff,mem_singleton_iff]
  rw [abs_eq (by positivity)]
  constructor <;> rintro (r|r) <;> first | left; linarith | right; linarith

end Data
end GaussianWave.Biregular

namespace GaussianWave.Band
open CavitySystem Set
variable {B : Types Unit} {V : Type} (E : Expanding B) (D : TypedTree B V)

def alternating (E : Expanding B) : Biregular.Alternation D (forward B) (forward B) where
  expand := E
  positive := forward_pos E
  order := le_rfl
  branch := by
    obtain ⟨i,k⟩ := E.branch
    have a : 2 ≤ forward B := by
      unfold forward
      change 3 ≤ B.deg () at k
      exact_mod_cast (show 2 ≤ B.deg () - 1 by omega)
    nlinarith
  f _ := forward B
  ends _ := Or.inl ⟨rfl,rfl⟩
  deleted := by
    intro x y z h a
    have e : D.cavityEntry y x z = D.cavityEntry x y z :=
      (D.columns h).cavity_type a.symm a (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [e]
    exact Band.deleted (D.columns h) a

include E in
theorem endpoints :
    D.nonregular = {-2 * Real.sqrt (forward B),2 * Real.sqrt (forward B)} := by
  ext l
  have u := Real.sqrt_pos.mpr (forward_pos E)
  by_cases h : l = 0
  · subst l
    have t : D.IsRegular 0 := (regular_band E).mpr (by have := forward_pos E; linarith)
    simp only [TypedTree.nonregular,mem_setOf_eq,t,not_true,and_false,mem_insert_iff,
      mem_singleton_iff,false_iff,not_or]
    constructor <;> linarith
  rw [(alternating D E).exception_iff h,sub_self,abs_eq_zero,or_iff_right h,mem_insert_iff,
    mem_singleton_iff,abs_eq (by positivity)]
  constructor <;> rintro (r|r) <;> first | left; linarith | right; linarith

end GaussianWave.Band

end

/-! The physical branch at zero is selected by the two-step product
bound. The limit follows directly without choosing a square-root branch. -/
noncomputable section
namespace GaussianWave.Biregular
open CavitySystem Filter Topology Set
open scoped Classical
variable {p q l : ℝ} {u v z : ℂ}

theorem zero_squeeze {r : ℂ} (a : 0 < q) (k : q < p) (b : 1 < p*q)
    (h : p*q*‖r‖^2 ≤ 1)
    (e : (1 + p*r)*(1 + q*r) = z^2*r) :
    ‖1 + (p:ℂ)*r‖ ≤ ‖z‖^2 / (1 - Real.sqrt (q/p)) := by
  have d : 0 < p := a.trans k
  have w : q/p < 1 := (div_lt_one d).mpr k
  have t : 0 < 1 - Real.sqrt (q/p) := sub_pos.mpr
    ((Real.sqrt_lt' one_pos).mpr (by simpa using w))
  have j : ‖r‖^2 ≤ 1 :=
    (le_mul_of_one_le_left (sq_nonneg _) b.le).trans h
  have m : ‖r‖ ≤ 1 := by nlinarith
  have s : ‖(q:ℂ)*r‖ ≤ Real.sqrt (q/p) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a]
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ d).mpr
    linear_combination q * h
  have g := norm_sub_norm_le (1:ℂ) (-(q:ℂ)*r)
  rw [neg_mul,norm_neg,norm_one,sub_neg_eq_add] at g
  rw [le_div_iff₀ t]
  apply le_trans (mul_le_mul_of_nonneg_left ((sub_le_sub_left s 1).trans g) (norm_nonneg _))
  rw [← norm_mul,e,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) m

variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {x y : V}
namespace Alternation
variable (S : Alternation D p q)
include S

theorem equation (a : D.graph.Adj x y) (hz : z ∈ upper) :
    let r := D.cavityEntry x y z * D.cavityEntry y x z
    (1 + p*r)*(1 + q*r) = z^2*r := by
  have e := product_poly (S.deleted hz a) (S.deleted hz a.symm)
  rcases S.ends a with ⟨v,w⟩|⟨v,w⟩ <;> rw [v,w] at e
  · exact e
  exact (mul_comm _ _).trans e

theorem at_origin (a : D.graph.Adj x y) (k : q < p) :
    Tendsto (fun z => D.cavityEntry x y z * D.cavityEntry y x z)
      (𝓝[upper] 0) (𝓝 (-(1:ℂ) / p)) := by
  let r (z : ℂ) := D.cavityEntry x y z * D.cavityEntry y x z
  have u : Tendsto (fun z : ℂ => z) (𝓝[upper] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have t : Tendsto (fun z => 1 + (p:ℂ)*r z) (𝓝[upper] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (u.norm.pow 2).div_const (1 - Real.sqrt (q/p))
    rw [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div] at h
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun _ hz =>
        zero_squeeze S.positive k S.branch (S.bound a hz) (S.equation a hz)) h
  have c := (t.sub_const 1).div_const (p:ℂ)
  rw [zero_sub] at c
  apply c.congr
  intro z
  change (1 + (p:ℂ)*r z - 1) / p = r z
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (by exact_mod_cast S.pos.ne')]

theorem residue (a : D.graph.Adj x y) (k : q < p) :
    Tendsto (fun z => z * D.fullEntry y z) (𝓝[upper] 0)
      (𝓝 (((S.f y - p)/(p+1) : ℝ) : ℂ)) := by
  have t := S.at_origin a k
  have h : 1 - (-(1:ℂ) / p) ≠ 0 := by
    have e : 0 < 1 - (-1 / p) := by have := S.pos; exact sub_pos.mpr (by
      have := div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) this
      linarith)
    exact_mod_cast e.ne'
  have s := (((t.const_mul (S.f y:ℂ)).const_sub (-1)).div (t.const_sub 1) h)
  have w : (-1 - (S.f y:ℂ)*(-1/p)) / (1 - (-1/p)) =
      (((S.f y - p)/(p+1) : ℝ) : ℂ) := by
    have m : (p:ℂ) ≠ 0 := by exact_mod_cast S.pos.ne'
    have n : (p:ℂ) + 1 ≠ 0 := by exact_mod_cast (add_pos S.pos one_pos).ne'
    rw [div_eq_iff h]
    push_cast
    field_simp
    ring
  rw [w] at s
  apply s.congr'
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  have e : 1 - D.cavityEntry x y z * D.cavityEntry y x z ≠ 0 := by
    intro v
    have t := S.bound a hz
    rw [← sub_eq_zero.mp v,norm_one,one_pow,mul_one] at t
    exact S.branch.not_ge t
  apply (div_eq_iff e).mpr
  rw [mul_assoc z,full_pair a hz]
  linear_combination S.deleted hz a

end Alternation

end GaussianWave.Biregular

end

/-! The diagonal and weighted spectral atoms at zero. No other
nonregular point contributes to the exceptional mass. -/
noncomputable section
namespace GaussianWave.Biregular
open CavitySystem Filter Topology Set
open scoped Classical
variable {p q l : ℝ} {u v z : ℂ}
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}
    {D : TypedTree B V} {x y : V}

open MeasureTheory IntervalApprox TypedTree

theorem support_atom (x : V)
    (e : (D.spectralMeasure (unitVector x)).real {l} ≠ 0) : (l:ℂ) ∈ spectrum ℂ D.A := by
  apply spectrum.algebraMap_mem ℂ (R := ℝ)
  by_contra h
  apply e
  apply (measureReal_eq_zero_iff).mpr
  apply measure_mono_null _ (ae_iff.mp (D.spectral_ae (unitVector x)))
  rintro s (rfl : s = l)
  exact h

namespace Alternation
variable (S : Alternation D p q)
include S

theorem zero_atom (k : q < p) (y : V) :
    (D.spectralMeasure (unitVector y)).real {0} = (p - S.f y)/(p+1) := by
  obtain ⟨x,a⟩ := S.neighbor y
  have g := vertical_upper 0
  rw [Complex.ofReal_zero] at g
  have t := (Complex.continuous_re.continuousAt.tendsto.comp ((S.residue a k).comp g)).neg
  rw [Complex.ofReal_re,← neg_div,neg_sub] at t
  refine tendsto_nhds_unique_of_eventuallyEq (integral_atom _ 0) t ?_
  filter_upwards [self_mem_nhdsWithin] with η (h : 0 < η)
  rw [D.eval_unit _ (continuous_window 0 h),D.window_full 0 h]
  change η * (D.fullEntry y (spectralPoint 0 η)).im =
    -(spectralPoint 0 η * D.fullEntry y (spectralPoint 0 η)).re
  rw [Complex.mul_re,spectral_im]
  simp [spectralPoint]

theorem exception_mass (E : Expanding B) : D.traceMass E D.nonregular = D.traceMass E {0} := by
  unfold TypedTree.traceMass
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (B.w i * ·)
  let x := D.root E i
  let μ := D.spectralMeasure (unitVector x)
  let T := (D.nonregular_finite E).toFinset
  have h : (↑T : Set ℝ) = D.nonregular := (D.nonregular_finite E).coe_toFinset
  change μ.real D.nonregular = μ.real {0}
  rw [← h,← sum_measureReal_singleton]
  apply Finset.sum_eq_single 0
  · intro l _ n
    exact D.finite_atom x (S.finite n)
  intro z
  by_contra a
  have b := support_atom x a
  have t : D.IsRegular 0 := by
    by_contra e
    exact z (show (0:ℝ) ∈ (↑T : Set ℝ) by rw [h]; exact ⟨b,e⟩)
  exact a (D.atom_zero E x (D.regular_atom E t))

end Alternation
namespace Data
variable {C : Types Bool} (b : Data C) (T : TypedTree C V)
include b

theorem left_weight :
    C.w false * ((C.deg true:ℝ) + C.deg false) = C.deg true := by
  have w := C.balance false true
  simp only [b.cross,Bool.not_true,Bool.not_false,Finset.filter_true,Finset.card_univ,
    Fintype.card_fin] at w
  rw [mul_add,w,← add_mul,add_comm (C.w false)]
  have h := C.normalized
  rw [Fintype.sum_bool] at h
  rw [h,one_mul]

theorem zero_mass (E : Expanding C) :
    T.traceMass E {0} =
      ((C.deg true:ℝ)-C.deg false)/(C.deg true+C.deg false : ℝ) := by
  rcases b.order.eq_or_lt with d|d
  · rw [T.regular_atom E (b.at_zero d T),d,sub_self,zero_div]
  have k : forward C false < forward C true := by
    rw [← add_lt_add_iff_right (1:ℝ),b.degree,b.degree]
    exact_mod_cast d
  have g (i : Bool) := (b.alternating T).zero_atom k (T.root E i)
  change ∀ i, _ = (forward C true - forward C (T.ty (T.root E i))) / _ at g
  simp only [T.root_type] at g
  rw [TypedTree.traceMass,Fintype.sum_bool,g,g,sub_self,zero_div,mul_zero,zero_add]
  have x : 0 < (C.deg true:ℝ) := Nat.cast_pos.mpr (by have := b.large; omega)
  rw [b.degree,show forward C true - forward C false = (C.deg true:ℝ)-C.deg false by
    rw [← b.degree,← b.degree]; ring]
  have y : 0 < (C.deg true:ℝ)+C.deg false := by positivity
  rw [← mul_div_assoc,div_eq_div_iff x.ne' y.ne',mul_right_comm,b.left_weight,mul_comm]

theorem exception_mass (E : Expanding C) :
    T.traceMass E T.nonregular =
      ((C.deg true:ℝ)-C.deg false)/(C.deg true+C.deg false : ℝ) :=
  ((b.alternating T).exception_mass E).trans (b.zero_mass T E)

end Data

end GaussianWave.Biregular

end

/-! Five nonregular points in the unequal case and the explicit
lower fraction for every basis in all three graph models. -/
noncomputable section
namespace GaussianWave.Biregular
open CavitySystem Filter Topology Set
open scoped Classical
variable {p q l : ℝ} {u v z : ℂ}

open TypedTree Types.Parts Counting Config Config.Numbering
attribute [local instance 2000] Types.Parts.shFinite

namespace Data
variable {B : Types Bool} {V : Type} (b : Data B) (D : TypedTree B V)
    (d : B.deg false < B.deg true)
include b d

theorem positive_mass : 0 < D.traceMass b.expanding {0} := by
  rw [b.zero_mass]
  have u : 0 < (B.deg true : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt d
  exact div_pos (sub_pos.mpr (Nat.cast_lt.mpr d)) (by positivity)

theorem zero_point : (0:ℝ) ∈ D.nonregular ∧ Module.End.HasEigenvalue D.A.toLinearMap 0 := by
  have e : ∃ x, (D.spectralMeasure (unitVector x)).real {0} ≠ 0 := by
    by_contra! k
    have w := b.positive_mass D d
    simp [traceMass,k] at w
  obtain ⟨x,h⟩ := e
  exact ⟨⟨support_atom x h,fun r => (b.positive_mass D d).ne' (D.regular_atom b.expanding r)⟩,
    by simpa using D.atom_eigenvalue _ h⟩

theorem five_points :
    let a := Real.sqrt (forward B true)
    let c := Real.sqrt (forward B false)
    D.nonregular = {0, a-c,-(a-c),a+c,-(a+c)} := by
  intro a c
  ext l
  by_cases n : l = 0
  · subst l
    simp [(b.zero_point D d).1]
  rw [(b.alternating D).exception_iff n]
  have t := Real.sqrt_le_sqrt b.sorted
  have m : 0 ≤ a-c := sub_nonneg.mpr t
  have y : 0 ≤ a+c := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change |l| = a-c ∨ |l| = a+c ↔ _
  simp only [abs_eq m,abs_eq y,mem_insert_iff,mem_singleton_iff,n,or_assoc,false_or]

omit d
theorem finite_count {δ : ℝ} (d : 0 < δ) :
    ∃ Λ : Set ℝ, IsCompact Λ ∧ (∀ l ∈ Λ, D.IsRegular l) ∧
      ∀ (F : Ensemble B) (u : ∀ P, F.allowed P) (j : ℕ) (ε : ℝ), 0 < ε →
      Tendsto (fun P : B.Parts => (F.law P (u P)).prob (fun g => ∃ v : P.Modes g,
        ((Finset.univ.filter (fun i => v.energy i ∈ Λ ∧
          Xi D b.expanding j (v.energy i) (P.modeLaw D b.expanding g v i) ≤ ε)).card : ℝ) <
          (2*B.deg false / (B.deg true+B.deg false : ℝ) - δ) * P.N)) (Types.Parts.large B) (𝓝 0) := by
  obtain ⟨Λ,c,r,w⟩ := Model.mass_corollary D b.expanding d
  have h : 0 < (B.deg true:ℝ) := Nat.cast_pos.mpr (by have := b.large; omega)
  have t : 1 - D.traceMass b.expanding D.nonregular =
      2*B.deg false / (B.deg true+B.deg false : ℝ) := by
    rw [b.exception_mass]
    field_simp
    ring
  rw [t] at w
  exact ⟨Λ,c,r,fun F u j ε a => (all_limit b.expanding).mp
    (w _ _ (F.model _ (fun n => u (Types.Parts.enumerate b.expanding n)) (increasing b.expanding)) j ε a)⟩

end Data
end GaussianWave.Biregular

namespace GaussianWave.Band
variable {B : Types Unit} {V : Type} (D : TypedTree B V) (E : Expanding B)

theorem exceptional_mass : D.traceMass E D.nonregular = 0 := by
  rw [(alternating D E).exception_mass]
  exact D.regular_atom E ((regular_band E).mpr (by have := forward_pos E; linarith))

end GaussianWave.Band

end
