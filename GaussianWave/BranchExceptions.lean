import GaussianWave.ClosedBands
import GaussianWave.ResolventPairing

/-! The branch length in the exceptional set agrees with the actual
number of internal degree-two vertices on every outgoing corridor. -/
noncomputable section
namespace GaussianWave
open Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

theorem path_two (n : ℕ) : pathCoeff 2 n = (n:ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pathCoeff]
  | one => simp [pathCoeff]
  | more n p q =>
    rw [pathCoeff,q,p]
    push_cast
    ring

namespace Types
inductive Stops (B : Types I) : I × I → ℕ → Prop where
  | done {e} (h : 3 ≤ B.deg e.2) : Stops B e 0
  | step {e f n} (a : B.next e f) (t : Stops B f n) : Stops B e (n+1)

theorem next_unique {e f g : I × I} (a : B.next e f) (b : B.next e g) : f = g := by
  have rev {u v : I × I} (p : B.next u v) : B.next v.swap u.swap := by
    obtain ⟨j,d,i,k,n,h,t⟩ := p
    change v.1 = u.2 ∧ B.deg u.2 = 2 ∧ _
    obtain ⟨x,y⟩ := u
    obtain ⟨s,z⟩ := v
    simp only at j d
    subst s
    exact ⟨rfl,d,k,i,n.symm,t,h⟩
  exact Prod.swap_injective (previous_unique (rev a) (rev b))

theorem Stops.unique {e : I × I} {m n : ℕ} (a : B.Stops e m) (b : B.Stops e n) : m = n := by
  induction a generalizing n with
  | done t =>
    cases b with
    | done => rfl
    | step p _ => have e := p.1; have d := p.2.1; rw [← e] at d; omega
  | step q _ ih =>
    cases b with
    | done t => have e := q.1; have d := q.2.1; rw [← e] at d; omega
    | step p t =>
      have e := next_unique p q
      subst_vars
      exact congrArg Nat.succ (ih t)

end Types

theorem Chain.count {a b : I} {i : Fin (B.deg a)} {j : Fin (B.deg b)} {p q : ℝ}
    (c : Chain B 2 a i b j p q) :
    ∃ n : ℕ, p = -(n:ℝ) ∧ q = (n:ℝ)+1 ∧
      ∀ m, B.Stops (B.dst b j,b) m → B.Stops (a,B.dst a i) (n+m) := by
  induction c with
  | start s t =>
    refine ⟨0,by simp,by simp,fun m h => ?_⟩
    simpa only [t,s,zero_add] using h
  | @extend b j c k p q h d m ne u v ih =>
    obtain ⟨n,rfl,rfl,g⟩ := ih
    refine ⟨n+1,by push_cast; ring,by push_cast; ring,fun r t => ?_⟩
    have e : B.next (B.dst b j,b) (B.dst c k,c) := by
      rw [v]
      exact ⟨rfl,d,j,m,ne,rfl,u⟩
    rw [show n+1+r = n+(r+1) by omega]
    exact g _ (.step e t)

theorem Chain.stops {a b : I} {i : Fin (B.deg a)} {j : Fin (B.deg b)} {n : ℕ}
    (c : Chain B 2 a i b j (-pathCoeff 2 n) (pathCoeff 2 (n+1))) (t : 3 ≤ B.deg b) :
    B.Stops (a,B.dst a i) n := by
  obtain ⟨m,e,_,h⟩ := c.count
  rw [path_two,neg_inj,Nat.cast_inj] at e
  subst m
  exact h 0 (.done t)

theorem Expanding.stops (E : Expanding B) (a : Expanding.Branch B) (i) :
    B.Stops (a.val,B.dst a.val i) (E.branchLength a i) := by
  obtain ⟨_,_,d,c⟩ := (E.branch_length_exists a i).choose_spec
  exact (c 2).stops d

theorem TypedTree.Corridor.length_eq {D : TypedTree B V} {v : ℕ → V} {n : ℕ}
    (p : D.Corridor v n) (E : Expanding B) (a : Expanding.Branch B)
    (i : Fin (B.deg a.val)) (h : D.ty (v 0) = a.val)
    (u : D.ty (v 1) = B.dst a.val i) (d : 3 ≤ B.deg (D.ty (v (n+1)))) :
    E.branchLength a i = n := by
  obtain ⟨j,k,r,_,c⟩ := p.chain 2
  have t := c.stops d
  rw [← D.nbr_ty,r,h,u] at t
  exact (E.stops a i).unique t

end GaussianWave

end

/-! Exact examples of the Section 6 exceptional set. -/
noncomputable section
namespace GaussianWave
open Set
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {B : Types I}

theorem Expanding.excluded_high_degree (E : Expanding B) (d : ∀ a, 3 ≤ B.deg a) :
    E.excluded = {0} := by
  obtain ⟨i,hi⟩ := E.branch
  have t (a : Expanding.Branch B) :
      E.branchLength a = fun _ => 0 :=
    funext fun j => (E.stops a j).unique (.done (d _))
  have r (a : Expanding.Branch B) : Exclusions.bad (E.branchLength a) = {0} := by
    ext
    simp [Exclusions.bad,Exclusions.residual,t a,pathCoeff]
  letI : Nonempty (Expanding.Branch B) := ⟨⟨i,hi⟩⟩
  simp only [Expanding.excluded,r,iUnion_const]

theorem Band.excluded {B : Types Unit} (E : Expanding B) : E.excluded = {0} := by
  obtain ⟨i,hi⟩ := E.branch
  exact E.excluded_high_degree fun a => by rwa [Subsingleton.elim a i]

namespace Biregular.Data
variable {C : Types Bool} (b : Data C) (d : C.deg false = 2)
include b d

theorem one_internal (u : Expanding.Branch C) : b.expanding.branchLength u = fun _ => 1 := by
  obtain ⟨i,h⟩ := u
  cases i
  · exact False.elim (by omega)
  funext k
  apply (b.expanding.stops ⟨true,h⟩ k).unique
  rw [b.cross]
  have a : C.next (true,false) (false,true) := by
    let m : Fin (C.deg false) := ⟨0,by omega⟩
    let n : Fin (C.deg false) := ⟨1,by omega⟩
    exact ⟨rfl,d,m,n,by simp [m,n],b.cross _ _,b.cross _ _⟩
  exact .step a (.done h)

theorem excluded_iff {l : ℝ} :
    l ∈ b.expanding.excluded ↔ l = 0 ∨ l^2 = (C.deg true:ℝ) := by
  have h := b.large
  let v : Expanding.Branch C := ⟨true,h⟩
  have e : ∀ u : Expanding.Branch C, u = v := by
    rintro ⟨i,p⟩
    cases i
    · exfalso; omega
    rfl
  have a : b.expanding.excluded = Exclusions.bad (b.expanding.branchLength v) := by
    ext x
    rw [Expanding.excluded,mem_iUnion]
    exact ⟨fun ⟨u,r⟩ => e u ▸ r,fun t => ⟨v,t⟩⟩
  rw [a,b.one_internal d,Exclusions.bad,mem_setOf_eq,Exclusions.residual]
  simp only [pathCoeff,mul_one,sub_zero,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (∃ _ : Fin (C.deg true), l = 0) ∨ l - (C.deg true:ℝ) * (1/l) = 0 ↔ _
  by_cases z : l = 0
  · simp [z]
  rw [or_iff_right (fun ⟨_,p⟩ => z p),or_iff_right z,sub_eq_zero,← mul_div_assoc,
    mul_one,eq_div_iff z,pow_two]

theorem excluded_two :
    let a := Real.sqrt (C.deg true)
    b.expanding.excluded = {0,a,-a} := by
  intro a
  ext l
  rw [b.excluded_iff d,mem_insert_iff,mem_insert_iff,mem_singleton_iff]
  have e : a^2 = (C.deg true:ℝ) := Real.sq_sqrt (by positivity)
  rw [← e,sq_eq_sq_iff_eq_or_eq_neg]

end Biregular.Data
end GaussianWave

end

/-! In the degree-two bipartite case both extra exclusions lie
strictly inside the regular spectral bands. -/
noncomputable section
namespace GaussianWave.Biregular.Data
open Set
variable {B : Types Bool} {V : Type} (b : Data B) (D : TypedTree B V)
    (d : B.deg false = 2)
include b d

theorem extra_regular {l : ℝ} (h : l ∈ b.expanding.excluded) (z : l ≠ 0) :
    D.IsRegular l := by
  have e := ((b.excluded_iff d).mp h).resolve_left z
  rw [(b.alternating D).regular_iff z,inside]
  have big : 1 ≤ B.deg true := (show 1 ≤ 3 by decide).trans b.large
  have j : forward B true = (B.deg true:ℝ) - 1 := by
    rw [forward,Nat.cast_sub big,Nat.cast_one]
  have a : forward B false = 1 := by simp [forward,d]
  rw [a, Real.sqrt_one]
  have s := Real.sq_sqrt (show 0 ≤ forward B true by unfold forward; positivity)
  have u := Real.sqrt_nonneg (forward B true)
  have y := abs_pos.mpr z
  have r : |l|^2 = (B.deg true : ℝ) := (sq_abs l).trans e
  have t : 0 < Real.sqrt (forward B true) :=
    Real.sqrt_pos.mpr (by rw [j]; have : (3:ℝ) ≤ B.deg true := by exact_mod_cast b.large
                          linarith)
  constructor
  · nlinarith
  · nlinarith

theorem overlap :
    b.expanding.excluded ∩ D.nonregular = {0} := by
  ext l
  rw [mem_inter_iff,mem_singleton_iff]
  exact ⟨fun ⟨h,p⟩ => by_contra fun z => p.2 (b.extra_regular D d h z),by
    rintro rfl
    exact ⟨(b.excluded_iff d).mpr (.inl rfl),(b.zero_point D (by rw [d]; exact b.large)).1⟩⟩

end GaussianWave.Biregular.Data

end
