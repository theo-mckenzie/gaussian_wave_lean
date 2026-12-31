import GaussianWave.HeatFlow
import GaussianWave.EntropyCounts

/-!
# Pairings of distinguishable points and templates with two sides
-/

noncomputable section
namespace GaussianWave.Config
open Fintype Counting
open scoped Classical

variable {A C : Type} [Fintype A]

structure Pairing (A : Type) where
  mate : A → A
  back : Function.Involutive mate
  free : ∀ x, mate x ≠ x

namespace Pairing
variable (P : Pairing A)

def index (x : A) := equivFin A x
def Side := {x : A // index x < index (P.mate x)}

def pick (y : P.Side × Bool) : A := if y.2 then y.1.val else P.mate y.1.val

theorem other (x : P.Side) : ¬ index (P.mate x.val) < index (P.mate (P.mate x.val)) := by
  rw [P.back]
  exact not_lt.mpr (le_of_lt x.property)

theorem one_to_one : Function.Injective P.pick := by
  rintro ⟨x,u⟩ ⟨y,v⟩ a
  cases u <;> cases v <;> simp only [pick,↓reduceIte,Bool.false_eq_true] at a
  · exact Prod.ext (Subtype.ext (P.back.injective a)) rfl
  · exact False.elim (P.other x (a.symm ▸ y.property))
  · exact False.elim (P.other y (a ▸ x.property))
  · exact Prod.ext (Subtype.ext a) rfl

theorem onto : Function.Surjective P.pick := by
  intro i
  have e : index i ≠ index (P.mate i) :=
    fun h => P.free i ((equivFin A).injective h.symm)
  rcases e.lt_or_gt with h|h
  · exact ⟨(⟨i,h⟩,true),rfl⟩
  · have q : index (P.mate i) < index (P.mate (P.mate i)) := by rwa [P.back]
    exact ⟨(⟨P.mate i,q⟩,false),P.back i⟩

def layout : P.Side × Bool ≃ A := Equiv.ofBijective _ ⟨P.one_to_one,P.onto⟩

instance sides : Fintype P.Side := by unfold Side; infer_instance

theorem flip (e : P.Side) (b : Bool) :
    P.mate (P.layout (e,b)) = P.layout (e,!b) := by
  cases b
  · exact P.back _
  · rfl

def shifted (p : Equiv.Perm A) : Pairing A where
  mate x := p (P.mate (p.symm x))
  back x := by simp only [Equiv.symm_apply_apply,P.back _,Equiv.apply_symm_apply]
  free x := by
    intro h
    apply P.free (p.symm x)
    exact (p.apply_eq_iff_eq_symm_apply).mp h

omit [Fintype A] in
theorem shifted_apply (p : Equiv.Perm A) (x : A) : (P.shifted p).mate (p x) = p (P.mate x) := by
  simp only [shifted,Equiv.symm_apply_apply]

def Respects (c : A → C) (rev : Equiv.Perm C) :=
  ∀ x, c (P.mate x) = rev (c x)

omit [Fintype A] in
theorem shifted_respects {c : A → C} {rev : Equiv.Perm C}
    (h : P.Respects c rev) (p : Shuffle c) : (P.shifted p.val).Respects c rev := by
  intro x
  obtain ⟨i,rfl⟩ := p.val.surjective x
  rw [P.shifted_apply,p.property,p.property,h i]

end Pairing
end GaussianWave.Config

end

/-!
# Existence of a template from balance and parity

A self-reversing class is paired internally. For opposite classes the
smaller class index chooses a bijection and the larger uses its inverse.
-/

noncomputable section
namespace GaussianWave.Config
open Fintype Counting
open scoped Classical

variable {A C : Type} [Fintype A] [Fintype C]

theorem pairing_even (h : Even (card A)) : Nonempty (Pairing A) := by
  obtain ⟨n,e⟩ := h
  let q : A ≃ Fin n × Bool := Fintype.equivOfCardEq (by rw [card_prod,card_fin,card_bool,e,mul_two])
  refine ⟨⟨fun x => q.symm ((q x).1,!(q x).2),?_,?_⟩⟩
  · intro x
    simp
  · intro x h
    have k := congrArg (fun y => (q y).2) h
    simp at k

structure Balanced (c : A → C) (rev : Equiv.Perm C) : Prop where
  back : Function.Involutive rev
  equal : ∀ a, count c a = count c (rev a)
  even : ∀ a, rev a = a → Even (count c a)

namespace Balanced
variable {c : A → C} {rev : Equiv.Perm C} (h : Balanced c rev)

def bi (a b : C) (e : rev a = b) : {i // c i = a} ≃ {i // c i = b} :=
  Fintype.equivOfCardEq (e ▸ h.equal a)

def self (a : C) (e : rev a = a) : Pairing {i // c i = a} :=
  (pairing_even (h.even a e)).some

def side (a b : C) (e : rev a = b) (i : {i // c i = a}) : {j // c j = b} := by
  by_cases t : a = b
  · subst t
    exact (h.self a e).mate i
  · exact if equivFin C a < equivFin C b then h.bi a b e i
      else (h.bi b a (by rw [← e,h.back])).symm i

theorem side_side (a b : C) (e : rev a = b) (e' : rev b = a) (i : {i // c i = a}) :
    h.side b a e' (h.side a b e i) = i := by
  by_cases t : a = b
  · subst t
    simpa only [side,↓reduceDIte] using (h.self a e).back i
  have q := (equivFin C).injective.ne t
  rcases q.lt_or_gt with g|g
  · simp only [side,t,Ne.symm t,↓reduceDIte,g,not_lt.mpr g.le,↓reduceIte,Equiv.symm_apply_apply]
  · simp only [side,t,Ne.symm t,↓reduceDIte,g,not_lt.mpr g.le,↓reduceIte,Equiv.apply_symm_apply]

theorem side_free (a b : C) (e : rev a = b) (i : {i // c i = a}) :
    (h.side a b e i).val ≠ i.val := by
  intro f
  have t : a = b := i.property.symm.trans ((congrArg c f).symm.trans (h.side a b e i).property)
  subst t
  apply (h.self a e).free i
  apply Subtype.ext
  simpa only [side,↓reduceDIte] using f

def link (i : A) := (h.side (c i) (rev (c i)) rfl ⟨i,rfl⟩).val

theorem link_apply (a b : C) (e : rev a = b) (i : {i // c i = a}) :
    h.link i.val = (h.side a b e i).val := by
  obtain ⟨i,rfl⟩ := i
  subst b
  rfl

def pairing : Pairing A where
  mate := h.link
  back := by
    intro i
    let j := (⟨i,rfl⟩ : {j // c j = c i})
    rw [h.link_apply _ _ rfl j,h.link_apply _ _ (h.back (c i)),h.side_side]
  free i := h.side_free _ _ rfl ⟨i,rfl⟩

theorem respects : h.pairing.Respects c rev :=
  fun i => (h.side _ _ rfl ⟨i,rfl⟩).property

end Balanced
end GaussianWave.Config

end

/-!
# Labeled nonbacktracking walk arrays at arbitrary radius

One label is recorded at the center. Children occupy numbered slots.
After a traversal we remove the reverse slot and renumber within the
destination class. The identities hold with loops and parallel edges.
-/

noncomputable section
namespace GaussianWave.Config
open Fintype Counting
open scoped Classical

variable {V A J F : Type}

def ArrayAt (J F : Type) : ℕ → Type
  | 0 => F
  | n+1 => F × (J → Option (ArrayAt J F n))

namespace ArrayAt

instance finite [Fintype J] [Fintype F] (n : ℕ) : Fintype (ArrayAt J F n) := by
  induction n with
  | zero => exact ‹Fintype F›
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (F × (J → Option (ArrayAt J F n))))

def build {n : ℕ} (x : F) (f : J → Option (ArrayAt J F n)) : ArrayAt J F (n+1) := (x,f)

def top (n : ℕ) (u : ArrayAt J F (n+1)) : F := u.1
def below (n : ℕ) (u : ArrayAt J F (n+1)) : J → Option (ArrayAt J F n) := u.2

def trim : (n : ℕ) → ArrayAt J F (n+1) → ArrayAt J F n
  | 0, w => top 0 w
  | n+1, w => build (top _ w) (fun i => (below _ w i).map (trim n))

def cut (skip : J → J → Option J) (i : J) : (n : ℕ) → ArrayAt J F n → ArrayAt J F n
  | 0, w => w
  | n+1, w => build (top _ w) (fun j => (skip i j).bind (below n w))

theorem trim_cut (skip : J → J → Option J) (i : J) (n : ℕ) (w : ArrayAt J F (n+1)) :
    trim n (cut skip i (n+1) w) = cut skip i n (trim n w) := by
  cases n with
  | zero => rfl
  | succ n =>
    apply Prod.ext
    · rfl
    · funext j
      change (((skip i j).bind (below (n+1) w)).map (trim n)) =
        (skip i j).bind (fun r => (below (n+1) w r).map (trim n))
      cases skip i j <;> rfl

end ArrayAt

structure Numbering (V A J : Type) where
  owner : A → V
  slot : A → J
  get : V → J → Option A
  read : ∀ i, get (owner i) (slot i) = some i
  skip : J → J → Option J

namespace Numbering
open ArrayAt
variable (R : Numbering V A J) (P : Pairing A) (f : V → F)

def walk : (n : ℕ) → V → ArrayAt J F n
  | 0, x => f x
  | n+1, x => build (f x) (fun j => (R.get x j).map
      (fun i => cut R.skip (R.slot (P.mate i)) n (walk n (R.owner (P.mate i)))))

theorem trim_walk (n : ℕ) (x : V) :
    trim n (R.walk P f (n+1) x) = R.walk P f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext
    · rfl
    · funext j
      simp only [trim,walk,build,below,top]
      cases R.get x j with
      | none => rfl
      | some i =>
        simp only [Option.map_some,trim_cut]
        exact congrArg some (congrArg _ (ih _))

def side (n : ℕ) (i : A) := cut R.skip (R.slot i) n (R.walk P f n (R.owner i))

def both (n : ℕ) (t : V → ArrayAt J F (n+1)) (i : A) :
    ArrayAt J F n × ArrayAt J F n :=
  let x := t (R.owner i)
  let a := cut R.skip (R.slot i) n (trim n x)
  (a,(below n x (R.slot i)).getD a)

theorem both_walk (n : ℕ) (i : A) :
    R.both n (R.walk P f (n+1)) i = (R.side P f n i,R.side P f n (P.mate i)) := by
  simp only [both,R.trim_walk]
  simp only [walk,below,build,R.read]
  rfl

theorem reversed (n : ℕ) (i : A) :
    R.both n (R.walk P f (n+1)) (P.mate i) = (R.both n (R.walk P f (n+1)) i).swap := by
  rw [R.both_walk,R.both_walk,P.back]
  rfl

end Numbering
end GaussianWave.Config

end

/-!
# Recoverable star encodings and their random labeling experiment
-/

noncomputable section
namespace GaussianWave.Config.Numbering
open Counting Fintype
open scoped Classical

variable {I C V A J F : Type} [Fintype A] (R : Numbering V A J)
    (P : Pairing A) (c : A → C)

def encode (F : Type) (k : ℕ) :
    Encoding c P.layout (Equiv.prodComm (ArrayAt J F k) (ArrayAt J F k))
      (V → F) (V → ArrayAt J F (k+1)) where
  star p f := R.walk (P.shifted p.val) f (k+1)
  edge := R.both k
  recover := by
    intro p x y h
    funext v
    exact congrArg (ArrayAt.top k) (congrFun h v)
  good := by
    intro p f e
    have a := R.reversed (P.shifted p.val) f k (p.val (P.layout (e,true)))
    rw [P.shifted_apply,P.flip] at a
    exact a

variable [Fintype V] [DecidableEq V] [Fintype F]

def trial (ty : V → I) (s : 0 < card V) (k : ℕ) (u : Shuffle c → Law (V → F)) :
    Trial I C (ArrayAt J F (k+1)) (ArrayAt J F k × ArrayAt J F k) where
  V := V
  A := A
  E := P.Side
  Y := V → F
  size := s
  vertex := ty
  color := c
  layout := P.layout
  switch := Equiv.prodComm _ _
  data := R.encode P c F k
  labels := u

theorem trial_stars (ty : V → I) (s : 0 < card V) (k : ℕ) (u : Shuffle c → Law (V → F))
    (p : Shuffle c) (f : V → F) (v : V) :
    (R.trial P c ty s k u).stars (p,f) v = R.walk (P.shifted p.val) f (k+1) v := rfl

theorem trial_edges (ty : V → I) (s : 0 < card V) (k : ℕ) (u : Shuffle c → Law (V → F))
    (p : Shuffle c) (f : V → F) (i : A) :
    (R.trial P c ty s k u).edges (p,f) i =
      (R.side (P.shifted p.val) f k i,R.side (P.shifted p.val) f k ((P.shifted p.val).mate i)) :=
  R.both_walk _ _ _ _

end GaussianWave.Config.Numbering

end

/-!
# Admissible sizes and numbered half-edges

Half-edges are indexed by the source vertex, destination type and
a number within that destination type. The two copies of a loop are
different indices.
-/

noncomputable section
namespace GaussianWave.Types
open Config Counting Fintype
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] (B : Types I)

def degTo (a b : I) := (B.slots a b).card

structure Parts (B : Types I) where
  N : ℕ
  n : I → ℕ
  size : 0 < N
  ratio : ∀ a, (n a : ℝ) = N * B.w a
  even : ∀ a, Even (n a * B.degTo a a)

namespace Parts
variable {B} (P : B.Parts)

abbrev Site := Σ a, Fin (P.n a)
abbrev Port := Σ v : P.Site, Σ b, Fin (B.degTo v.1 b)

def ty (v : P.Site) := v.1
def color (i : P.Port) := (i.1.1,i.2.1)

theorem sites : card P.Site = P.N := by
  simp only [Site,card_sigma,card_fin]
  have a : (∑ i, (P.n i : ℝ)) = P.N := by
    simp_rw [P.ratio,← Finset.mul_sum,B.normalized,mul_one]
  exact_mod_cast a

theorem class_count (a : I) : Counting.count P.ty a = P.n a := by
  let e : {v // P.ty v = a} ≃ Fin (P.n a) :=
    { toFun := fun v => Fin.cast (congrArg P.n v.property) v.val.2
      invFun := fun j => ⟨⟨a,j⟩,rfl⟩
      left_inv := by
        rintro ⟨⟨b,j⟩,e⟩
        change b = a at e
        subst b
        rfl
      right_inv := by intro j; rfl }
  exact same_card.trans ((card_congr e).trans (card_fin _))

theorem block_count (a b : I) : Counting.count P.color (a,b) = P.n a * B.degTo a b := by
  let e : Fin (P.n a) × Fin (B.degTo a b) ≃ {i // P.color i = (a,b)} :=
    { toFun := fun z => ⟨⟨⟨a,z.1⟩,b,z.2⟩,rfl⟩
      invFun := fun z => (Fin.cast (congrArg (fun t => P.n t.1) z.property) z.val.1.2,
        Fin.cast (congrArg (fun t => B.degTo t.1 t.2) z.property) z.val.2.2)
      left_inv := by intro z; rfl
      right_inv := by
        rintro ⟨⟨⟨a',j⟩,b',k⟩,e⟩
        change (a',b') = (a,b) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rfl }
  refine same_card.trans ((card_congr e).symm.trans ?_)
  rw [card_prod,card_fin,card_fin]

theorem balanced : Balanced P.color (Equiv.prodComm I I) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · rintro ⟨a,b⟩
    change Counting.count P.color (a,b) = Counting.count P.color (b,a)
    rw [P.block_count,P.block_count]
    apply Nat.cast_injective (R := ℝ)
    simp only [Nat.cast_mul,P.ratio,mul_assoc]
    exact congrArg ((P.N : ℝ) * ·) (B.balance a b)
  · rintro ⟨a,b⟩ e
    have v : b = a := congrArg Prod.fst e
    subst b
    rw [P.block_count]
    exact P.even a

def template := P.balanced.pairing

def draw (g : Shuffle P.color) := P.template.shifted g.val

theorem typed (g : Shuffle P.color) (i : P.Port) :
    P.color ((P.draw g).mate i) = (P.color i).swap :=
  P.template.shifted_respects P.balanced.respects g i

theorem v_ratio (i : I) : (Counting.count P.ty i : ℝ) / card P.Site = B.w i := by
  rw [P.sites,P.class_count,P.ratio,mul_div_cancel_left₀]
  exact (Nat.cast_pos.mpr P.size).ne'

theorem e_ratio (j : I × I) : (Counting.count P.color j : ℝ) / card P.Site =
    B.w j.1 * B.degTo j.1 j.2 := by
  obtain ⟨a,b⟩ := j
  rw [P.sites,P.block_count,Nat.cast_mul,P.ratio,mul_assoc,mul_div_cancel_left₀]
  exact (Nat.cast_pos.mpr P.size).ne'

end Parts
end GaussianWave.Types

end

/-!
# A fixed alphabet for port numbers across every admissible size

The skip function closes the gap only within the destination type of
the incoming edge. Numbers for other types are unchanged.
-/

noncomputable section
namespace GaussianWave.Types
open Config Counting Fintype
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] (B : Types I)

def bound := Finset.univ.sup (fun z : I × I => B.degTo z.1 z.2)
abbrev Address := I × Fin B.bound

theorem le_bound (a b : I) : B.degTo a b ≤ B.bound :=
  Finset.le_sup (f := fun z : I × I => B.degTo z.1 z.2) (Finset.mem_univ (a,b))

def skip (i j : B.Address) : Option B.Address :=
  if i.1 = j.1 ∧ i.2 ≤ j.2 then
    if h : j.2.val+1 < B.bound then some (j.1,⟨j.2.val+1,h⟩) else none
  else some j

theorem skip_distinct (i j k : B.Address) (e : B.skip i j = some k) : k ≠ i := by
  unfold skip at e
  split at e
  · rename_i h
    split at e
    · obtain rfl := Option.some.inj e
      intro u
      have a : j.2.val + 1 = i.2.val := congrArg (fun x => x.2.val) u
      exact (Nat.ne_of_lt (Nat.lt_succ_of_le (show i.2.val ≤ j.2.val from h.2))) a.symm
    · contradiction
  · rename_i h
    obtain rfl := Option.some.inj e
    rintro rfl
    exact h ⟨rfl,le_rfl⟩

namespace Parts
variable {B} (P : B.Parts)

def address (i : P.Port) : B.Address :=
  (i.2.1,⟨i.2.2.val,i.2.2.isLt.trans_le (B.le_bound _ _)⟩)

def portAt (v : P.Site) (j : B.Address) : Option P.Port :=
  if h : j.2.val < B.degTo v.1 j.1 then some ⟨v,j.1,⟨j.2.val,h⟩⟩ else none

theorem port_read (i : P.Port) : P.portAt i.1 (P.address i) = some i := by
  simp only [portAt,address,dif_pos i.2.2.isLt]

theorem read_port {v : P.Site} {j : B.Address} {i : P.Port} (e : P.portAt v j = some i) :
    i.1 = v ∧ P.address i = j := by
  unfold portAt at e
  split at e
  · obtain rfl := Option.some.inj e
    exact ⟨rfl,rfl⟩
  · contradiction

def numbering : Numbering P.Site P.Port B.Address :=
  ⟨Sigma.fst,P.address,P.portAt,P.port_read,B.skip⟩

theorem no_reverse {i j : P.Port} {k : B.Address}
    (e : (B.skip (P.address i) k).bind (P.portAt i.1) = some j) : j ≠ i := by
  cases u : B.skip (P.address i) k with
  | none => simp [u] at e
  | some a =>
    rw [u,Option.bind_some] at e
    rintro rfl
    exact B.skip_distinct _ _ _ u (P.read_port e).2.symm

end Parts
end GaussianWave.Types

end

/-!
# Counting on the typed configuration model

A labeling may be any random function of the shuffled pairing.
The only stochastic inputs are convergence of the indicated empirical
rows. Stars are indexed by type and edges by ordered type pair.
-/

noncomputable section
namespace GaussianWave.Types
open Config Counting Fintype Filter Topology
open scoped Classical

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] (B : Types I)

abbrev StarWord (F : Type) (k : ℕ) := ArrayAt B.Address F (k+1)
abbrev EdgeWord (F : Type) (k : ℕ) := ArrayAt B.Address F k × ArrayAt B.Address F k

def incidence (z : I × I) := B.w z.1 * B.degTo z.1 z.2

omit [Fintype F] in
theorem sum_slots (a : I) (f : I → ℝ) :
    (∑ i, f (B.dst a i)) = ∑ b, B.degTo a b * f b := by
  rw [← Finset.sum_fiberwise Finset.univ (B.dst a) (fun i => f (B.dst a i))]
  apply Finset.sum_congr rfl
  intro b _
  change ∑ i ∈ B.slots a b, f (B.dst a i) = _
  rw [Finset.sum_congr rfl (g := fun _ => f b) (fun i u => congrArg f ((B.mem_slots _ _ _).mp u))]
  rw [Finset.sum_const,nsmul_eq_mul]
  rfl

theorem discrete_eq {k : ℕ} (p : I → B.StarWord F k → ℝ) (b : I × I → B.EdgeWord F k → ℝ) :
    Trial.discrete B.w B.incidence p b =
      contrast B (fun i => H (p i)) (fun i j => H (b (i,B.dst i j))) := by
  rw [Trial.discrete,Fintype.sum_prod_type,contrast]
  rw [div_eq_mul_inv,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [B.sum_slots i (fun j => H (b (i,j))),div_eq_mul_inv,mul_sub,← mul_assoc,Finset.mul_sum]
  simp only [incidence,mul_assoc]

structure Profile {C T S : Type} [Fintype C] [Fintype T] [Fintype S]
    (M : ℕ → Trial I C T S) (p : I → T → ℝ) (b : C → S → ℝ) : Prop where
  stars : ∀ i, InProb (fun n => (M n).sample)
    (fun n z => freq (M n).vertex ((M n).stars z) i) (p i)
  edges : ∀ j, InProb (fun n => (M n).sample)
    (fun n z => freq (M n).color ((M n).edges z) j) (b j)

namespace Parts
variable {B}

def experiment (P : B.Parts) (k : ℕ) (u : Shuffle P.color → Law (P.Site → F)) :
    Trial I (I × I) (B.StarWord F k) (B.EdgeWord F k) :=
  P.numbering.trial P.template P.color P.ty (P.sites.symm ▸ P.size) k u

variable (P : ℕ → B.Parts) (k : ℕ)
    (u : ∀ n, Shuffle (P n).color → Law ((P n).Site → F))

def trials (n : ℕ) := (P n).experiment k (u n)

theorem count (p : I → B.StarWord F k → ℝ) (b : I × I → B.EdgeWord F k → ℝ)
    (grow : Tendsto (fun n => ((P n).N : ℝ)) atTop atTop)
    (converges : Profile (trials P k u) p b) :
    limsup (fun n => (trials P k u n).perVertex) atTop ≤
      contrast B (fun i => H (p i)) (fun i j => H (b (i,B.dst i j))) := by
  rw [← B.discrete_eq p b]
  apply Trial.Converges.counting
  refine ⟨?_,?_,?_,converges.stars,converges.edges⟩
  · change Tendsto (fun n => (card (P n).Site : ℝ)) atTop atTop
    simp only [sites]
    exact grow
  · intro i
    change Tendsto (fun n => (Counting.count (P n).ty i : ℝ) / card (P n).Site) _ _
    simp only [v_ratio]
    exact tendsto_const_nhds
  · intro j
    change Tendsto (fun n => (Counting.count (P n).color j : ℝ) / card (P n).Site) _ _
    simp only [e_ratio]
    exact tendsto_const_nhds

end Parts
end GaussianWave.Types

end
