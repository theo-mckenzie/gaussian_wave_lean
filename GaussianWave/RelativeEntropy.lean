import GaussianWave.TypicalEntropy

/-! Conditional independence by nonnegative tests. The expectation of
every right test given the left observations depends only on the overlap. -/
noncomputable section
namespace GaussianWave.Split
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
variable {Ω α β ι : Type} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace ι] {μ ν : Measure Ω}
  {A : Ω → α} {B : Ω → β} {W : Ω → ι}

def Read (μ : Measure Ω) (A : Ω → α) (W : Ω → ι) (f : Ω → ℝ≥0∞) (p : ι → ℝ≥0∞) :=
  ∀ g : α → ℝ≥0∞, Measurable g →
    (∫⁻ x, g (A x) * f x ∂μ) = ∫⁻ x, g (A x) * p (W x) ∂μ

def Separate (μ : Measure Ω) (A : Ω → α) (B : Ω → β) (W : Ω → ι) :=
  ∀ f : β → ℝ≥0∞, Measurable f → ∃ p : ι → ℝ≥0∞, Measurable p ∧ Read μ A W (f ∘ B) p

omit [MeasurableSpace ι] in
theorem Read.restrict {F : Ω → ℝ≥0∞} {p : ι → ℝ≥0∞} (h : Read μ A W F p)
    {T : Type} [MeasurableSpace T] {u : α → T} (a : Measurable u) :
    Read μ (u ∘ A) W F p :=
  fun _ b => h _ (b.comp a)

theorem Separate.restrict (h : Separate μ A B W)
    {T U : Type} [MeasurableSpace T] [MeasurableSpace U]
    {u : α → T} {v : β → U} (a : Measurable u) (b : Measurable v) :
    Separate μ (u ∘ A) (v ∘ B) W := by
  intro f c
  obtain ⟨p,m,e⟩ := h _ (c.comp b)
  exact ⟨p,m,e.restrict a⟩

variable [IsProbabilityMeasure μ]
theorem agree {p q : ι → ℝ≥0∞} (w : Measurable W) (m : Measurable p) (n : Measurable q)
    (e : ∀ g : ι → ℝ≥0∞, Measurable g →
      (∫⁻ x, g (W x) * p (W x) ∂μ) = ∫⁻ x, g (W x) * q (W x) ∂μ) :
    ∀ᵐ x ∂μ, p (W x) = q (W x) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) w.aemeasurable
  refine ae_of_ae_map (p := fun z => p z = q z) w.aemeasurable ?_
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite m n
  intro s hs _
  have a := e _ (measurable_const (a := (1:ℝ≥0∞)) |>.indicator hs)
  rw [← lintegral_indicator hs,← lintegral_indicator hs,
    lintegral_map (m.indicator hs) w,lintegral_map (n.indicator hs) w]
  have r (u : ι → ℝ≥0∞) (i : ι) : s.indicator (fun _ => 1) i * u i = s.indicator u i := by
    by_cases b : i ∈ s <;> simp [b]
  simp only [r] at a
  exact a

theorem Separate.test (h : Separate μ A B W) (w : Measurable W)
    {u : α → ι} (a : Measurable u) (e : u ∘ A = W)
    {f : β → ℝ≥0∞} (m : Measurable f) {p : ι → ℝ≥0∞} (n : Measurable p)
    (r : Read μ W W (f ∘ B) p) : Read μ A W (f ∘ B) p := by
  obtain ⟨q,l,t⟩ := h f m
  have c := t.restrict a
  rw [e] at c
  have d := agree (μ := μ) w l n (fun g b => (c _ b).symm.trans (r _ b))
  intro g b
  rw [t g b]
  exact lintegral_congr_ae (d.mono fun _ eq => by dsimp; rw [eq])

end GaussianWave.Split

end

/-! Gluing two overlapping laws by tilting the reference law. -/
noncomputable section
namespace GaussianWave.Split
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
variable {Ω α β ι : Type} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace ι] {μ ν : Measure Ω}
  {A : Ω → α} {B : Ω → β} {W : Ω → ι}

structure Overlap (A : Ω → α) (B : Ω → β) (W : Ω → ι) where
  left : Measurable A
  right : Measurable B
  l : α → ι
  r : β → ι
  ml : Measurable l
  mr : Measurable r
  al : l ∘ A = W
  br : r ∘ B = W

def likelihood (μ ν : Measure Ω) (A : Ω → α) := (μ.map A).rnDeriv (ν.map A)
def weight (μ ν : Measure Ω) (A : Ω → α) (B : Ω → β) (W : Ω → ι) (x : Ω) :=
  likelihood μ ν A (A x) * (likelihood μ ν B (B x) / likelihood μ ν W (W x))
def tilt (μ ν : Measure Ω) (A : Ω → α) (B : Ω → β) (W : Ω → ι) :=
  ν.withDensity (weight μ ν A B W)

theorem measurable_like : Measurable (likelihood μ ν A) := Measure.measurable_rnDeriv _ _

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem transfer (h : μ ≪ ν) (a : Measurable A) {g : α → ℝ≥0∞} (m : Measurable g) :
    (∫⁻ x, likelihood μ ν A (A x) * g (A x) ∂ν) = ∫⁻ x, g (A x) ∂μ := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) a.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) a.aemeasurable
  have t := lintegral_rnDeriv_mul (h.map a) m.aemeasurable
  rw [lintegral_map ((Measure.measurable_rnDeriv _ _).mul m) a,lintegral_map m a] at t
  exact t

theorem good_like (h : μ ≪ ν) (a : Measurable A) :
    ∀ᵐ x ∂μ, likelihood μ ν A (A x) ≠ 0 ∧ likelihood μ ν A (A x) ≠ ⊤ := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) a.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) a.aemeasurable
  refine ae_of_ae_map (p := fun z => likelihood μ ν A z ≠ 0 ∧ likelihood μ ν A z ≠ ⊤)
    a.aemeasurable ?_
  filter_upwards [Measure.rnDeriv_pos (h.map a),
    (h.map a).ae_le ((μ.map A).rnDeriv_lt_top (ν.map A))] with y p q
  exact ⟨p.ne',q.ne⟩

namespace Overlap
variable (o : Overlap A B W)

include o
theorem core : Measurable W := by rw [← o.al]; exact o.ml.comp o.left

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem measurable_weight : Measurable (weight μ ν A B W) :=
  (measurable_like.comp o.left).mul ((measurable_like.comp o.right).div
    (measurable_like.comp o.core))

variable (h : μ ≪ ν) (s : Separate ν A B W)

include h s in
theorem tilt_test {f : β → ℝ≥0∞} (m : Measurable f) :
    ∃ p : ι → ℝ≥0∞, Measurable p ∧
    ∀ g : α → ℝ≥0∞, Measurable g →
      (∫⁻ x, g (A x) * f (B x) ∂tilt μ ν A B W) = ∫⁻ x, g (A x) * p (W x) ∂μ := by
  let t (b : β) := (likelihood μ ν B b / likelihood μ ν W (o.r b)) * f b
  have v : Measurable t := (measurable_like.div (measurable_like.comp o.mr)).mul m
  obtain ⟨p,n,a⟩ := s _ v
  refine ⟨p,n,fun g c => ?_⟩
  rw [tilt,lintegral_withDensity_eq_lintegral_mul (g := fun x => g (A x) * f (B x)) ν o.measurable_weight
    ((c.comp o.left).mul (m.comp o.right))]
  have eq : (weight μ ν A B W * fun x => g (A x) * f (B x)) =
      fun x => (likelihood μ ν A (A x) * g (A x)) * (t ∘ B) x := by
    funext x
    simp only [Pi.mul_apply,weight,t,Function.comp_apply,show o.r (B x) = W x from congrFun o.br x]
    ac_rfl
  rw [eq,a (fun x => likelihood μ ν A x * g x) (measurable_like.mul c)]
  have z := transfer h o.left (c.mul (n.comp o.ml))
  simp only [Function.comp_apply,show ∀ x, o.l (A x) = W x from fun _ => congrFun o.al _,
    ← mul_assoc] at z
  exact z

end Overlap
end GaussianWave.Split

end

/-! Right marginal and mass of the overlap tilt. -/
noncomputable section
namespace GaussianWave.Split
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
variable {Ω α β ι : Type} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace ι] {μ ν : Measure Ω}
  {A : Ω → α} {B : Ω → β} {W : Ω → ι}

namespace Overlap
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (o : Overlap A B W) (h : μ ≪ ν) (s : Separate ν A B W)
include o h s

theorem exchange {f : β → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ x, likelihood μ ν A (A x) * f (B x) ∂ν) =
      ∫⁻ x, likelihood μ ν W (W x) * f (B x) ∂ν := by
  obtain ⟨p,n,t⟩ := s _ m
  have u := t.restrict o.ml
  rw [o.al] at u
  have r := t (likelihood μ ν A) measurable_like
  have l := u (likelihood μ ν W) measurable_like
  have q := transfer h o.left (n.comp o.ml)
  simp only [Function.comp_apply,show ∀ x, o.l (A x) = W x from fun _ => congrFun o.al _] at q
  exact r.trans (q.trans ((transfer h o.core n).symm.trans l.symm))

theorem right_test {f : β → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ x, f (B x) ∂tilt μ ν A B W) = ∫⁻ x, f (B x) ∂μ := by
  let c := likelihood μ ν W
  let d := likelihood μ ν B
  let t (b : β) := d b / c (o.r b) * f b
  let g (b : β) := c (o.r b) * (c (o.r b))⁻¹ * f b
  have u : Measurable (c ∘ o.r) := measurable_like.comp o.mr
  have a : Measurable t := (measurable_like.div u).mul m
  have b : Measurable g := (u.mul u.inv).mul m
  rw [tilt,lintegral_withDensity_eq_lintegral_mul (g := fun x => f (B x)) ν
    o.measurable_weight (m.comp o.right)]
  have v : weight μ ν A B W * (fun x => f (B x)) =
      fun x => likelihood μ ν A (A x) * t (B x) := by
    funext x
    simp only [Pi.mul_apply,weight,t,show o.r (B x) = W x from congrFun o.br x,c,d,mul_assoc]
  have e : (fun x => likelihood μ ν W (W x) * t (B x)) =
      (fun x => likelihood μ ν B (B x) * g (B x)) := by
    funext x
    simp only [g,t,show o.r (B x) = W x from congrFun o.br x,c,d,div_eq_mul_inv]
    ac_rfl
  rw [v,o.exchange h s a,e,transfer h o.right b]
  apply lintegral_congr_ae
  filter_upwards [good_like h o.core] with x p
  simp only [g,show o.r (B x) = W x from congrFun o.br x,c,ENNReal.mul_inv_cancel p.1 p.2,one_mul]

theorem probability : IsProbabilityMeasure (tilt μ ν A B W) := by
  constructor
  simpa using o.right_test h s (measurable_const (a := (1:ℝ≥0∞)))

theorem read_right {f : β → ℝ≥0∞} (m : Measurable f) :
    ∃ p : ι → ℝ≥0∞, Measurable p ∧ Read μ W W (f ∘ B) p ∧
    ∀ g : α → ℝ≥0∞, Measurable g →
      (∫⁻ x, g (A x) * f (B x) ∂tilt μ ν A B W) = ∫⁻ x, g (A x) * p (W x) ∂μ := by
  obtain ⟨p,l,t⟩ := o.tilt_test h s m
  refine ⟨p,l,?_,t⟩
  intro u c
  have v := t _ (c.comp o.ml)
  have a := o.right_test h s ((c.comp o.mr).mul m)
  simp only [Function.comp_apply,show ∀ x, o.l (A x) = W x from fun _ => congrFun o.al _,
    show ∀ x, o.r (B x) = W x from fun _ => congrFun o.br _] at v a
  exact a.symm.trans v

end Overlap
end GaussianWave.Split

end

/-! The normalized tilt is exactly the conditionally independent joining. -/
noncomputable section
namespace GaussianWave.Split
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
variable {Ω α β ι : Type} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace ι] {μ ν : Measure Ω}
  {A : Ω → α} {B : Ω → β} {W : Ω → ι}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem tests_ext (a : Measurable A) (b : Measurable B)
    (e : ∀ f : β → ℝ≥0∞, Measurable f → ∀ g : α → ℝ≥0∞, Measurable g →
      (∫⁻ x, g (A x) * f (B x) ∂μ) = ∫⁻ x, g (A x) * f (B x) ∂ν) :
    μ.map (fun x => (A x,B x)) = ν.map (fun x => (A x,B x)) := by
  have z := a.prodMk b
  haveI := Measure.isProbabilityMeasure_map (μ := μ) z.aemeasurable
  apply Measure.ext_prod
  intro s t m n
  have h := e _ ((measurable_const (a := (1:ℝ≥0∞))).indicator n) _
    ((measurable_const (a := (1:ℝ≥0∞))).indicator m)
  let U := (fun x => (A x, B x)) ⁻¹' (s ×ˢ t)
  have r : (fun x => s.indicator (fun _ => (1:ℝ≥0∞)) (A x) *
      t.indicator (fun _ => (1:ℝ≥0∞)) (B x)) = U.indicator (fun _ => 1) := by
    funext x
    by_cases p : A x ∈ s <;> by_cases q : B x ∈ t <;> simp [U,p,q]
  rw [r,lintegral_indicator (z (m.prod n)),lintegral_indicator (z (m.prod n))] at h
  rw [Measure.map_apply z (m.prod n),Measure.map_apply z (m.prod n)]
  simpa [U] using h

namespace Overlap
variable (o : Overlap A B W) (h : μ ≪ ν) (s : Separate ν A B W)
include o h s

theorem separate_iff {u : α × β → Ω} (m : Measurable u) (j : ∀ x, u (A x,B x) = x) :
    Separate μ A B W ↔ μ = tilt μ ν A B W := by
  haveI := o.probability h s
  constructor
  · intro c
    have l : μ.map (fun x => (A x,B x)) = (tilt μ ν A B W).map (fun x => (A x,B x)) := by
      apply tests_ext o.left o.right
      intro f d g b
      obtain ⟨p,n,r,t⟩ := o.read_right h s d
      exact (c.test o.core o.ml o.al d n r g b).trans (t g b).symm
    have e := congrArg (Measure.map u) l
    rwa [Measure.map_map m (o.left.prodMk o.right),Measure.map_map m (o.left.prodMk o.right),
      show u ∘ (fun x => (A x,B x)) = id from funext j,Measure.map_id,Measure.map_id] at e
  intro c f d
  obtain ⟨p,n,r,t⟩ := o.read_right h s d
  refine ⟨p,n,fun g b => ?_⟩
  exact (congrArg (fun ρ => ∫⁻ x, g (A x) * f (B x) ∂ρ) c).trans (t g b)

end Overlap
end GaussianWave.Split

end

/-! Exact information defect over a common overlap. -/
noncomputable section
namespace GaussianWave.Split
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
variable {Ω α β ι : Type} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace ι] {μ ν : Measure Ω}
  {A : Ω → α} {B : Ω → β} {W : Ω → ι}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
namespace Overlap
variable (o : Overlap A B W) (h : μ ≪ ν) (s : Separate ν A B W)
include o h

theorem tilt_ac : μ ≪ tilt μ ν A B W := by
  intro T z
  have m : ∀ᵐ x ∂tilt μ ν A B W, x ∉ T := by simpa only [ae_iff,not_not] using z
  have e := h.ae_le ((ae_withDensity_iff o.measurable_weight).mp m)
  suffices v : ∀ᵐ x ∂μ, x ∉ T by simpa only [ae_iff,not_not] using v
  filter_upwards [e,good_like h o.left,good_like h o.right,good_like h o.core] with x a b c d
  exact a (mul_ne_zero b.1 (ENNReal.div_ne_zero.mpr ⟨c.1,d.2⟩))

include s in
theorem tilt_llr :
    llr μ (tilt μ ν A B W) =ᵐ[μ] fun x => llr μ ν x -
      (llr (μ.map A) (ν.map A) (A x) + llr (μ.map B) (ν.map B) (B x) -
        llr (μ.map W) (ν.map W) (W x)) := by
  haveI := o.probability h s
  have v := o.tilt_ac h
  have t := h.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := ν) v)
  have m := h.ae_le (ν.rnDeriv_withDensity (o.measurable_weight (μ := μ) (ν := ν)))
  filter_upwards [t,m,good_like h o.left,good_like h o.right,good_like h o.core,
    Measure.rnDeriv_pos v,v.ae_le (μ.rnDeriv_lt_top (tilt μ ν A B W))] with x p q a b d u w
  have i := ENNReal.toReal_ne_zero.mpr a
  have j := ENNReal.toReal_ne_zero.mpr b
  have k := ENNReal.toReal_ne_zero.mpr d
  have z := ENNReal.toReal_ne_zero.mpr ⟨u.ne',w.ne⟩
  change μ.rnDeriv (tilt μ ν A B W) x * (tilt μ ν A B W).rnDeriv ν x = μ.rnDeriv ν x at p
  change (tilt μ ν A B W).rnDeriv ν x = weight μ ν A B W x at q
  simp only [llr_def,← p,q,weight,ENNReal.toReal_mul,ENNReal.toReal_div,
    Real.log_mul z (mul_ne_zero i (div_ne_zero j k)),Real.log_mul i (div_ne_zero j k),
    Real.log_div j k]
  unfold likelihood
  ring

end Overlap

def logs (μ ν : Measure Ω) (A : Ω → α) (x : Ω) := llr (μ.map A) (ν.map A) (A x)

theorem finite_logs (m : FiniteCost μ ν) (a : Measurable A) :
    Integrable (logs μ ν A) μ ∧
    (∫ x, logs μ ν A x ∂μ) = cost (μ.map A) (ν.map A) := by
  have j := ((m.map a).1).finite
  exact ⟨j.comp_measurable a,(integral_map a.aemeasurable
    (measurable_llr _ _).aestronglyMeasurable).symm⟩

namespace Overlap
variable (o : Overlap A B W) (c : FiniteCost μ ν) (s : Separate ν A B W)
include o c s

theorem tilt_cost : FiniteCost μ (tilt μ ν A B W) ∧
    cost μ (tilt μ ν A B W) = cost μ ν -
    (cost (μ.map A) (ν.map A) + cost (μ.map B) (ν.map B) -
      cost (μ.map W) (ν.map W)) := by
  obtain ⟨i,p⟩ := finite_logs c o.left
  obtain ⟨j,q⟩ := finite_logs c o.right
  obtain ⟨k,r⟩ := finite_logs c o.core
  have e : llr μ (tilt μ ν A B W) =ᵐ[μ] fun x =>
      llr μ ν x - (logs μ ν A x + logs μ ν B x - logs μ ν W x) := o.tilt_llr c.ac s
  refine ⟨⟨o.tilt_ac c.ac,(c.finite.sub ((i.add j).sub k)).congr e.symm⟩,?_⟩
  have v : Integrable (fun x => logs μ ν A x + logs μ ν B x) μ := i.add j
  have w : Integrable (fun x => logs μ ν A x + logs μ ν B x - logs μ ν W x) μ := v.sub k
  rw [cost,integral_congr_ae e,integral_sub c.finite w,
    integral_sub v k,integral_add i j,p,q,r]
  rfl

theorem equality {u : α × β → Ω} (m : Measurable u) (j : ∀ x, u (A x,B x) = x) :
    cost μ ν + cost (μ.map W) (ν.map W) =
    cost (μ.map A) (ν.map A) + cost (μ.map B) (ν.map B) ↔ Separate μ A B W := by
  haveI := o.probability c.ac s
  obtain ⟨p,b⟩ := o.tilt_cost c s
  rw [o.separate_iff c.ac s m j,← p.zero_iff,b]
  constructor <;> intro z <;> linarith

end Overlap
end GaussianWave.Split

end

/-! A cut of the coordinate set. The criterion uses nonnegative events
and is meaningful for singular laws without any density convention. -/
noncomputable section
namespace GaussianWave.Region
open MeasureTheory ProbabilityTheory Set Matrix Split
open scoped ENNReal Classical
variable {V : Type} {A B W : Set V} {K : V → V → ℝ}
    {μ ν : Measure (V → ℝ)}

def takeOn (A : Set V) := restrictLabels (fun i : A => i.val)

theorem take_meas (A : Set V) : Measurable (takeOn A) := measurable_restrictLabels _

def Separated (μ : Measure (V → ℝ)) (A B W : Set V) :=
  Separate μ (takeOn A) (takeOn B) (takeOn W)

theorem Separated.mono (m : Separated μ A B W)
    {S T : Set V} (a : S ⊆ A) (b : T ⊆ B) : Separated μ S T W :=
  Separate.restrict m (trim_meas a) (trim_meas b)

theorem trim_separate {U : Set V} (a : A ⊆ U) (b : B ⊆ U) (w : W ⊆ U) :
    Separate (law μ U) (trim a) (trim b) (trim w) ↔ Separated μ A B W := by
  have e {S : Set V} (j : S ⊆ U) {f : (S → ℝ) → ℝ≥0∞} (m : Measurable f)
      {g : (A → ℝ) → ℝ≥0∞} (n : Measurable g) :
      (∫⁻ x, g (trim a x) * f (trim j x) ∂law μ U) =
        ∫⁻ x, g (takeOn A x) * f (takeOn S x) ∂μ :=
    lintegral_map (f := fun x => g (trim a x) * f (trim j x))
      ((n.comp (trim_meas _)).mul (m.comp (trim_meas _))) (take_meas U)
  constructor
  · intro s f m
    obtain ⟨p,t,r⟩ := s _ m
    exact ⟨p,t,fun _ n => (e b m n).symm.trans ((r _ n).trans (e w t n))⟩
  intro s f m
  obtain ⟨p,t,r⟩ := s _ m
  exact ⟨p,t,fun _ n => (e b m n).trans ((r _ n).trans (e w t n).symm)⟩

def merge (A B : Set V) (u : (A → ℝ) × (B → ℝ)) (x : ↥(A ∪ B)) :=
  if h : x.val ∈ A then u.1 ⟨x,h⟩ else u.2 ⟨x,x.property.resolve_left h⟩

theorem merge_meas (A B : Set V) : Measurable (merge A B) := by
  apply measurable_pi_lambda
  intro i
  unfold merge
  split
  · exact (measurable_pi_apply _).comp measurable_fst
  exact (measurable_pi_apply _).comp measurable_snd

theorem merge_trim (x : ↥(A ∪ B) → ℝ) :
    merge A B (trim subset_union_left x,trim subset_union_right x) = x := by
  funext i
  unfold merge
  split <;> rfl

def overlap (A B : Set V) :
    Overlap (trim (show A ⊆ A ∪ B from subset_union_left)) (trim subset_union_right)
      (trim (show A ∩ B ⊆ A ∪ B from inter_subset_left.trans subset_union_left)) :=
  ⟨trim_meas _,trim_meas _,trim inter_subset_left,trim inter_subset_right,
    trim_meas _,trim_meas _,rfl,rfl⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem cut_iff (h : Finite μ ν (A ∪ B)) (s : Separated ν A B (A ∩ B)) :
    F μ ν (A ∪ B) + F μ ν (A ∩ B) = F μ ν A + F μ ν B ↔ Separated μ A B (A ∩ B) := by
  have c := (overlap A B).equality h ((trim_separate _ _ _).mpr s) (merge_meas A B) merge_trim
  rwa [trim_separate,law_trim,law_trim,law_trim,law_trim,law_trim,law_trim] at c

theorem cut_unique (a : law μ A = law ν A) (b : law μ B = law ν B)
    (s : Separated μ A B (A ∩ B)) (t : Separated ν A B (A ∩ B)) :
    law μ (A ∪ B) = law ν (A ∪ B) := by
  have e : ∀ {S T : Set V} (r : S ⊆ T), law μ T = law ν T →
      ∀ f : (S → ℝ) → ℝ≥0∞, Measurable f →
        (∫⁻ x, f (takeOn S x) ∂μ) = ∫⁻ x, f (takeOn S x) ∂ν := by
    intro S T r j f m
    have z : law μ S = law ν S := by rw [← law_trim μ r,j,law_trim]
    exact (lintegral_map m (take_meas S)).symm.trans
      ((congrArg (fun ρ => ∫⁻ x, f x ∂ρ) z).trans (lintegral_map m (take_meas S)))
  have c : μ.map (fun x => (takeOn A x,takeOn B x)) = ν.map (fun x => (takeOn A x,takeOn B x)) := by
    apply tests_ext (take_meas _) (take_meas _)
    intro f m g n
    obtain ⟨p,l,r⟩ := s _ m
    have q : Read ν (takeOn (A ∩ B)) (takeOn (A ∩ B)) (f ∘ takeOn B) p := by
      intro k h
      exact (e (Subset.refl _) b _ ((h.comp (trim_meas inter_subset_right)).mul m)).symm.trans
        ((r _ (h.comp (trim_meas inter_subset_left))).trans
          (e inter_subset_left a _ (h.mul l)))
    exact (r _ n).trans ((e (Subset.refl _) a _ (n.mul (l.comp (trim_meas inter_subset_left)))).trans
      ((Separate.test t (take_meas _) (trim_meas inter_subset_left) rfl m l q) _ n).symm)
  have j := congrArg (Measure.map (merge A B)) c
  have l : merge A B ∘ (fun x => (takeOn A x,takeOn B x)) = takeOn (A ∪ B) :=
    funext fun z => merge_trim (takeOn (A ∪ B) z)
  rwa [Measure.map_map (merge_meas _ _) ((take_meas _).prodMk (take_meas _)),
    Measure.map_map (merge_meas _ _) ((take_meas _).prodMk (take_meas _)),l] at j

end GaussianWave.Region

end

/-! Gaussian separation from real regression with possibly singular residuals. -/
noncomputable section
namespace GaussianWave.Split
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
variable {Ω α β ι : Type} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace ι] {μ ν : Measure Ω}
  {A : Ω → α} {B : Ω → β} {W : Ω → ι}

theorem extension {R : Type} [MeasurableSpace R] {Z : Ω → R}
    {q : α → ι} {g : ι × R → β} [IsProbabilityMeasure ν]
    (h : Glue.Extension ν A B q Z g) : Separate ν A B (q ∘ A) := by
  haveI := Measure.isProbabilityMeasure_map (μ := ν) h.noise.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) h.left.aemeasurable
  have e := (indepFun_iff_map_prod_eq_prod_map_map
    h.left.aemeasurable h.noise.aemeasurable).mp h.indep
  intro f m
  let p (w : ι) := ∫⁻ r, f (g (w,r)) ∂ν.map Z
  have n : Measurable p := (m.comp h.rebuild).lintegral_prod_right'
  refine ⟨p,n,?_⟩
  intro t c
  let u (v : α × R) := t v.1 * f (g (q v.1,v.2))
  have b : Measurable u := (c.comp measurable_fst).mul (m.comp (h.rebuild.comp
    ((h.core.comp measurable_fst).prodMk measurable_snd)))
  have z := lintegral_map (μ := ν) b (h.left.prodMk h.noise)
  rw [e,lintegral_prod _ b.aemeasurable] at z
  simp only [Function.comp_apply,h.exact_eq]
  change (∫⁻ x, u (A x,Z x) ∂ν) = _
  rw [← z,← lintegral_map (μ := ν) (f := fun x => t x * p (q x)) (c.mul (n.comp h.core)) h.left]
  exact lintegral_congr_ae (Filter.Eventually.of_forall fun a =>
    lintegral_const_mul (t a) (m.comp (h.rebuild.comp ((measurable_const (a := q a)).prodMk (measurable_id (α := R))))))

end GaussianWave.Split

namespace GaussianWave.Region
open MeasureTheory ProbabilityTheory Set Matrix Split
open scoped Classical
variable {V : Type} {A B : Set V} {K : V → V → ℝ}
    {ν : Measure (V → ℝ)} [IsProbabilityMeasure ν]

theorem gaussian_separation (G : GaussianRef ν K) (ha : A.Finite) (hb : B.Finite)
    (P : Predicts K A B) : Separated ν A B (A ∩ B) := by
  classical
  letI := ha.fintype
  letI := hb.fintype
  letI := (ha.union hb).fintype
  letI := (ha.inter_of_left B).fintype
  haveI := G.normal (A ∪ B)
  let m := law ν (A ∪ B)
  have C := G.moments (A ∪ B)
  choose u v a b spec using P
  let ia : A ⊆ A ∪ B := subset_union_left
  let ib : B ⊆ A ∪ B := subset_union_right
  let iw : A ∩ B ⊆ A := inter_subset_left
  let pr : (↥(A ∩ B) → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun y j => a j * y (u j) + b j * y (v j)
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring }
  let L : (↥(A ∪ B) → ℝ) →L[ℝ] (A → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := trim ia, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let Z : (↥(A ∪ B) → ℝ) →L[ℝ] (B → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => trim ib x - pr (trim iw (L x))
        map_add' := by
          intro x y
          rw [map_add,show trim iw (L x + L y) = trim iw (L x) + trim iw (L y) from rfl,
            map_add,show trim ib (x+y) = trim ib x + trim ib y from rfl]
          abel
        map_smul' := by
          intro c x
          rw [map_smul,show trim iw (c • L x) = c • trim iw (L x) from rfl,
            map_smul,show trim ib (c • x) = c • trim ib x from rfl,smul_sub]
          rfl }
  have orth (i : A) (j : B) : (∫ x, L x i * Z x j ∂m) = 0 := by
    let I : ↥(A ∪ B) := ⟨i, ia i.property⟩
    let J' : ↥(A ∪ B) := ⟨j, ib j.property⟩
    let U : ↥(A ∪ B) := ⟨u j, ia (u j).property.1⟩
    let W : ↥(A ∪ B) := ⟨v j, ia (v j).property.1⟩
    change (∫ x, x I * (x J' - (a j * x U + b j * x W)) ∂law ν (A ∪ B)) = 0
    have hi (k : ↥(A ∪ B)) : Integrable (fun x => x I * x k) (law ν (A ∪ B)) :=
      (C.square I).integrable_mul (C.square k)
    have hs : Integrable (fun x => a j * (x I * x U) + b j * (x I * x W)) (law ν (A ∪ B)) :=
      ((hi U).const_mul _).add ((hi W).const_mul _)
    simp_rw [mul_sub,mul_add,mul_left_comm _ (a j),mul_left_comm _ (b j)]
    rw [integral_sub (hi J') hs,
      integral_add ((hi U).const_mul _) ((hi W).const_mul _),
      integral_const_mul,integral_const_mul,C.pair,C.pair,C.pair]
    exact sub_eq_zero.mpr (spec j i i.property)
  let g := fun p : (↥(A ∩ B) → ℝ) × (B → ℝ) => p.2 + pr p.1
  have h : Glue.Extension m (trim ia) (trim ib) (trim iw) Z g := by
    refine ⟨trim_meas _,trim_meas _,trim_meas _,Z.continuous.measurable,?_,
      C.blocks_indep L Z orth,fun x => ?_⟩
    · exact measurable_snd.add (pr.toContinuousLinearMap.continuous.measurable.comp measurable_fst)
    · exact (sub_add_cancel (trim ib x) (pr (trim iw (trim ia x)))).symm
  exact (trim_separate ia ib (iw.trans ia)).mp (Split.extension h)

end GaussianWave.Region

end
