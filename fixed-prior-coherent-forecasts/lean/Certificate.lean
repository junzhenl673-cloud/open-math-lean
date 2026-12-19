import Calibration
import Potentials

namespace FixedPrior
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal
noncomputable section

def hit (t x y : ℝ) : ℝ := if t ≤ |x-y| then 1 else 0

/-- A probability model for two forecasts of one event.  No independence, finiteness,
    or assumptions on the two forecasters' information are imposed. -/
structure Forecasts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E X Y : Ω → ℝ) : Prop where
  event_meas : Measurable E
  event_01 : ∀ᵐ ω ∂μ, E ω = 0 ∨ E ω = 1
  x_meas : Measurable X
  y_meas : Measurable Y
  x_range : ∀ᵐ ω ∂μ, X ω ∈ Icc (0:ℝ) 1
  y_range : ∀ᵐ ω ∂μ, Y ω ∈ Icc (0:ℝ) 1
  x_cal : Calibrated μ E X
  y_cal : Calibrated μ E Y

theorem integral_hit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (t : ℝ) :
    ∫ ω, hit t (X ω) (Y ω) ∂μ = μ.real {ω | t≤|X ω-Y ω|} := by
  classical
  have h := measurableSet_le (g:=fun ω => |X ω-Y ω|) (f:=fun _ => t) measurable_const (by fun_prop)
  exact integral_indicator_one h

theorem hit_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (t : ℝ) :
    Integrable (fun ω => hit t (X ω) (Y ω)) μ := by
  have h := measurableSet_le (g:=fun ω => |X ω-Y ω|) (f:=fun _ => t) measurable_const (by fun_prop)
  exact (integrable_const (1:ℝ)).indicator h

theorem intRange {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hx : ∀ᵐ ω ∂μ, X ω ∈ Icc (0:ℝ) 1) : Integrable X μ :=
  test_integrable hX hx measurable_id (fun _ h => h)

theorem event_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    (h : ∀ᵐ ω ∂μ, E ω = 0 ∨ E ω = 1) : ∀ᵐ ω ∂μ, E ω ∈ Icc (0:ℝ) 1 := by
  filter_upwards [h] with ω h; rcases h with h|h <;> rw [h] <;> constructor <;> norm_num

def cost (f g : ℝ → ℝ) (e x : ℝ) := (1-e)*f x+e*g x

theorem cost_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {E X : Ω → ℝ} (mE : Measurable E) (hE : ∀ᵐ ω ∂μ, E ω ∈ Icc (0:ℝ) 1)
    (mX : Measurable X) (hX : ∀ᵐ ω ∂μ, X ω ∈ Icc (0:ℝ) 1)
    {f g : ℝ → ℝ} (mf : Measurable f) (bf : boundedPair f) (mg : Measurable g) (bg : boundedPair g) :
    Integrable (fun ω => cost f g (E ω) (X ω)) μ := by
  apply intRange (by unfold cost; fun_prop)
  filter_upwards [hE,hX] with ω he hx
  unfold cost
  have he0 := he.1; have he1 := he.2
  have hf0 := (bf _ hx).1; have hf1 := (bf _ hx).2
  have hg0 := (bg _ hx).1; have hg1 := (bg _ hx).2
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr he1) hf0) (mul_nonneg he0 hg0)
  · nlinarith only [mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hf1),
        mul_nonneg he0 (sub_nonneg.mpr hg1)]

theorem cost_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E X : Ω → ℝ} (iE : Integrable E μ) (hC : Calibrated μ E X)
    (mX : Measurable X) (hX : ∀ᵐ ω ∂μ, X ω ∈ Icc (0:ℝ) 1)
    {f g : ℝ → ℝ} (mf : Measurable f) (bf : boundedPair f) (mg : Measurable g) (bg : boundedPair g)
    {a c : ℝ} (budget : ∀ x ∈ Icc (0:ℝ) 1, cost f g x x ≤ line a c x / 2) :
    (∫ ω, cost f g (E ω) (X ω) ∂μ) ≤ line a c (∫ ω, E ω ∂μ) / 2 := by
  have iX := intRange mX hX
  have iB : Integrable (fun ω => line a c (X ω)/2) μ :=
    ((integrable_const a).add (iX.const_mul c)).div_const _
  change (∫ ω, (1-E ω)*f (X ω)+E ω*g (X ω) ∂μ) ≤ _
  rw [calibrate_cost hC mX hX iE mf bf mg bg]
  calc
    _ ≤ ∫ ω, line a c (X ω) / 2 ∂μ :=
      integral_mono_ae (cost_integrable mX hX mX hX mf bf mg bg) iB (hX.mono fun ω h => budget _ h)
    _ = _ := by
      unfold line
      rw [integral_div,integral_add (integrable_const a) (iX.const_mul c),integral_const_mul,calibrated_mean hC]
      simp

/-- The general dual-certificate inequality, for arbitrary probability spaces. -/
theorem certificate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E X Y : Ω → ℝ} (h : Forecasts μ E X Y) {t a c : ℝ} {f g : ℝ → ℝ}
    (mf : Measurable f) (bf : boundedPair f) (mg : Measurable g) (bg : boundedPair g)
    (cf : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, t ≤ |x-y| → 1 ≤ f x+f y)
    (cg : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, t ≤ |x-y| → 1 ≤ g x+g y)
    (budget : ∀ x ∈ Icc (0:ℝ) 1, cost f g x x ≤ line a c x / 2) :
    (∫ ω, hit t (X ω) (Y ω) ∂μ) ≤ line a c (∫ ω, E ω ∂μ) := by
  have er := event_range h.event_01
  have iE := intRange h.event_meas er
  have bX := cost_bound iE h.x_cal h.x_meas h.x_range mf bf mg bg budget
  have bY := cost_bound iE h.y_cal h.y_meas h.y_range mf bf mg bg budget
  have iX := cost_integrable h.event_meas er h.x_meas h.x_range mf bf mg bg
  have iY := cost_integrable h.event_meas er h.y_meas h.y_range mf bf mg bg
  calc
    _ ≤ ∫ ω, cost f g (E ω) (X ω) + cost f g (E ω) (Y ω) ∂μ := by
      apply integral_mono_ae (hit_integrable h.x_meas h.y_meas t) (iX.add iY)
      filter_upwards [h.x_range,h.y_range,h.event_01] with ω hx hy he
      by_cases hs : t ≤ |X ω-Y ω|
      · rcases he with h0|h1
        · simpa [hit,hs,cost,h0] using cf _ hx _ hy hs
        · simpa [hit,hs,cost,h1] using cg _ hx _ hy hs
      · rcases he with h0|h1
        · simpa [hit,hs,cost,h0] using add_nonneg (bf _ hx).1 (bf _ hy).1
        · simpa [hit,hs,cost,h1] using add_nonneg (bg _ hx).1 (bg _ hy).1
    _ ≤ _ := by rw [integral_add iX iY]; linarith only [bX,bY]

theorem affine_majorant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E X Y : Ω → ℝ} (h : Forecasts μ E X Y) {t a c : ℝ} (ht : 1/2<t)
    (ha : 0≤a) (hc : 0≤c) (hac : a+c≤2)
    (maj : ∀ l ∈ Icc (0:ℝ) (1-t), prob t l ≤ line a c (prior t l))
    (ref : ∀ l ∈ Icc (0:ℝ) (1-t), prob t l ≤ line a c (1-prior t l)) :
    (∫ ω, hit t (X ω) (Y ω) ∂μ) ≤ line a c (∫ ω, E ω ∂μ) := by
  have ht0 : 0<t := by linarith
  have bnd (y : ℝ) (hy : y ∈ Icc t 1) := high01_mem ha hc hac (ht0.trans_le hy.1) hy.2
  have mon (x : ℝ) (hx : x ∈ Icc t 1) (y : ℝ) (hy : y ∈ Icc t 1) (hxy : x≤y) :=
    high01_mono ha hc hac (ht0.trans_le hx.1) hxy hy.2
  exact certificate h (measurableWeight t (measurableHigh0 a c))
    (fun _ hx => mem_weight ht (fun y hy => (bnd y hy).1) hx)
    (measurableWeight t (measurableHigh1 a c))
    (fun _ hx => mem_weight ht (fun y hy => (bnd y hy).2) hx)
    (fun _ hx _ hy hs => coverage ht (fun x hx y hy hxy => (mon x hx y hy hxy).1) hx hy hs)
    (fun _ hx _ hy hs => coverage ht (fun x hx y hy hxy => (mon x hx y hy hxy).2) hx hy hs)
    (fun _ hx => allBudget ht ha hc maj ref hx)

end
end FixedPrior
#print axioms FixedPrior.affine_majorant
