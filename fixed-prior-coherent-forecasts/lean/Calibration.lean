import FixedPrior
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

namespace FixedPrior
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal
noncomputable section

/-- A forecast about a 0/1 variable is calibrated when multiplying it
by any bounded measurable test of that forecast has the same expectation
as multiplying the event variable by that test. -/
def Calibrated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E X : Ω → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Measurable g → (∀ x ∈ Icc (0:ℝ) 1, ‖g x‖ ≤ 1) →
  ∫ ω, g (X ω) * E ω ∂μ = ∫ ω, g (X ω) * X ω ∂μ

/-- In particular every actual conditional probability forecast is calibrated. -/
theorem calibrated_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {E : Ω → ℝ} (hiE : Integrable E μ)
    (hx : ∀ᵐ ω ∂μ, (μ[E|m]) ω ∈ Icc (0:ℝ) 1) :
    @Calibrated Ω mΩ μ E (μ[E|m]) := by
  intro g hg hgb
  let f := fun ω => g ((μ[E|m]) ω)
  have hf : StronglyMeasurable[m] f :=
    (hg.comp stronglyMeasurable_condExp.measurable).stronglyMeasurable
  have int_fg : Integrable (f * E) μ :=
    hiE.bdd_mul (hf.mono hm).aestronglyMeasurable (hx.mono fun ω hω => hgb _ hω)
  exact (integral_condExp (f:=f * E) hm).symm.trans <|
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf int_fg hiE)

theorem calibrated_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E X : Ω → ℝ} (h : Calibrated μ E X) : ∫ ω, X ω ∂μ = ∫ ω, E ω ∂μ := by
  simpa using (h (fun _ => 1) measurable_const (by simp)).symm

def boundedPair (f : ℝ → ℝ) := ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc (0:ℝ) 1

theorem test_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hm : Measurable X) (hx : ∀ᵐ ω ∂μ, X ω ∈ Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Measurable f) (hf' : boundedPair f) :
    Integrable (fun ω => f (X ω)) μ := by
  exact Integrable.of_bound (hf.comp hm).aestronglyMeasurable (1:ℝ)
    (hx.mono fun ω hω => by rw [Real.norm_eq_abs,abs_of_nonneg (hf' _ hω).1]; exact (hf' _ hω).2)

theorem calibrate_cost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {E X : Ω → ℝ} (hX : Calibrated μ E X) (mX : Measurable X)
    (hx : ∀ᵐ ω ∂μ, X ω ∈ Icc (0:ℝ) 1) (iE : Integrable E μ)
    {f g : ℝ → ℝ} (hf : Measurable f) (hf' : boundedPair f)
    (hg : Measurable g) (hg' : boundedPair g) :
    (∫ ω, (1-E ω)*f (X ω)+E ω*g (X ω) ∂μ) =
    ∫ ω, (1-X ω)*f (X ω)+X ω*g (X ω) ∂μ := by
  have iX := test_integrable mX hx measurable_id (fun _ h => h)
  have norm_f (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ‖f z‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf' _ hz).1]; exact (hf' _ hz).2
  have norm_g (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ‖g z‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hg' _ hz).1]; exact (hg' _ hz).2
  have iF := test_integrable mX hx hf hf'
  have iFE := iE.bdd_mul (hf.comp mX).aestronglyMeasurable (hx.mono fun _ h => norm_f _ h)
  have iFX := iX.bdd_mul (hf.comp mX).aestronglyMeasurable (hx.mono fun _ h => norm_f _ h)
  have iGE := iE.bdd_mul (hg.comp mX).aestronglyMeasurable (hx.mono fun _ h => norm_g _ h)
  have iGX := iX.bdd_mul (hg.comp mX).aestronglyMeasurable (hx.mono fun _ h => norm_g _ h)
  have rw1 (e f₀ g₀ : ℝ) : (1-e)*f₀+e*g₀ = (f₀-f₀*e)+g₀*e := by ring
  simp_rw [rw1]
  have hL := integral_add (iF.sub iFE) iGE
  have hR := integral_add (iF.sub iFX) iGX
  have hL' := integral_sub iF iFE
  have hR' := integral_sub iF iFX
  simp only [Pi.sub_apply, Function.comp_apply,id_eq] at hL hR hL' hR'
  rw [hL,hR,hL',hR',hX f hf norm_f,hX g hg norm_g]

end
end FixedPrior
#print axioms FixedPrior.calibrate_cost
