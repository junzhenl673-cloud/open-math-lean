import Certificate

namespace FixedPrior
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal
noncomputable section

theorem calibrated_is_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E X : Ω → ℝ} (iE : Integrable E μ) (mX : Measurable X)
    (hX : ∀ᵐ ω ∂μ, X ω ∈ Icc (0:ℝ) 1) (cal : Calibrated μ E X) :
    X =ᵐ[μ] μ[E | (inferInstance : MeasurableSpace ℝ).comap X] := by
  classical
  apply ae_eq_condExp_of_forall_setIntegral_eq mX.comap_le iE
    (fun _ _ _ => (intRange mX hX).integrableOn)
  · intro s hs _
    obtain ⟨b,hb,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have H := cal (b.indicator fun _ => 1) (measurable_const.indicator hb) (by
      intro x _; by_cases hx : x ∈ b <;> simp [hx])
    have key (Z : Ω → ℝ) (w : Ω) : b.indicator (fun _ => 1) (X w) * Z w =
        (X ⁻¹' b).indicator Z w := by
      by_cases h : X w ∈ b <;> simp [h]
    simp_rw [key] at H
    simpa only [integral_indicator (mX hb)] using H.symm
  · exact (comap_measurable X).stronglyMeasurable.aestronglyMeasurable

theorem forecasts_of_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    {m n : MeasurableSpace Ω} (hm : m ≤ mΩ) (hn : n ≤ mΩ) :
    @Forecasts Ω mΩ μ (A.indicator (fun _ => 1))
      (μ[A.indicator (fun _ => (1:ℝ)) | m]) (μ[A.indicator (fun _ => (1:ℝ)) | n]) := by
  classical
  letI : MeasurableSpace Ω := mΩ
  let E : Ω → ℝ := A.indicator (fun _ => 1)
  have mE : @Measurable Ω ℝ mΩ _ E := measurable_const.indicator hA
  have h01 : ∀ ω, E ω = 0 ∨ E ω = 1 := by intro ω; by_cases h : ω ∈ A <;> simp [E,h]
  have er := event_range (μ:=μ) (ae_of_all _ h01)
  have iE := intRange mE er
  have hRange (k : MeasurableSpace Ω) (hk : k≤mΩ) :
      ∀ᵐ ω ∂μ, (μ[E|k]) ω ∈ Icc (0:ℝ) 1 := by
    letI : MeasurableSpace Ω := mΩ
    have hlo := condExp_nonneg (m:=k) (er.mono fun ω h => h.1)
    have hhi := condExp_mono (m:=k) iE (integrable_const (1:ℝ)) (er.mono fun ω h => h.2)
    rw [condExp_const hk] at hhi
    filter_upwards [hlo,hhi] with ω h1 h2 using ⟨h1,h2⟩
  exact ⟨mE,ae_of_all _ h01,(stronglyMeasurable_condExp.mono hm).measurable,
    (stronglyMeasurable_condExp.mono hn).measurable,hRange m hm,hRange n hn,
    calibrated_condExp hm iE (hRange m hm),calibrated_condExp hn iE (hRange n hn)⟩

theorem calibrated_reflect {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E X : Ω → ℝ} (iE : Integrable E μ) (mX : Measurable X)
    (hX : ∀ᵐ ω ∂μ, X ω ∈ Icc (0:ℝ) 1) (cal : Calibrated μ E X) :
    Calibrated μ (fun ω => 1-E ω) (fun ω => 1-X ω) := by
  intro f hf bf
  let k := fun z : ℝ => f (1-z)
  have mk : Measurable k := by unfold k; fun_prop
  have bk (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ‖k z‖ ≤ 1 :=
    bf (1-z) ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have bound := hX.mono fun ω h => bk _ h
  have iX := intRange mX hX
  have iK := Integrable.of_bound (mk.comp mX).aestronglyMeasurable (1:ℝ) bound
  have iKE := iE.bdd_mul (mk.comp mX).aestronglyMeasurable bound
  have iKX := iX.bdd_mul (mk.comp mX).aestronglyMeasurable bound
  change (∫ ω, k (X ω)*(1-E ω) ∂μ) = ∫ ω, k (X ω)*(1-X ω) ∂μ
  simp only [mul_sub,mul_one]
  have hL := integral_sub iK iKE; have hR := integral_sub iK iKX
  simp only [Function.comp_apply] at hL hR
  rw [hL,hR,cal k mk bk]

theorem Forecasts.reflect {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E X Y : Ω → ℝ} (h : Forecasts μ E X Y) :
    Forecasts μ (fun ω => 1-E ω) (fun ω => 1-X ω) (fun ω => 1-Y ω) := by
  have flip (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : 1-z ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have er := event_range h.event_01
  have iE := intRange h.event_meas er
  refine ⟨measurable_const.sub h.event_meas,?_,measurable_const.sub h.x_meas,
    measurable_const.sub h.y_meas,h.x_range.mono (fun _ h => flip _ h),
    h.y_range.mono (fun _ h => flip _ h),calibrated_reflect iE h.x_meas h.x_range h.x_cal,
    calibrated_reflect iE h.y_meas h.y_range h.y_cal⟩
  filter_upwards [h.event_01] with ω h; rcases h with h|h <;> simp [h]

theorem hit_reflect (t x y : ℝ) : hit t (1-x) (1-y) = hit t x y := by
  unfold hit
  rw [show (1-x)-(1-y) = -(x-y) by ring,abs_neg]

end
end FixedPrior
#print axioms FixedPrior.forecasts_of_condExp
#print axioms FixedPrior.calibrated_is_condExp
