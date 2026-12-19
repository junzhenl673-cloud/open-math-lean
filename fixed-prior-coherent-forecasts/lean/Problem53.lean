import Solution

/-!
# The original fixed-prior optimization problem
`problem53` says that the displayed number is the **maximum**, not merely an upper
bound. `upper_for_conditional_probabilities` is additionally universe-polymorphic.
Two forecasts are the conditional expectations of one and the same event with
respect to two arbitrary sub-σ-algebras.  There is no independence hypothesis.
-/
namespace FixedPrior
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal
noncomputable section

def conditionalDisagreement {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω)
    (m n : MeasurableSpace Ω) (t : ℝ) := μ.real
      {ω | t ≤ |(μ[A.indicator (fun _ => (1:ℝ))|m]) ω - (μ[A.indicator (fun _ => (1:ℝ))|n]) ω|}

def exampleEvent : Set Obs := {o | ev o = 1}
abbrev exampleMX : MeasurableSpace Obs := (inferInstance : MeasurableSpace ℝ).comap fx
abbrev exampleMY : MeasurableSpace Obs := (inferInstance : MeasurableSpace ℝ).comap fy

theorem event_meas : MeasurableSet exampleEvent := measurableSet_eq_fun measurable_fst measurable_const

theorem exampleMX_le : exampleMX ≤ (inferInstance : MeasurableSpace Obs) :=
  (measurable_fst.comp measurable_snd).comap_le
theorem exampleMY_le : exampleMY ≤ (inferInstance : MeasurableSpace Obs) :=
  (measurable_snd.comp measurable_snd).comap_le

theorem attained_conditional {t p v : ℝ} (h : Ach t p v) :
    ∃ μ : Measure Obs, IsProbabilityMeasure μ ∧ μ.real exampleEvent = p ∧
      conditionalDisagreement μ exampleEvent exampleMX exampleMY t = v := by
  classical
  obtain ⟨W,wp,wv⟩ := h
  let μ := atomsMeasure W.atoms
  letI : IsProbabilityMeasure μ := W.probability
  have hm : Forecasts μ ev fx fy := W.forecasts
  have evEq : ev =ᵐ[μ] exampleEvent.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [hm.event_01] with o he
    rcases he with h0|h1
    · have hn : o ∉ exampleEvent := by change ¬ev o=1; rw [h0]; norm_num
      rw [indicator_of_notMem hn,h0]
    · have hy : o ∈ exampleEvent := h1
      rw [indicator_of_mem hy,h1]
  have iE := intRange hm.event_meas (event_range hm.event_01)
  have xEq : fx =ᵐ[μ] μ[exampleEvent.indicator (fun _ => (1:ℝ))|exampleMX] :=
    (calibrated_is_condExp iE hm.x_meas hm.x_range hm.x_cal).trans (condExp_congr_ae evEq)
  have yEq : fy =ᵐ[μ] μ[exampleEvent.indicator (fun _ => (1:ℝ))|exampleMY] :=
    (calibrated_is_condExp iE hm.y_meas hm.y_range hm.y_cal).trans (condExp_congr_ae evEq)
  refine ⟨μ,inferInstance,?_,?_⟩
  · calc
      μ.real exampleEvent = ∫ o, exampleEvent.indicator (fun _ => (1:ℝ)) o ∂μ :=
        (integral_indicator_one event_meas).symm
      _ = ∫ o, ev o ∂μ := integral_congr_ae evEq.symm
      _ = p := (integral_expect _ (fun a ha => (W.valid _ ha).1) _).trans wp
  · unfold conditionalDisagreement
    rw [←integral_hit (stronglyMeasurable_condExp.mono exampleMX_le).measurable
      (stronglyMeasurable_condExp.mono exampleMY_le).measurable]
    calc
      _ = ∫ o, hit t (fx o) (fy o) ∂μ := integral_congr_ae (by
        filter_upwards [xEq,yEq] with o hx hy; rw [hx,hy])
      _ = v := (integral_expect _ (fun a ha => (W.valid _ ha).1) _).trans wv

/-- Exactly the possible disagreement probabilities at the given threshold and
    prior, ranging over all small probability spaces and pairs of information sets. -/
def possible (δ p : ℝ) : Set ℝ := {v |
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ), IsProbabilityMeasure μ ∧
    ∃ (A : Set Ω) (m n : MeasurableSpace Ω), MeasurableSet[mΩ] A ∧
      m ≤ mΩ ∧ n ≤ mΩ ∧ μ.real A = p ∧ @conditionalDisagreement Ω mΩ μ A m n (1-δ) = v}

/-- The optimum in Burdzy–Pitman (2020), Problem 5.3.  This realizes the endpoint
and also covers the limiting case δ=0 not requested in the paper. -/
theorem problem53 {δ p : ℝ} (hδ : δ ∈ Icc (0:ℝ) (1/2)) (hp : p ∈ Icc (0:ℝ) 1) :
    IsGreatest (possible δ p) (answer (1-δ) p) := by
  have ht : 1/2≤1-δ := by linarith [hδ.2]
  have ht' : 1-δ≤1 := by linarith [hδ.1]
  obtain ⟨μ,pi,he,hd⟩ := attained_conditional (all_attained ht ht' hp)
  refine ⟨⟨Obs,inferInstance,μ,pi,exampleEvent,exampleMX,exampleMY,
    event_meas,exampleMX_le,exampleMY_le,he,hd⟩,?_⟩
  rintro v ⟨Ω,mΩ,μ,hpi,A,m,n,hA,hm,hn,he,hd⟩
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure μ := hpi
  have H := upper_for_conditional_probabilities (μ:=μ) hA hm hn hδ.1 hδ.2
  change conditionalDisagreement μ A m n (1-δ) ≤ answer (1-δ) (μ.real A) at H
  rwa [he,hd] at H

end
end FixedPrior
#print axioms FixedPrior.problem53
