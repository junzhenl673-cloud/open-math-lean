import Examples
import Boundary

/-! A sharp fixed-prior solution to Problem 5.3 of Burdzy–Pitman (ECP, 2020).
    The final two theorems are expressed using actual conditional expectations
    of a single measurable event, over arbitrary probability spaces for the upper bound. -/
namespace FixedPrior
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal
noncomputable section

theorem tangent_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E X Y : Ω → ℝ} (h : Forecasts μ E X Y) {t u : ℝ} (ht : 1/2<t) (ht1 : t≤1)
    (hu : 0≤u) (hue : u≤edge t) :
    (∫ ω, hit t (X ω) (Y ω) ∂μ) ≤ line (intercept t u) (slope t u) (∫ ω, E ω ∂μ) := by
  have m := tan_range ht.le hu
  exact affine_majorant h ht m.1 m.2.1 m.2.2
    (fun l hl => tangent_major _ _ _ (by linarith) hu hl.1)
    (fun _ hl => mirror_curve_major ht ht1 hu hue hl)

theorem cap_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E X Y : Ω → ℝ} (h : Forecasts μ E X Y) {t : ℝ} (ht : 1/2<t) (ht1 : t≤1) :
    (∫ ω, hit t (X ω) (Y ω) ∂μ) ≤ cap t := by
  have ht' : 0<t := by linarith
  have m := cap_range ht' ht1
  have H (l : ℝ) (hl : l ∈ Icc (0:ℝ) (1-t)) : prob t l ≤ cap t := by
    rw [←(end_eq_cap t).2]; exact prob_monotone ht' hl.1 hl.2
  simpa [line] using affine_majorant h ht m.1 (le_refl (0:ℝ)) (by linarith [m.2])
    (fun l hl => by simpa [line] using H l hl) (fun l hl => by simpa [line] using H l hl)

theorem upper_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E X Y : Ω → ℝ} (h : Forecasts μ E X Y) {t q : ℝ} (ht : 1/2<t) (ht1 : t≤1)
    (hq : 0≤q) (pEq : (∫ ω, E ω ∂μ) = q) :
    (∫ ω, hit t (X ω) (Y ω) ∂μ) ≤ answerHalf t q := by
  have ht' : 0<t := by linarith
  have he := edge_range ht.le ht1
  unfold answerHalf
  split_ifs with hcur hlin
  · have hu := inverse_prior ht' hq
    have hb := tangent_bound h ht ht1 hu.1 (inv_le_edge ht ht1 hq hcur)
    have hcontact := tangent_contact t (invPrior t q) ht' hu.1
    rw [hu.2] at hcontact
    rwa [pEq,hcontact] at hb
  · simpa only [pEq] using tangent_bound h ht ht1 he.1 le_rfl
  · exact cap_bound h ht ht1

theorem attain_half {t q : ℝ} (ht : 1/2<t) (ht1 : t≤1) (hq0 : 0≤q) (hq1 : q≤1/2) :
    Ach t q (answerHalf t q) := by
  have ht' : 0<t := by linarith
  have he := edge_range ht.le ht1
  have Eend : Ach t (cap t) (cap t) := by
    simpa only [(end_eq_cap t).1,(end_eq_cap t).2] using
      curve_attained (l:=1-t) ht' ⟨by linarith,le_rfl⟩
  have Em := ach_reflect Eend
  unfold answerHalf
  split_ifs with hcur hlin
  · have hu := inverse_prior ht' hq0
    have hul := (inv_le_edge ht ht1 hq0 hcur).trans he.2
    simpa only [hu.2] using curve_attained (l:=invPrior t q) ht' ⟨hu.1,hul⟩
  · have R := inter_regime ht ht1 (not_le.mp hcur) hlin
    let a := intercept t (edge t)
    let c := slope t (edge t)
    have A : Ach t (prior t (edge t)) (line a c (prior t (edge t))) := by
      rw [show line a c (prior t (edge t)) = _ from tangent_contact _ _ ht' he.1]
      exact curve_attained ht' he
    have B : Ach t (1-cap t) (line a c (1-cap t)) := by
      rw [show line a c (1-cap t) = _ from mirror_contact ht R.1]; exact Em
    exact ach_between A B (not_le.mp hcur).le R.2.le
  · have hordered : min (cap t) (1-cap t) ≤ q := le_of_not_gt hlin
    have H (p₁ p₂ : ℝ) (A : Ach t p₁ (cap t)) (B : Ach t p₂ (cap t)) (lo : p₁≤q) (hi : q≤p₂) :
        Ach t q (cap t) := by
      simpa [line] using (ach_between (a:=cap t) (c:=0) (by simpa [line] using A) (by simpa [line] using B) lo hi)
    rcases le_total (cap t) (1-cap t) with h|h
    · rw [min_eq_left h] at hordered
      exact H _ _ Eend Em hordered (by linarith)
    · rw [min_eq_right h] at hordered
      exact H _ _ Em Eend hordered (by linarith)

theorem canonical_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E X Y : Ω → ℝ} (h : Forecasts μ E X Y) {t p : ℝ} (ht : 1/2≤t) (ht1 : t≤1)
    (hp : p ∈ Icc (0:ℝ) 1) (hmean : (∫ ω, E ω ∂μ) = p) :
    (∫ ω, hit t (X ω) (Y ω) ∂μ) ≤ answer t p := by
  have her := mean_reflect (intRange h.event_meas (event_range h.event_01))
  rw [hmean] at her
  have flip : (∫ ω, hit t (1-X ω) (1-Y ω) ∂μ) = ∫ ω, hit t (X ω) (Y ω) ∂μ := by simp only [hit_reflect]
  unfold answer
  split_ifs with hhalf
  · subst t
    rcases le_total p (1-p) with HH|HH
    · rw [min_eq_left HH,←hmean]; exact half_cert h
    · rw [min_eq_right HH,←her,←flip]; exact half_cert h.reflect
  · have ht' := lt_of_le_of_ne ht (Ne.symm hhalf)
    rcases le_total p (1-p) with HH|HH
    · rw [min_eq_left HH]; exact upper_half h ht' ht1 hp.1 hmean
    · rw [min_eq_right HH,←flip]; exact upper_half h.reflect ht' ht1 (by linarith [hp.2]) her

theorem all_attained {t p : ℝ} (ht : 1/2≤t) (ht1 : t≤1) (hp : p ∈ Icc (0:ℝ) 1) :
    Ach t p (answer t p) := by
  have H (q : ℝ) (hq0 : 0≤q) (hq1 : q≤1/2) :
      Ach t q (if t=1/2 then 2*q else answerHalf t q) := by
    split_ifs with h
    · subst t; exact half_attained hq0 hq1
    · exact attain_half (lt_of_le_of_ne ht (Ne.symm h)) ht1 hq0 hq1
  unfold answer
  rcases le_total p (1-p) with hh|hh
  · rw [min_eq_left hh]; exact H p hp.1 (by linarith)
  · rw [min_eq_right hh]
    have hh' := ach_reflect (H (1-p) (by linarith [hp.2]) (by linarith))
    rwa [show 1-(1-p)=p by ring] at hh'

theorem upper_for_conditional_probabilities {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    {m n : MeasurableSpace Ω} (hm : m≤mΩ) (hn : n≤mΩ) {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/2) :
    μ.real {ω | 1-δ ≤ |(μ[A.indicator (fun _ => (1:ℝ))|m]) ω - (μ[A.indicator (fun _ => (1:ℝ))|n]) ω|} ≤
      answer (1-δ) (μ.real A) := by
  letI : MeasurableSpace Ω := mΩ
  have h := forecasts_of_condExp hA hm hn (μ:=μ)
  have hh : (∫ ω, A.indicator (fun _ => (1:ℝ)) ω ∂μ) = μ.real A := integral_indicator_one hA
  have hp : μ.real A ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have H := canonical_upper h (t:=1-δ) (by linarith) (by linarith) hp hh
  simpa only [integral_hit h.x_meas h.y_meas] using H

end
end FixedPrior
#print axioms FixedPrior.upper_for_conditional_probabilities
#print axioms FixedPrior.all_attained
