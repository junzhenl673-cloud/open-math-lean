import Envelope

namespace FixedPrior
open Set
noncomputable section

/-- The curved part can equivalently be read without the inverse parameter. -/
theorem curved_closed {t q : ℝ} (ht : 0<t) (hq : 0≤q) :
    prob t (invPrior t q) = (t+q-Real.sqrt (t^2+q^2))/t := by
  have hsq := Real.sq_sqrt (show 0≤t^2+q^2 by positivity)
  have h := (inverse_prior ht hq).1
  have hden : t+2*invPrior t q ≠ 0 := by positivity
  unfold prob
  apply (div_eq_div_iff hden ht.ne').2
  unfold invPrior
  nlinarith only [hsq]

theorem cutoff_order {t : ℝ} (ht : 1/2<t) (ht1 : t≤1) :
    prior t (edge t) ≤ min (cap t) (1-cap t) := by
  have ht' : 0<t := by linarith
  have he := edge_range ht.le ht1
  have e := end_eq_cap t
  have hp := prior_monotone ht' he.1 he.2
  rw [e.1] at hp
  refine le_min hp ?_
  rcases le_total t (2/3) with h|h
  · have hc := mirror_contact ht h
    have hcon := tangent_contact t (edge t) ht' he.1
    have hdiff := prob_monotone ht' he.1 he.2
    rw [e.2] at hdiff
    have hd : 0<tangDen t (edge t) := by unfold tangDen; have := he.1; positivity
    have hs : 0<slope t (edge t) := div_pos ht' hd
    unfold line at hc hcon
    by_contra! hh
    nlinarith only [hc,hcon,hdiff,mul_pos hs (sub_pos.mpr hh)]
  · have hcap : cap t ≤ 1/2 := (div_le_iff₀ (show 0<2-t by linarith)).mpr (by linarith)
    linarith

end
end FixedPrior
#print axioms FixedPrior.curved_closed
