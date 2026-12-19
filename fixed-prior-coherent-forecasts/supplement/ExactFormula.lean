import Problem53
import ClosedForm

namespace FixedPrior
open Set
noncomputable section

/-- Closed form in the notation of the paper, including its tangent segment. -/
def explicitAnswer (t p : ℝ) : ℝ :=
  let q := min p (1-p)
  let u := edge t
  if t=1/2 then 2*q
  else if q ≤ prior t u then (t+q-Real.sqrt (t^2+q^2))/t
  else if q < min (cap t) (1-cap t) then prob t u + slope t u*(q - prior t u)
  else cap t

theorem answer_closed_eq {t p : ℝ} (ht : 1/2≤t) (ht1 : t≤1) (hp : p ∈ Icc (0:ℝ) 1) :
    answer t p = explicitAnswer t p := by
  have ht0 : 0<t := by linarith
  have hq : 0≤min p (1-p) := le_min hp.1 (sub_nonneg.mpr hp.2)
  have he0 := (edge_range ht ht1).1
  have hc := tangent_contact t (edge t) ht0 he0
  simp only [answer,explicitAnswer,answerHalf]
  split_ifs with hhalf hfirst hmiddle
  · rfl
  · exact curved_closed ht0 hq
  · unfold line at hc ⊢
    linarith only [hc]
  · rfl

/-- IsGreatest for the formula exactly as written in the accompanying manuscript. -/
theorem problem53_explicit {δ p : ℝ} (hδ : δ ∈ Icc (0:ℝ) (1/2)) (hp : p ∈ Icc (0:ℝ) 1) :
    IsGreatest (possible δ p) (explicitAnswer (1-δ) p) := by
  rw [←answer_closed_eq (by linarith [hδ.2]) (by linarith [hδ.1]) hp]
  exact problem53 hδ hp

end
end FixedPrior
#print axioms FixedPrior.problem53_explicit
