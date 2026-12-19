import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Algebraic core of the fixed-prior disagreement bound.
    This file alone is not a proof of the complete open problem. -/
namespace FixedPrior
noncomputable section

def prior (t x : ℝ) := 2 * x * (t+x) / (t+2*x)
def prob (t x : ℝ) := 2*x / (t+2*x)
def cap (t : ℝ) := 2*(1-t)/(2-t)
def tangDen (t u : ℝ) := t*t+2*t*u+2*u*u
def intercept (t u : ℝ) := 2*u*u / tangDen t u
def slope (t u : ℝ) := t / tangDen t u
def line (a c x : ℝ) := a + c*x

theorem tangent_slack (t u x : ℝ) (ht : 0 < t) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    (t+2*x)*tangDen t u *
      (line (intercept t u) (slope t u) (prior t x) - prob t x) =
    2*t*(x-u)^2 := by
  have hx' : t+2*x ≠ 0 := by positivity
  have hD : tangDen t u ≠ 0 := by dsimp [tangDen]; positivity
  unfold line intercept slope prob prior
  field_simp [hx',hD]
  unfold tangDen
  ring

theorem tangent_major (t u x : ℝ) (ht : 0 < t) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    prob t x ≤ line (intercept t u) (slope t u) (prior t x) := by
  have hxp : 0 < t+2*x := by positivity
  have hD : 0 < tangDen t u := by dsimp [tangDen]; positivity
  have h := tangent_slack t u x ht hu hx
  by_contra! hn
  have hd : line (intercept t u) (slope t u) (prior t x) - prob t x < 0 := sub_neg.mpr hn
  have hneg := mul_neg_of_pos_of_neg (mul_pos hxp hD) hd
  rw [h] at hneg
  exact (not_lt_of_ge (by positivity : 0 ≤ 2*t*(x-u)^2)) hneg

theorem tangent_contact (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u) :
    line (intercept t u) (slope t u) (prior t u) = prob t u := by
  have h := tangent_slack t u u ht hu hu
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  have hz : (t+2*u)*tangDen t u ≠ 0 := by dsimp [tangDen]; positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hz)

theorem mirror_slack (t u : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hu : 0 ≤ u) :
    (2-t)*tangDen t u *
      (line (intercept t u) (slope t u) (1-cap t) - cap t) =
    2*t*((u-(1-t))^2-(2-3*t)/2) := by
  have ht' : 2-t ≠ 0 := by linarith
  have hD : tangDen t u ≠ 0 := by dsimp [tangDen]; positivity
  unfold line intercept slope cap
  field_simp [ht',hD]
  unfold tangDen
  ring

/-- One of the two low-endpoint budget identities. It applies when the
high endpoint's allocation to outcome 0 is one. -/
theorem high_full_identity (a c t x : ℝ) (ht : 0<t) (hx : 0≤x) :
    (t+2*x)*(line a c (prior t x)-prob t x) =
    (t+x)*line a c x + x*(line a c (t+x)-2*(1-(t+x))) - 2*x*(t+x) := by
  unfold line prior prob
  field_simp [show t+2*x ≠ 0 by positivity]
  ring

/-- The other low-endpoint budget identity. -/
theorem high_not_full_identity (a c t x : ℝ) (ht : 0<t) (hx : x≤1-t) :
    (t+2*(1-t-x))*(line a c (1-prior t (1-t-x))-prob t (1-t-x)) =
    (1-(t+x))*line a c x + (1-x)*line a c (t+x) - 2*(1-(t+x)) := by
  have hz : t+2*(1-t-x) ≠ 0 := by linarith
  unfold line prior prob
  field_simp [hz]
  ring

end
end FixedPrior
#print axioms FixedPrior.tangent_major
#print axioms FixedPrior.mirror_slack
