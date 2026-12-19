import FixedPrior
import Mathlib.Data.Real.Sqrt
namespace FixedPrior
open Set
noncomputable section

def edge (t : ℝ) := 1-t-Real.sqrt ((2-3*t)/2)
def invPrior (t q : ℝ) := (q-t+Real.sqrt (t^2+q^2))/2
def answerHalf (t q : ℝ) :=
  if q ≤ prior t (edge t) then prob t (invPrior t q)
  else if q < min (cap t) (1-cap t) then line (intercept t (edge t)) (slope t (edge t)) q
  else cap t

def answer (t p : ℝ) :=
  if t = 1/2 then 2*min p (1-p) else answerHalf t (min p (1-p))

theorem end_eq_cap (t : ℝ) : prior t (1-t) = cap t ∧ prob t (1-t) = cap t := by
  unfold prior prob cap
  rw [show t+(1-t) = 1 by ring, show t+2*(1-t) = 2-t by ring, mul_one]
  exact ⟨rfl,rfl⟩

theorem cap_range {t : ℝ} (ht : 0<t) (ht1 : t≤1) : cap t ∈ Icc (0:ℝ) 1 := by
  unfold cap
  have hd : 0<2-t := by linarith
  exact ⟨div_nonneg (by linarith) hd.le,(div_le_iff₀ hd).mpr (by linarith)⟩

theorem prob_monotone {t x y : ℝ} (ht : 0<t) (hx : 0≤x) (hxy : x≤y) :
    prob t x ≤ prob t y := by
  have h1 : 0<t+2*x := by linarith
  have h2 : 0<t+2*y := by linarith
  apply (div_le_div_iff₀ h1 h2).mpr
  nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hxy)]

theorem prior_strict {t x y : ℝ} (ht : 0<t) (hx : 0≤x) (hxy : x<y) :
    prior t x < prior t y := by
  have h1 : 0<t+2*x := by linarith
  have h2 : 0<t+2*y := by linarith
  have hy : 0≤y := by linarith
  have hfac : 0<t*t+t*(x+y)+2*x*y := by positivity
  apply (div_lt_div_iff₀ h1 h2).mpr
  nlinarith only [mul_pos (sub_pos.mpr hxy) hfac]

theorem prior_monotone {t x y : ℝ} (ht : 0<t) (hx : 0≤x) (hxy : x≤y) :
    prior t x ≤ prior t y := by
  rcases hxy.eq_or_lt with e|e; · rw [e]
  exact (prior_strict ht hx e).le

theorem edge_range {t : ℝ} (ht : 1/2≤t) (ht1 : t≤1) : edge t ∈ Icc (0:ℝ) (1-t) := by
  have h0 : 0≤1-t := by linarith
  have hs : Real.sqrt ((2-3*t)/2) ≤ 1-t := by
    apply (Real.sqrt_le_iff).2
    refine ⟨h0,?_⟩
    nlinarith only [mul_nonneg (show 0≤t by linarith) (show 0≤t-1/2 by linarith)]
  unfold edge
  exact ⟨by linarith, by linarith [Real.sqrt_nonneg ((2-3*t)/2)]⟩

theorem edge_when {t : ℝ} (ht : 2/3 ≤ t) : edge t = 1-t := by
  unfold edge
  rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
  ring

theorem inverse_prior {t q : ℝ} (ht : 0<t) (hq : 0≤q) :
    0 ≤ invPrior t q ∧ prior t (invPrior t q) = q := by
  have hr := Real.sqrt_nonneg (t^2+q^2)
  have hsq := Real.sq_sqrt (show 0≤t^2+q^2 by positivity)
  have hr' : t≤Real.sqrt (t^2+q^2) := by
    by_contra! hc
    nlinarith only [sq_nonneg q,hsq,mul_pos (sub_pos.mpr hc) (add_pos_of_pos_of_nonneg ht hr)]
  have hl : 0 ≤ invPrior t q := by unfold invPrior; linarith
  refine ⟨hl,?_⟩
  unfold prior
  apply (div_eq_iff (show t+2*invPrior t q ≠ 0 by positivity)).2
  unfold invPrior
  nlinarith only [hsq]

theorem inv_le_edge {t q : ℝ} (ht : 1/2<t) (ht1 : t≤1) (hq : 0≤q)
    (h : q ≤ prior t (edge t)) : invPrior t q ≤ edge t := by
  have ht' : 0<t := by linarith
  by_contra! hc
  have H := prior_strict ht' (edge_range ht.le ht1).1 hc
  rw [(inverse_prior ht' hq).2] at H
  linarith

theorem tan_range {t u : ℝ} (ht : 1/2≤t) (hu : 0≤u) :
    0 ≤ intercept t u ∧ 0≤slope t u ∧ intercept t u + slope t u ≤ 2 := by
  have ht' : 0<t := by linarith
  have hd : 0<tangDen t u := by unfold tangDen; positivity
  unfold intercept slope
  refine ⟨by positivity, by positivity, ?_⟩
  rw [←add_div]
  apply (div_le_iff₀ hd).mpr
  unfold tangDen
  nlinarith only [mul_nonneg ht'.le (show 0≤t-1/2 by linarith),mul_nonneg ht'.le hu,sq_nonneg u]

theorem mirror_major_end {t u : ℝ} (ht : 1/2<t) (ht1 : t≤1) (hu : 0≤u) (hue : u≤edge t) :
    cap t ≤ line (intercept t u) (slope t u) (1-cap t) := by
  have ht' : 0<t := by linarith
  have hd : 0 < (2-t)*tangDen t u := mul_pos (by linarith) (by unfold tangDen; positivity)
  have hslack := mirror_slack t u ht' ht1 hu
  have hs : (2-3*t)/2 ≤ (u-(1-t))^2 := by
    by_cases hz : 0 ≤ (2-3*t)/2
    · have hrs := Real.sq_sqrt hz
      have hr := Real.sqrt_nonneg ((2-3*t)/2)
      unfold edge at hue
      nlinarith only [hrs, mul_nonneg (show 0≤1-t-u-Real.sqrt ((2-3*t)/2) by linarith)
        (show 0≤1-t-u+Real.sqrt ((2-3*t)/2) by linarith)]
    · linarith [sq_nonneg (u-(1-t))]
  by_contra! hc
  have hn := mul_neg_of_pos_of_neg hd (sub_neg.mpr hc)
  rw [hslack] at hn
  nlinarith only [hn,mul_nonneg ht'.le (sub_nonneg.mpr hs)]

theorem mirror_contact {t : ℝ} (ht : 1/2<t) (ht1 : t≤2/3) :
    line (intercept t (edge t)) (slope t (edge t)) (1-cap t) = cap t := by
  have ht' : 0<t := by linarith
  have ht'' : t≤1 := by linarith
  have hu := (edge_range ht.le ht'').1
  have hd : 0 < (2-t)*tangDen t (edge t) := mul_pos (by linarith) (by unfold tangDen; positivity)
  have H := mirror_slack t (edge t) ht' ht'' hu
  have hsq := Real.sq_sqrt (show 0≤(2-3*t)/2 by linarith)
  have he : (edge t-(1-t))^2=(2-3*t)/2 := by unfold edge; nlinarith only [hsq]
  rw [he,sub_self,mul_zero] at H
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hd.ne')

theorem mirror_curve_major {t u x : ℝ} (ht : 1/2<t) (ht1 : t≤1) (hu : 0≤u) (hue : u≤edge t)
    (hx : x ∈ Icc (0:ℝ) (1-t)) :
    prob t x ≤ line (intercept t u) (slope t u) (1-prior t x) := by
  have M := end_eq_cap t
  have ht' : 0<t := by linarith
  have hp := prior_monotone ht' hx.1 hx.2
  have hd := prob_monotone ht' hx.1 hx.2
  rw [M.1] at hp; rw [M.2] at hd
  have h := mirror_major_end ht ht1 hu hue
  have hs := (tan_range ht.le hu).2.1
  unfold line at h ⊢
  nlinarith only [h,hd,mul_nonneg hs (sub_nonneg.mpr hp)]

theorem inter_regime {t q : ℝ} (_ht : 1/2<t) (_ht1 : t≤1)
    (ha : prior t (edge t) < q) (hb : q < min (cap t) (1-cap t)) :
    t ≤ 2/3 ∧ q < 1-cap t := by
  refine ⟨?_,lt_of_lt_of_le hb (min_le_right _ _)⟩
  by_contra! hn
  rw [edge_when hn.le,(end_eq_cap t).1] at ha
  linarith [min_le_left (cap t) (1-cap t)]

end
end FixedPrior
#print axioms FixedPrior.mirror_curve_major
