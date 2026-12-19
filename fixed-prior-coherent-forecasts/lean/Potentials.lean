import FixedPrior
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace FixedPrior
open Set
noncomputable section

def high0 (a c y : ℝ) : ℝ :=
  if 2*(1-y) ≤ line a c y then 1 else line a c y/(2*(1-y))
def high1 (a c y : ℝ) : ℝ :=
  if 2*(1-y) ≤ line a c y then (line a c y/2 - (1-y))/y else 0

def weight (high : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if t≤x then high x else if x≤1-t then 1-high (x+t) else 0

theorem high01_mem {a c y : ℝ} (ha : 0≤a) (hc : 0≤c)
    (hac : a+c≤2) (hy : 0<y) (hy' : y≤1) :
    high0 a c y ∈ Icc (0:ℝ) 1 ∧ high1 a c y ∈ Icc (0:ℝ) 1 := by
  have h0 : 0≤line a c y := by unfold line; positivity
  have h2 : line a c y ≤ 2 := by unfold line; nlinarith [mul_nonneg hc (sub_nonneg.mpr hy')]
  by_cases h : 2*(1-y) ≤ line a c y
  · simp only [high0,high1,if_pos h,mem_Icc]
    constructor
    · norm_num
    · constructor
      · apply div_nonneg _ hy.le; linarith
      · apply (div_le_iff₀ hy).mpr; linarith
  · have hd : 0<2*(1-y) := by linarith
    simp only [high0,high1,if_neg h,mem_Icc]
    constructor
    · exact ⟨div_nonneg h0 hd.le,(div_le_iff₀ hd).mpr (by linarith)⟩
    · norm_num

theorem convexBudget_hi {a c y : ℝ} (hy : 0<y) (_hmax : y≤1)
    (ha : 0≤a) (hc : 0≤c) :
    (1-y)*high0 a c y + y*high1 a c y ≤ line a c y/2 := by
  by_cases h : 2*(1-y) ≤ line a c y
  · simp only [high0,high1,if_pos h]
    field_simp; linarith
  · have h0 : 0≤line a c y := by unfold line; positivity
    have hneq : 1-y ≠ 0 := by linarith
    simp only [high0,high1,if_neg h, mul_zero,add_zero]
    rw [show (1-y)*(line a c y/(2*(1-y)))=line a c y/2 by field_simp [hneq]]

theorem high01_mono {a c x y : ℝ} (ha : 0≤a) (hc : 0≤c)
    (hac : a+c≤2) (hx : 0<x) (hxy : x≤y) (hy : y≤1) :
    high0 a c x ≤ high0 a c y ∧ high1 a c x ≤ high1 a c y := by
  have hy0 := hx.trans_le hxy
  have hx1 := hxy.trans hy
  have hline : line a c x ≤ line a c y := by unfold line; linarith [mul_le_mul_of_nonneg_left hxy hc]
  by_cases h : 2*(1-x) ≤ line a c x
  · have h' : 2*(1-y) ≤ line a c y := by linarith
    simp only [high0,high1,if_pos h,if_pos h', le_refl, true_and]
    apply (div_le_div_iff₀ hx hy0).mpr
    unfold line
    nlinarith [mul_nonneg (by linarith : 0≤2-a) (sub_nonneg.mpr hxy)]
  · by_cases h' : 2*(1-y) ≤ line a c y
    · have H := high01_mem ha hc hac hx hx1
      have H' := high01_mem ha hc hac hy0 hy
      exact ⟨(by simpa [high0,h'] using H.1.2),(by simpa [high1,h] using H'.2.1)⟩
    · have Hx : 0≤line a c x := by unfold line; positivity
      have Hy : 0≤line a c y := by unfold line; positivity
      have hd : 0<2*(1-x) := by linarith
      have hd' : 0<2*(1-y) := by linarith
      simp only [high0,high1,if_neg h,if_neg h',le_refl,and_true]
      apply (div_le_div_iff₀ hd hd').mpr
      unfold line
      nlinarith [mul_nonneg (add_nonneg ha hc) (sub_nonneg.mpr hxy)]

theorem convexBudget_low {t a c x : ℝ} (ht : 0<t) (hx : 0≤x) (hx' : x≤1-t)
    (ha : 0≤a) (hc : 0≤c)
    (maj : prob t x ≤ line a c (prior t x))
    (ref : prob t (1-t-x) ≤ line a c (1-prior t (1-t-x))) :
    (1-x)*(1-high0 a c (x+t)) + x*(1-high1 a c (x+t)) ≤ line a c x/2 := by
  have hy : 0<x+t := by linarith
  have h0 : 0 ≤ line a c (x+t) := by unfold line; positivity
  by_cases h : 2*(1-(x+t)) ≤ line a c (x+t)
  · simp only [high0,high1,if_pos h,sub_self,mul_zero,zero_add]
    have hz : 0≤ (t+2*x)*(line a c (prior t x) - prob t x) := mul_nonneg (by linarith) (sub_nonneg.mpr maj)
    rw [high_full_identity a c t x ht hx] at hz
    rw [add_comm t x] at hz
    apply (mul_le_mul_iff_of_pos_right hy).mp
    field_simp
    linarith
  · have hd : 0<2*(1-(x+t)) := by linarith
    simp only [high0,high1,if_neg h,sub_zero,mul_one]
    have hz : 0≤(t+2*(1-t-x))*(line a c (1-prior t (1-t-x)) - prob t (1-t-x)) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr ref)
    rw [high_not_full_identity a c t x ht hx'] at hz
    rw [add_comm t x] at hz
    apply (mul_le_mul_iff_of_pos_right hd).mp
    calc
      _ = (1-x)*(2*(1-(x+t))-line a c (x+t)) + x*(2*(1-(x+t))) := by field_simp [show (1-(x+t)) ≠ 0 by linarith]
      _ ≤ _ := by nlinarith only [hz]


theorem mem_weight {f : ℝ → ℝ} {t x : ℝ} (_ht : 1/2<t)
    (h : ∀ y ∈ Icc t 1, f y ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    weight f t x ∈ Icc (0:ℝ) 1 := by
  rcases hx with ⟨hx0,hx1⟩
  unfold weight
  split_ifs with h1 h2
  · exact h x ⟨h1,hx1⟩
  · have hh := h (x+t) ⟨by linarith,by linarith⟩
    exact ⟨by linarith [hh.2],by linarith [hh.1]⟩
  · constructor <;> norm_num

theorem coverage_ordered {f : ℝ → ℝ} {t x y : ℝ} (ht : 1/2<t)
    (hm : MonotoneOn f (Icc t 1))
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hsep : t ≤ y-x) :
    1 ≤ weight f t x + weight f t y := by
  rcases hx with ⟨hx0,hx1⟩; rcases hy with ⟨hy0,hy1⟩
  have xL : x ≤ 1-t := by linarith
  have xN : ¬ t ≤ x := by linarith
  have yH : t ≤ y := by linarith
  have hxy := hm (a:=x+t) (b:=y) ⟨by linarith,by linarith⟩ ⟨yH,hy1⟩ (by linarith)
  simp only [weight,if_neg xN,if_pos xL,if_pos yH]
  linarith

theorem coverage {f : ℝ → ℝ} {t x y : ℝ} (ht : 1/2<t)
    (hm : MonotoneOn f (Icc t 1))
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hsep : t ≤ |x-y|) : 1 ≤ weight f t x + weight f t y := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hsep
    apply coverage_ordered ht hm hx hy; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hsep
    rw [add_comm]; exact coverage_ordered ht hm hy hx hsep

theorem allBudget {a c t : ℝ} (ht : 1/2<t) (ha : 0≤a) (hc : 0≤c)
    (maj : ∀ l ∈ Icc (0:ℝ) (1-t), prob t l ≤ line a c (prior t l))
    (ref : ∀ l ∈ Icc (0:ℝ) (1-t), prob t l ≤ line a c (1-prior t l))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (1-x)*weight (high0 a c) t x + x*weight (high1 a c) t x ≤ line a c x/2 := by
  rcases hx with ⟨hx0,hx1⟩
  have ht0 : 0<t := by linarith
  unfold weight
  split_ifs with h1 h2
  · exact convexBudget_hi (ht0.trans_le h1) hx1 ha hc
  · exact convexBudget_low ht0 hx0 h2 ha hc (maj x ⟨hx0,h2⟩)
      (ref (1-t-x) ⟨by linarith,by linarith⟩)
  · simp only [mul_zero,zero_add]
    unfold line; positivity

theorem measurableHigh0 (a c : ℝ) : Measurable (high0 a c) := by
  unfold high0 line
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const (by fun_prop)

theorem measurableHigh1 (a c : ℝ) : Measurable (high1 a c) := by
  unfold high1 line
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

theorem measurableWeight {f : ℝ → ℝ} (t : ℝ) (hf : Measurable f) :
    Measurable (weight f t) := by
  unfold weight
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) hf
    (Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) measurable_const)

end
end FixedPrior
