import Bridge
namespace FixedPrior
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal
noncomputable section

def half0 (x : ℝ) : ℝ := if 1/2 ≤ x then 1 else 0
def half1 (x : ℝ) : ℝ := if x < 1/2 ∨ x = 1 then 1 else 0

theorem half_cert {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E X Y : Ω → ℝ} (h : Forecasts μ E X Y) :
    (∫ ω, hit (1/2) (X ω) (Y ω) ∂μ) ≤ 2*(∫ ω, E ω ∂μ) := by
  have mf : Measurable half0 := Measurable.ite
    (measurableSet_le (measurable_const (a:=(1/2:ℝ))) measurable_id) measurable_const measurable_const
  have mg : Measurable half1 := Measurable.ite
    ((measurableSet_lt measurable_id (measurable_const (a:=(1/2:ℝ)))).union
      (measurableSet_eq_fun measurable_id (measurable_const (a:=(1:ℝ))))) measurable_const measurable_const
  have bf : boundedPair half0 := by intro x _; unfold half0; split_ifs <;> constructor <;> norm_num
  have bg : boundedPair half1 := by intro x _; unfold half1; split_ifs <;> constructor <;> norm_num
  have cf (x : ℝ) (_hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (_hy : y ∈ Icc (0:ℝ) 1)
      (hs : (1:ℝ)/2 ≤ |x-y|) : 1 ≤ half0 x + half0 y := by
    rcases _hx with ⟨hx0,hx1⟩; rcases _hy with ⟨hy0,hy1⟩
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hs; unfold half0; split_ifs <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs; unfold half0; split_ifs <;> linarith
  have cg (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1)
      (hs : (1:ℝ)/2 ≤ |x-y|) : 1 ≤ half1 x + half1 y := by
    rcases hx with ⟨hx0,hx1⟩; rcases hy with ⟨hy0,hy1⟩
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hs; unfold half1
      split_ifs <;> try norm_num
      push Not at *; grind
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs; unfold half1
      split_ifs <;> try norm_num
      push Not at *; grind
  have bud (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : cost half0 half1 x x ≤ line 0 2 x/2 := by
    unfold cost half0 half1 line
    split_ifs with h h' h'
    · rcases h' with h'|h' <;> linarith
    · linarith
    · linarith
    · linarith [hx.1]
  simpa [line] using certificate h mf bf mg bg cf cg bud

theorem mean_reflect {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Ω → ℝ} (he : Integrable E μ) : (∫ ω, 1-E ω ∂μ) = 1-∫ ω, E ω ∂μ := by
  rw [integral_sub (integrable_const (1:ℝ)) he]
  simp

end
end FixedPrior
#print axioms FixedPrior.half_cert
