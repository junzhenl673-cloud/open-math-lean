import Atoms
import Envelope
namespace FixedPrior
open Set
noncomputable section

/-- Five genuine elementary outcomes, grouped into three possible forecast pairs. -/
def curveAtoms (t l : ℝ) : List Atom :=
  let h := t+l
  let w := prob t l
  [(w*h/2,1,l,h),(w*(1-h)/2,0,l,h),(w*h/2,1,h,l),
   (w*(1-h)/2,0,h,l),(1-w,0,l,l)]

theorem curve_attained {t l : ℝ} (ht : 0<t) (hl : l ∈ Icc (0:ℝ) (1-t)) :
    Ach t (prior t l) (prob t l) := by
  have tl0 : 0≤t+l := by linarith [hl.1]
  have tl1 : t+l≤1 := by linarith [hl.2]
  have l1 : l≤1 := by linarith [hl.2]
  have den : 0<t+2*l := by linarith [hl.1]
  have w0 : 0≤prob t l := div_nonneg (by linarith [hl.1]) den.le
  have w1 : prob t l ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
  have wE : 0≤prob t l*(t+l)/2 := by positivity
  have wN : 0≤prob t l*(1-(t+l))/2 := by
    exact div_nonneg (mul_nonneg w0 (sub_nonneg.mpr tl1)) (by norm_num)
  have V : ∀ a ∈ curveAtoms t l, good a := by
    intro a ha
    simp only [curveAtoms,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · exact ⟨wE,Or.inr rfl,⟨hl.1,l1⟩,⟨tl0,tl1⟩⟩
    · exact ⟨wN,Or.inl rfl,⟨hl.1,l1⟩,⟨tl0,tl1⟩⟩
    · exact ⟨wE,Or.inr rfl,⟨tl0,tl1⟩,⟨hl.1,l1⟩⟩
    · exact ⟨wN,Or.inl rfl,⟨tl0,tl1⟩,⟨hl.1,l1⟩⟩
    · exact ⟨sub_nonneg.mpr w1,Or.inl rfl,⟨hl.1,l1⟩,⟨hl.1,l1⟩⟩
  have norm : expect (curveAtoms t l) (fun _ => 1)=1 := by simp only [curveAtoms,expect]; ring
  have Cx : lawCal (curveAtoms t l) fx := by
    intro f
    simp only [curveAtoms,expect,fx,ev,prob]
    field_simp [den.ne']; ring
  have Cy : lawCal (curveAtoms t l) fy := by
    intro f
    simp only [curveAtoms,expect,fy,ev,prob]
    field_simp [den.ne']; ring
  refine ⟨⟨curveAtoms t l,V,norm,Cx,Cy⟩,?_,?_⟩
  · change expect (curveAtoms t l) ev=prior t l
    simp only [curveAtoms,expect,ev,prior,prob]
    ring
  · change expect (curveAtoms t l) _=prob t l
    have hlh : hit t l (t+l)=1 := by
      unfold hit; rw [show l-(t+l)=-t by ring,abs_neg,abs_of_nonneg ht.le,if_pos le_rfl]
    have hhl : hit t (t+l) l=1 := by
      unfold hit; rw [show t+l-l=t by ring,abs_of_nonneg ht.le,if_pos le_rfl]
    have hll : hit t l l=0 := by simp [hit,not_le.mpr ht]
    simp only [curveAtoms,expect,fx,fy,hlh,hhl,hll]
    ring

theorem zero_attained {t : ℝ} (ht : 0<t) (ht1 : t≤1) : Ach t 0 0 := by
  simpa [prior,prob] using curve_attained (t:=t) (l:=0) ht ⟨le_rfl,by linarith⟩

theorem half_anchor : Ach (1/2) (1/2) 1 := by
  let s : List Atom := [(1/2,0,0,1/2),(1/2,1,1,1/2)]
  have hV : ∀ a ∈ s, good a := by
    intro a ha; simp only [s,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> norm_num [good,ev,fx,fy,mem_Icc]
  have N : expect s (fun _ => 1)=1 := by norm_num [s,expect]
  have Cx : lawCal s fx := by intro f; rfl
  have Cy : lawCal s fy := by intro f; simp only [s,expect,ev,fy]; ring
  refine ⟨⟨s,hV,N,Cx,Cy⟩,?_,?_⟩
  · change expect s ev=1/2; norm_num [s,expect,ev]
  · change expect s _=1; norm_num [s,expect,fx,fy,hit]

theorem half_attained {q : ℝ} (h0 : 0≤q) (h1 : q≤1/2) : Ach (1/2) q (2*q) := by
  have A : Ach (1/2) 0 (line 0 2 0) := by simpa [line] using zero_attained (t:=1/2) (by norm_num) (by norm_num)
  have B : Ach (1/2) (1/2) (line 0 2 (1/2)) := by norm_num [line]; exact half_anchor
  simpa [line] using ach_between A B h0 h1

end
end FixedPrior
#print axioms FixedPrior.curve_attained
#print axioms FixedPrior.half_attained
