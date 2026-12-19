import Bridge
namespace FixedPrior
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal
noncomputable section

abbrev Obs := ℝ × ℝ × ℝ
abbrev Atom := ℝ × Obs
abbrev ev (o : Obs) : ℝ := o.1
abbrev fx (o : Obs) : ℝ := o.2.1
abbrev fy (o : Obs) : ℝ := o.2.2

def expect : List Atom → (Obs → ℝ) → ℝ
  | [], _ => 0
  | (w,o)::s, f => w*f o+expect s f

def atomsMeasure : List Atom → Measure Obs
  | [] => 0
  | (w,o)::s => ENNReal.ofReal w • Measure.dirac o + atomsMeasure s

def good (a : Atom) : Prop := 0 ≤ a.1 ∧ (ev a.2 = 0 ∨ ev a.2 = 1) ∧
    fx a.2 ∈ Icc (0:ℝ) 1 ∧ fy a.2 ∈ Icc (0:ℝ) 1

def lawCal (s : List Atom) (X : Obs → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, expect s (fun o => f (X o)*ev o) = expect s (fun o => f (X o)*X o)

structure AtomicLaw where
  atoms : List Atom
  valid : ∀ a ∈ atoms, good a
  normalized : expect atoms (fun _ => 1) = 1
  calx : lawCal atoms fx
  caly : lawCal atoms fy

def Ach (t p d : ℝ) : Prop :=
  ∃ W : AtomicLaw, expect W.atoms ev = p ∧ expect W.atoms (fun o => hit t (fx o) (fy o)) = d

theorem atoms_int (s : List Atom) (f : Obs → ℝ) : Integrable f (atomsMeasure s) := by
  induction s with
  | nil => simp [atomsMeasure]
  | cons a s ih =>
    exact ((integrable_dirac (a:=a.2) (f:=f) (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

theorem integral_expect (s : List Atom) (valid : ∀ a ∈ s, 0 ≤ a.1) (f : Obs → ℝ) :
    ∫ o, f o ∂atomsMeasure s = expect s f := by
  induction s with
  | nil => simp [atomsMeasure,expect]
  | cons a s ih =>
    rcases a with ⟨w,o⟩
    have hw := valid (w,o) (by simp)
    have iD := (integrable_dirac (a:=o) (f:=f) (by simp)).smul_measure (c:=ENNReal.ofReal w) ENNReal.ofReal_ne_top
    simp only [atomsMeasure,expect,integral_add_measure iD (atoms_int s f),
      integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hw,smul_eq_mul,ih (fun a ha => valid a (by simp [ha]))]

theorem atoms_ae {P : Obs → Prop} (s : List Atom) (h : ∀ a ∈ s, P a.2) : ∀ᵐ o ∂atomsMeasure s, P o := by
  induction s with
  | nil => simp [atomsMeasure]
  | cons a s ih =>
    apply ae_add_measure_iff.mpr
    refine ⟨Measure.ae_smul_measure ?_ _,ih (fun a ha => h _ (List.mem_cons_of_mem _ ha))⟩
    simpa using h a (by simp)

theorem AtomicLaw.probability (W : AtomicLaw) : IsProbabilityMeasure (atomsMeasure W.atoms) := by
  have h := (integral_expect W.atoms (fun a ha => (W.valid _ ha).1) (fun _ => 1)).trans W.normalized
  rw [integral_const,smul_eq_mul,mul_one] at h
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp h

theorem AtomicLaw.forecasts (W : AtomicLaw) : Forecasts (atomsMeasure W.atoms) ev fx fy := by
  have nonneg := fun a ha => (W.valid a ha).1
  have K (X : Obs → ℝ) (C : lawCal W.atoms X) : Calibrated (atomsMeasure W.atoms) ev X := by
    intro f _ _
    simpa only [integral_expect W.atoms nonneg] using C f
  exact ⟨measurable_fst,atoms_ae _ (fun a ha => (W.valid _ ha).2.1),measurable_fst.comp measurable_snd,
    measurable_snd.comp measurable_snd,atoms_ae _ (fun a ha => (W.valid _ ha).2.2.1),
    atoms_ae _ (fun a ha => (W.valid _ ha).2.2.2),K _ W.calx,K _ W.caly⟩

theorem expect_append (s r : List Atom) (f : Obs → ℝ) :
    expect (s++r) f = expect s f + expect r f := by
  induction s with
  | nil => simp [expect]
  | cons a s ih => simp only [List.cons_append,expect,ih]; ring

def scaleAtoms (k : ℝ) (s : List Atom) : List Atom := s.map (fun a => (k*a.1,a.2))

theorem expect_scale (k : ℝ) (s : List Atom) (f : Obs → ℝ) :
    expect (scaleAtoms k s) f = k * expect s f := by
  induction s with
  | nil => simp [scaleAtoms,expect]
  | cons a s ih =>
    change (k*a.1)*f a.2+expect (scaleAtoms k s) f=k*(a.1*f a.2+expect s f)
    rw [ih]; ring

theorem valid_scale {s : List Atom} (hv : ∀ a ∈ s, good a) {k : ℝ} (hk : 0≤k) :
    ∀ a ∈ scaleAtoms k s, good a := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact ⟨mul_nonneg hk (hv _ hb).1,(hv _ hb).2⟩

theorem ach_mix {t p v p' v' k : ℝ} (A : Ach t p v) (B : Ach t p' v')
    (hk : k ∈ Icc (0:ℝ) 1) : Ach t ((1-k)*p+k*p') ((1-k)*v+k*v') := by
  obtain ⟨a,ap,av⟩ := A; obtain ⟨b,bp,bv⟩ := B
  let s := scaleAtoms (1-k) a.atoms ++ scaleAtoms k b.atoms
  have eq (f : Obs → ℝ) : expect s f = (1-k)*expect a.atoms f + k*expect b.atoms f := by
    simp only [s,expect_append,expect_scale]
  have vld : ∀ c ∈ s, good c := by
    intro c hc
    rcases List.mem_append.mp hc with hx|hx
    · exact valid_scale a.valid (sub_nonneg.mpr hk.2) _ hx
    · exact valid_scale b.valid hk.1 _ hx
  have C (X : Obs → ℝ) (ax : lawCal a.atoms X) (bx : lawCal b.atoms X) : lawCal s X := by
    intro f; simp only [eq,ax f,bx f]
  refine ⟨⟨s,vld,by rw [eq,a.normalized,b.normalized]; ring,C _ a.calx b.calx,C _ a.caly b.caly⟩,?_,?_⟩
  · change expect s ev = _; rw [eq,ap,bp]
  · change expect s _ = _; rw [eq,av,bv]

theorem ach_between {t a c p q r : ℝ} (A : Ach t p (line a c p)) (B : Ach t r (line a c r))
    (hpq : p≤q) (hqr : q≤r) : Ach t q (line a c q) := by
  by_cases h : p = r
  · have he : q=p := by linarith
    rwa [he]
  have hr : 0<r-p := sub_pos.mpr (lt_of_le_of_ne (hpq.trans hqr) h)
  let k := (q-p)/(r-p)
  have hk : k ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hpq) hr.le,
    (div_le_iff₀ hr).mpr (by linarith)⟩
  have z := ach_mix A B hk
  have fz : (1-k)*p+k*r=q := by unfold k; field_simp; linarith
  have rz : (1-k)*line a c p+k*line a c r = line a c q := by
    unfold line; rw [←fz]; ring
  rwa [fz,rz] at z

def flipObs (o : Obs) : Obs := (1-ev o,1-fx o,1-fy o)
def flipAtoms (s : List Atom) := s.map (fun a => (a.1,flipObs a.2))

theorem expect_flip (s : List Atom) (f : Obs → ℝ) :
    expect (flipAtoms s) f = expect s (fun o => f (flipObs o)) := by
  induction s with
  | nil => rfl
  | cons a s ih => change _ + expect (flipAtoms s) _ = _ + expect s _; rw [ih]

theorem expect_sub (s : List Atom) (f g : Obs → ℝ) :
    expect s (fun o => f o-g o) = expect s f-expect s g := by
  induction s with
  | nil => simp [expect]
  | cons a s ih => simp only [expect,ih]; ring

theorem ach_reflect {t p v : ℝ} (A : Ach t p v) : Ach t (1-p) v := by
  obtain ⟨a,ap,av⟩ := A
  have flipMem (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) : 1-x ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [h.2],by linarith [h.1]⟩
  have val : ∀ b ∈ flipAtoms a.atoms, good b := by
    intro b hb
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    have h := a.valid _ hd
    refine ⟨h.1,?_,flipMem _ h.2.2.1,flipMem _ h.2.2.2⟩
    rcases h.2.1 with h|h <;> simp [flipObs,h]
  have C (X : Obs → ℝ) (hX : ∀ o, X (flipObs o) = 1-X o) (hx : lawCal a.atoms X) :
      lawCal (flipAtoms a.atoms) X := by
    intro g
    simp only [expect_flip,hX,show ∀ o, ev (flipObs o)=1-ev o from fun _ => rfl,mul_sub,mul_one,
      expect_sub,hx (fun x => g (1-x))]
  refine ⟨⟨flipAtoms a.atoms,val,by simpa only [expect_flip] using a.normalized,
    C fx (fun _ => rfl) a.calx,C fy (fun _ => rfl) a.caly⟩,?_,?_⟩
  · change expect (flipAtoms a.atoms) ev=_
    rw [expect_flip]
    change expect a.atoms (fun o => (fun _ => (1:ℝ)) o - ev o) = _
    rw [expect_sub,a.normalized,ap]
  · change expect (flipAtoms a.atoms) _ = _
    rw [expect_flip]
    simpa only [flipObs,fx,fy,hit_reflect] using av

end
end FixedPrior
#print axioms FixedPrior.AtomicLaw.forecasts
#print axioms FixedPrior.ach_between
