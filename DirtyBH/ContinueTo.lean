module

public import DirtyBH.Tolerances

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Set
variable {v : ℝ → I → ℝ} {D : ∀ z, Basis (ham (v z) μ J)} {i j k l : ℝ → Conf I}
    {x y : I} {F : Vec I} {f : ℝ → ℝ} {δ p q b c T ζ ε K r α m M a L e u w d z l₀ : ℝ}

theorem Series.continue_to (s : Series D q i j k l) (h : Tolerances b p c K r w d η)
    (hJ : ∀ p q, 0 ≤ J p q) (hf : pencil (fun z => ham (v z) μ J) x)
    (hl : l₀ ≤ 0) (hw : -l₀ ≤ K*b) (he : f l₀ ≤ -b/2) (hb : 2*b ≤ f 0)
    (hp : ∀ z ∈ Icc l₀ 0, picture (D z) x y F q b (f z) δ p c)
    (hi : r*w ≤ Res.transfer D i j x 0) (hj : Res.transfer D i j x 0 ≤ r) :
    ∃ z ∈ Ico l₀ 0, splitting D j k z = r ∧ ∀ t ∈ Icc z 0,
      closedSafe (splitting D j k) (Res.transfer D i j x) (spacing D i j l) r h.m h.α h.T t ∧
      productBand (splitting D j k) (Res.transfer D i j x) b 0 h.M t := by
  obtain ⟨ha,ht,h₁,h₂⟩ := h.init hi hj
  have h₀ := hp 0 ⟨hl,le_rfl⟩
  have hΔ : b < splitting D j k 0 := h₀.far (s.one 0) hb
  have hV : b/2 < spacing D i j l 0 := h₀.margin (s.zero 0) (s.one 0) (s.two 0) hΔ
  have hm : 0 < h.m := h.width.trans h.fine
  have hM : 2/b*(0-l₀)+h.e*(Real.log b-Real.log r) ≤ h.M := by
    refine le_trans (add_le_add_left ?_ _) h.total
    rw [div_mul_eq_mul_div,div_le_iff₀ h.pos]
    linarith only [hw]
  refine s.tune (g := 4*b) hJ hf h.lower h.positive (by linarith only [h.pos])
    h.time h.absErr h.half h.relative h.prec.pos h.shift h.prec.toll h.floor h.tail
    hm h.reserve h.loss h.margin hM h₁ h₂ hl hΔ.le
    ⟨h.lower.trans_lt hΔ,h.small.trans_lt hV,ha,ht⟩ ?_ ?_ ?_
  · intro hs
    exact (hs.2.2.2.not_ge ((hp _ ⟨le_rfl,hl⟩).end h.prec (s.zero l₀) (s.one l₀).toFirst he).le)
  · exact fun z hz => (hp z hz).gap (s.zero z)
  intro z hz hs
  have hh := hp z hz
  have hβ := hh.range (s.zero z) (s.one z).toFirst
  have hu := hh.scarce h.prec (s.zero z) (s.one z).toFirst hs.2.2.2
  refine ⟨hh.full (s.zero z) ?_,?_,fun hd =>
    h.small.trans_lt (hh.margin (s.zero z) (s.one z) (s.two z) hd),?_⟩
  · unfold level
    rw [abs_le]
    constructor <;> linarith only [hβ.1,hβ.2,h.pos]
  · exact (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) h.time)).trans h.contact
  intro hd
  obtain ⟨h'₁,h'₂,h'₃,h'₄,-⟩ := hh.near h.prec (s.zero z) (s.one z) (s.two z)
    hs.2.2.2 (h.positive.trans_le hs.1) hd
  exact ⟨h'₁,h'₂,h'₃,h'₄.trans h.transfer⟩

end DirtyBH.Res
