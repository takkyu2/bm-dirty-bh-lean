module

public import DirtyBH.SeriesPoint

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
    {q z b g a d K L ε c m r u : ℝ} {x : I}

variable {α T M L₀ R : ℝ}

/-- A pair of adjacent charge minima can be tuned until the actual splitting
equals r. Estimates on the projected states are required only while the
transfer and margin stay inside the continuation region. -/
theorem Series.tune (s : Series D q i j k l)
    (hJ : ∀ p q, 0 ≤ J p q) (hf : pencil (fun z => ham (v z) μ J) x)
    (hb : r ≤ b) (hr : 0 < r) (hg : b < g) (hL : 0 ≤ L) (ha : 0 ≤ a) (ha' : 2*a ≤ 1)
    (he : 0 ≤ ε) (hc : 0 < c) (hε : 3*a ≤ ε*c)
    (hT : T^2 ≤ c) (hα : 0 < α) (hl : 3 * Real.exp (-L) ≤ a*α)
    (hm : 0 < m) (hu : 0 ≤ u) (hu' : Real.exp (-u) ≤ c) (hu₀ : 2*u*m ≤ r)
    (hM : 2/b*(R-L₀) + ε*(Real.log b-Real.log r) ≤ M)
    (h₁ : α*b < Res.transfer D i j x R * b / Real.exp M)
    (h₂ : Res.transfer D i j x R * b * Real.exp M < T*r)
    (hLR : L₀ ≤ R) (hR : b ≤ splitting D j k R)
    (hinit : safe (splitting D j k) (Res.transfer D i j x) (spacing D i j l) r m α T R)
    (hend : ¬safe (splitting D j k) (Res.transfer D i j x) (spacing D i j l) r m α T L₀)
    (h₀ : ∀ z ∈ Icc L₀ R, stays (D z) (i z) b)
    (hw : ∀ z ∈ Icc L₀ R,
      closedSafe (splitting D j k) (Res.transfer D i j x) (spacing D i j l) r m α T z →
      restrictedMin ((D z).move (level D j z - level D i z)) q ∧
      6*L*(density (D z) x (i z)+density (D z) x (j z)) ≤ a ∧
      (b < splitting D j k z → m < spacing D i j l z) ∧
      (splitting D j k z ≤ b → Second (D z) (j z) (k z) g ∧
        10*c ≤ source (D z) x (j z) (l z)^2 ∧
        c ≤ density (D z) x (k z)-density (D z) x (j z) ∧
        |density (D z) x (k z)-density (D z) x (j z)-source (D z) x (i z) (k z)^2| ≤ a)) :
    ∃ z ∈ Ico L₀ R, splitting D j k z = r ∧ ∀ t ∈ Icc z R,
      closedSafe (splitting D j k) (Res.transfer D i j x) (spacing D i j l) r m α T t ∧
      productBand (splitting D j k) (Res.transfer D i j x) b R M t := by
  have hp := hr.trans_le hb
  refine Res.tune hLR hend hinit (s.delta hf) (s.space hf)
    (fun z hz hd => s.transfer hf (h₀ z hz) hp (hr.trans_le hd)) hR hb hr he
    (by positivity) hα hM h₁ h₂ ?_ ?_
  · intro z hz hs
    obtain ⟨h₃,h₄,_,h₅⟩ := hw z hz hs.le
    have hx := hr.trans hs.1
    have h := s.cross hp (h₀ z hz) hx (hm.trans hs.2.1) h₃
    exact s.track h hJ hf hp (h₀ z hz) hx (hα.trans hs.2.2.1)
      (fun hd => ⟨(h₅ hd).1,(h₅ hd).2.2⟩) hg hL ha ha' he hc hε
      (hl.trans (mul_le_mul_of_nonneg_left hs.2.2.1.le ha)) h₄
  · intro z hz hs
    obtain ⟨h₃,_,h₄,h₅⟩ := hw z hz hs
    have h := s.cross hp (h₀ z hz) (hr.trans_le hs.1) (hm.trans_le hs.2.1) h₃
    exact s.reserve h hJ hc hu hu' hs.1
      ((pow_le_pow_left₀ (abs_nonneg _) hs.2.2.2 2).trans hT) hu₀ hg.le
      (fun hd => ⟨(h₅ hd).1,(h₅ hd).2.1⟩) h₄

end DirtyBH.Res
