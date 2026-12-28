module

public import DirtyBH.ContinueTo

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

variable {N : ℕ}

/-- The first grid point on the controlled side of the tuning point. -/
theorem Series.land (s : Series D q i j k l) (h : Tolerances b p c K r w d η)
    (hJ : ∀ p q, 0 ≤ J p q) (hf : pencil (fun z => ham (v z) μ J) x)
    (hl : l₀ ≤ 0) (hw : -l₀ ≤ K*b) (he : f l₀ ≤ -b/2) (hb : 2*b ≤ f 0)
    (hp : ∀ z ∈ Icc l₀ 0, picture (D z) x y F q b (f z) δ p c)
    (hi : r*w ≤ Res.transfer D i j x 0) (hj : Res.transfer D i j x 0 ≤ r)
    (hn : K*b ≤ N*d) :
    ∃ z ∈ Icc l₀ 0, (∃ a : Fin (N+1), z = down d a) ∧
      splitting D j k z ∈ Icc r (r+2*d) ∧ h.m ≤ spacing D i j l z ∧
      Res.transfer D i j x z ≤ h.T ∧ η ≤ Res.transfer D i j x z * c := by
  obtain ⟨t,ht,hd,ha⟩ := s.continue_to h hJ hf hl hw he hb hp hi hj
  obtain ⟨a,ha',hu⟩ := round_down h.width ht.2.le (show -t ≤ (N:ℝ)*d by
    linarith only [ht.1,hw,hn])
  have hh := (s.lip hf ha'.1).trans (show splitting D j k t + 2*(down d a-t) ≤ r+2*d
    by linarith only [hd,hu])
  obtain ⟨h₀,h₁⟩ := ha _ ha'
  exact ⟨_,⟨ht.1.trans ha'.1,ha'.2⟩,⟨a,rfl⟩,⟨h₀.1,hh⟩,h₀.2.1,h₀.2.2.2,
    h.result hi (abs_nonneg _) hh h₁.1⟩

theorem Series.sample (s : Series D q i j k l) (h : Tolerances b p c K r w d η)
    (hp : picture (D z) x y F q b a δ p c)
    (hΔ : splitting D j k z ∈ Icc r (r+2*d)) (hv : h.m ≤ spacing D i j l z)
    (hn : 3*b ≤ N*d) :
    Cross ((D z).move (level D j z - level D i z)) (i z) (j z) ∧
    ∃ a : Fin (N+1), |up (2*b) d a| ≤ 3*b ∧ uniqueLow ((D z).move (up (2*b) d a)) (j z) := by
  have hu := hp.range (s.zero z) (s.one z).toFirst
  have hh := h.positive.trans_le hΔ.1
  have hn' : level D j z-level D i z+2*b ≤ (N:ℝ)*d := by
    unfold level
    linarith only [hu.2,h.pos,hn]
  obtain ⟨a,ha,hb⟩ := round_up (C := 2*b) h.width (show -(2*b) ≤ level D j z-level D i z by
    unfold level; linarith only [hu.1]) hn'
  have hβ : |level D j z-level D i z| ≤ 3*b ∧ |up (2*b) d a| ≤ 3*b := by
    rw [abs_le,abs_le]
    unfold level at ha hb ⊢
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hu.1,hu.2,ha,hb,h.pos,h.fine,h.small]
  exact ⟨s.cross h.pos (hp.gap (s.zero z)) hh (h.width.trans (h.fine.trans_le hv))
    (hp.full (s.zero z) hβ.1),a,hβ.2,s.low hh ha
      (by linarith only [hb,h.fine,hv]) (hp.full (s.zero z) hβ.2)⟩

end DirtyBH.Res
