module

public import DirtyBH.ThreeSectors

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : ℝ → I → ℝ} {D : ∀ z, Basis (ham (v z) μ J)} {i j k l : ℝ → Conf I}
    {q z b g a d K L ε c m r u : ℝ} {x : I}

theorem Series.cross (s : Series D q i j k l) (hb : 0 < b) (hi : stays (D z) (i z) b)
    (hΔ : 0 < splitting D j k z) (hw : 0 < spacing D i j l z)
    (hr : restrictedMin ((D z).move (level D j z - level D i z)) q) :
    Cross ((D z).move (level D j z - level D i z)) (i z) (j z) :=
  hard_cross (s.zero z) (s.one z).toFirst (s.two z) hi (s.one z).stays hb hΔ hw rfl hr

theorem Series.low (s : Series D q i j k l) (hΔ : 0 < splitting D j k z)
    (hu : level D j z - level D i z < u)
    (hu' : u < level D j z - level D i z + spacing D i j l z)
    (hr : restrictedMin ((D z).move u) q) : uniqueLow ((D z).move u) (j z) := by
  refine hard_low (s.zero z) (s.one z).toFirst (s.two z) (s.one z).stays hΔ hu ?_ hr
  unfold spacing level at hu'
  linarith only [hu']

theorem Series.reserve (s : Series D q i j k l)
    (h : Cross ((D z).move (level D j z - level D i z)) (i z) (j z))
    (hJ : ∀ p q, 0 ≤ J p q) (ha : 0 < a) (hu : 0 ≤ u) (he : Real.exp (-u) ≤ a)
    (hΔ : r ≤ splitting D j k z) (h₁ : Res.transfer D i j x z^2 ≤ a)
    (h₀ : 2*u*m ≤ r) (hg : b ≤ g)
    (h₂ : splitting D j k z ≤ b → Second (D z) (j z) (k z) g ∧
      10*a ≤ source (D z) x (j z) (l z)^2)
    (h₃ : b < splitting D j k z → m < spacing D i j l z) :
    m < spacing D i j l z := by
  rcases le_or_gt (splitting D j k z) b with hd|hd
  · obtain ⟨hk,hk'⟩ := h₂ hd
    unfold Res.transfer at h₁
    rw [sq_abs] at h₁
    let δ := level D j z - level D i z
    have h₄ := moved_diff hk.sector δ
    have h₅ : ((D z).move δ).e (l z) - ((D z).move δ).e (i z) = spacing D i j l z := by
      simp only [Basis.move,δ,spacing,level,(s.zero z).sector,(s.two z).sector]; ring
    have hh := h.reserve (moved_second hk δ) hJ ha hu he
      (h₄.le.trans (hd.trans hg)) (x := x) (l := l z) h₁ hk'
    rw [h₄,h₅] at hh
    exact lt_of_mul_lt_mul_left (h₀.trans_lt (hΔ.trans_lt hh)) (by positivity)
  · exact h₃ hd

theorem Series.track (s : Series D q i j k l)
    (h : Cross ((D z).move (level D j z - level D i z)) (i z) (j z))
    (hJ : ∀ p q, 0 ≤ J p q) (hf : pencil (fun z => ham (v z) μ J) x)
    (hb : 0 < b) (h₀ : stays (D z) (i z) b)
    (h₂ : 0 < splitting D j k z) (hs : 0 < Res.transfer D i j x z)
    (h₃ : splitting D j k z ≤ b → Second (D z) (j z) (k z) g ∧
      c ≤ density (D z) x (k z)-density (D z) x (j z) ∧
      |density (D z) x (k z)-density (D z) x (j z)-source (D z) x (i z) (k z)^2| ≤ a)
    (hg : b < g) (hL : 0 ≤ L) (ha : 0 ≤ a) (ha' : 2*a ≤ 1)
    (he : 0 ≤ ε) (hc : 0 < c) (hε : 3*a ≤ ε*c)
    (hl : 3 * Real.exp (-L) ≤ a*Res.transfer D i j x z)
    (hm : 6*L*(density (D z) x (i z)+density (D z) x (j z)) ≤ a) :
    tracks (splitting D j k) (fun t => Real.log (Res.transfer D i j x t)) b (2/b) ε z := by
  apply track_point hJ (hf.atPoint z) (hf.first_branch s.zero h₀ hb)
    (hf.first_branch (fun z => (s.one z).toFirst) (s.one z).stays h₂)
    (abs_pos.mp hs) h hb h₀ (s.one z).stays h₂ _ (hb.trans hg) le_rfl _
    hL ha ha' he hc hε hl hm
  · intro hz
    have hq := h₃ hz
    exact ⟨hf.next_branch s.one hq.1 (hz.trans_lt hg),hq⟩
  · exact (one_div_le_one_div_of_le hb hg.le).trans (by gcongr; norm_num)

end DirtyBH.Res
