module

public import DirtyBH.LogSource

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : ℝ → I → ℝ} {D : ∀ z, Basis (ham (v z) μ J)} {u d L g a : ℝ}
    {x : I} {i j k : ℝ → Conf I}

def logAmp (D : ∀ z, Basis (ham (v z) μ J)) (i j : ℝ → Conf I) (x : I) :=
  fun z => Real.log (source (D z) x (i z) (j z))

def err (B : Basis H) (x : I) (i j : Conf I) (d L : ℝ) :=
  let ρ := source B x i j
  let m := density B x i + density B x j
  L*(3*(m+ρ^2)) + 2*(Real.exp (-L*d)/d)/|ρ| + Real.exp (-L*d)/d

theorem moved_stays {w : I → ℝ} {B : Basis (ham w μ J)} {l : Conf I}
    (h : stays B l d) (u : ℝ) : stays (B.move u) l d := by
  intro m hn he
  change B.q m = B.q l at he
  change B.e l-u*B.q l+d ≤ B.e m-u*B.q m
  rw [he]
  linarith only [h m hn he]

theorem moved_second {w : I → ℝ} {B : Basis (ham w μ J)} {l m : Conf I}
    (h : Second B l m g) (u : ℝ) : Second (B.move u) l m g := by
  refine ⟨h.diff,h.sector,?_,?_⟩
  · change B.e l - _ < B.e m - u*B.q m
    rw [h.sector]
    exact sub_lt_sub_right h.pos _
  · intro r hn hm he
    change B.q r = B.q l at he
    change B.e l-u*B.q l+g ≤ B.e r-u*B.q r
    rw [he]
    linarith only [h.rest r hn hm he]

theorem moved_diff {w : I → ℝ} {B : Basis (ham w μ J)} {l m : Conf I}
    (h : B.q m = B.q l) (u : ℝ) :
    (B.move u).e m - (B.move u).e l = B.e m - B.e l := by
  simp only [Basis.move,h,sub_sub_sub_cancel_right]

theorem pole_deriv (hJ : ∀ p q, 0 ≤ J p q) (hf : shiftAt (fun z => ham (v z) μ J) x a)
    (hi : Branch D i a) (hj : Branch D j a)
    (hs : source (D a) x (i a) (j a) ≠ 0) (h : Cross ((D a).move u) (i a) (j a))
    (h₁ : stays (D a) (i a) d) (h₂ : stays (D a) (j a) d)
    (hd : 0 < d) (hl : 0 ≤ L) :
    ∃ p, HasDerivAt (logAmp D i j x) p a ∧
      |p + susceptibility ((D a).move u) x (i a) (j a)| ≤ err (D a) x (i a) (j a) d L := by
  refine ⟨_,derive_around hf hi hj hs h,?_⟩
  rw [← abs_neg,neg_add,neg_neg,← sub_eq_add_neg]
  have ht := h.cost hJ (moved_stays h₁ u) (moved_stays h₂ u) hd hl (x := x) hs
  exact ht

theorem near_deriv (hJ : ∀ p q, 0 ≤ J p q) (hf : shiftAt (fun z => ham (v z) μ J) x a)
    (hi : Branch D i a) (hj : Branch D j a) (hk : Branch D k a)
    (hs : source (D a) x (i a) (j a) ≠ 0) (h : Cross ((D a).move u) (i a) (j a))
    (h₁ : stays (D a) (i a) d) (h₂ : stays (D a) (j a) d)
    (hd : 0 < d) (hl : 0 ≤ L) (h₃ : Second (D a) (j a) (k a) g) (hg : 0 < g) :
    let Δ := level D k a - level D j a
    let b := (density (D a) x (k a) - density (D a) x (j a)) -
      source (D a) x (i a) (k a)^2
    ∃ p, HasDerivAt (fun z => logAmp D i j x z + Real.log (level D k z-level D j z)) p a ∧
      |p| ≤ err (D a) x (i a) (j a) d L + 1/g + |b|/Δ := by
  obtain ⟨p,hp,he⟩ := pole_deriv hJ hf hi hj hs h h₁ h₂ hd hl
  have hh := h.pole (moved_second h₃ u) x hg
  rw [moved_diff h₃.sector] at hh
  have hΔ : 0 < level D k a - level D j a := sub_pos.mpr h₃.pos
  refine ⟨_,hp.add (((hk.hellmann hf).sub (hj.hellmann hf)).log hΔ.ne'),?_⟩
  have ha := (abs_add_le _ _).trans (add_le_add he ((abs_neg _).le.trans hh))
  have hb := abs_add_le (p+susceptibility ((D a).move u) x (i a) (j a) +
    -(susceptibility ((D a).move u) x (i a) (j a) -
      source (D a) x (i a) (k a)^2/(level D k a-level D j a)))
    (((density (D a) x (k a) - density (D a) x (j a)) -
      source (D a) x (i a) (k a)^2)/(level D k a-level D j a))
  refine le_trans (le_of_eq ?_) (hb.trans (add_le_add ha ?_))
  · congr 1; simp only [Pi.sub_apply]; ring
  · rw [abs_div,abs_of_pos hΔ]

theorem far_deriv (hJ : ∀ p q, 0 ≤ J p q) (hf : shiftAt (fun z => ham (v z) μ J) x a)
    (hi : Branch D i a) (hj : Branch D j a)
    (hs : source (D a) x (i a) (j a) ≠ 0) (h : Cross ((D a).move u) (i a) (j a))
    (h₁ : stays (D a) (i a) d) (h₂ : stays (D a) (j a) d)
    (hd : 0 < d) (hl : 0 ≤ L) :
    ∃ p, HasDerivAt (logAmp D i j x) p a ∧
      |p| ≤ err (D a) x (i a) (j a) d L + 1/d := by
  obtain ⟨p,hp,he⟩ := pole_deriv hJ hf hi hj hs h h₁ h₂ hd hl
  have hh := h.fast (moved_stays h₂ u) x hd
  have hu := (abs_sub _ _).trans (add_le_add he hh)
  rw [add_sub_cancel_right] at hu
  exact ⟨p,hp,hu⟩

end DirtyBH.Res
