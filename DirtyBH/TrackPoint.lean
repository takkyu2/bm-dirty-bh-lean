module

public import DirtyBH.TimeBudget

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : ℝ → I → ℝ} {D : ∀ z, Basis (ham (v z) μ J)} {u z L g b K ε c a : ℝ}
    {x : I} {i j k : ℝ → Conf I}

def transfer (D : ∀ z, Basis (ham (v z) μ J)) (i j : ℝ → Conf I) (x : I) :=
  fun z => |source (D z) x (i z) (j z)|

def splitting {F : ℝ → Mat I} (D : ∀ z, Basis (F z)) (j k : ℝ → Conf I) :=
  fun z => level D k z - level D j z

theorem track_point (hJ : ∀ p q, 0 ≤ J p q) (hf : shiftAt (fun z => ham (v z) μ J) x z)
    (hi : Branch D i z) (hj : Branch D j z)
    (hs : source (D z) x (i z) (j z) ≠ 0) (h : Cross ((D z).move u) (i z) (j z))
    (hb : 0 < b) (h₀ : stays (D z) (i z) b)
    (h₁ : stays (D z) (j z) (splitting D j k z)) (h₂ : 0 < splitting D j k z)
    (h₃ : splitting D j k z ≤ b → Branch D k z ∧ Second (D z) (j z) (k z) g ∧
      c ≤ density (D z) x (k z)-density (D z) x (j z) ∧
      |density (D z) x (k z)-density (D z) x (j z)-source (D z) x (i z) (k z)^2| ≤ a)
    (hg : 0 < g) (hK : 2/b ≤ K) (hk : 1/g ≤ K) (hL : 0 ≤ L)
    (ha : 0 ≤ a) (ha' : 2*a ≤ 1) (he : 0 ≤ ε) (hc : 0 < c) (hε : 3*a ≤ ε*c)
    (hl : 3 * Real.exp (-L) ≤ a*|source (D z) x (i z) (j z)|)
    (hm : 6*L*(density (D z) x (i z)+density (D z) x (j z)) ≤ a) :
    tracks (splitting D j k) (fun z => Real.log (transfer D i j x z)) b K ε z := by
  simp only [transfer,Real.log_abs]
  let Δ := splitting D j k z
  constructor
  · intro hΔ
    have h₁' : stays (D z) (j z) b :=
      fun w hw hq => (add_le_add_right hΔ _).trans (h₁ w hw hq)
    obtain ⟨p,hp,he⟩ := far_deriv hJ hf hi hj hs h h₀ h₁' hb (div_nonneg hL hb.le)
    exact ⟨p,hp,he.trans ((add_le_add_left (err_bound _ hb hL ha hs hl hm) _).trans
      (err_far_scalar ha' hb hK))⟩
  · intro hΔ
    obtain ⟨hk',h₃',hz,hn⟩ := h₃ hΔ
    have h₀' : stays (D z) (i z) Δ :=
      fun w hw hq => (add_le_add_right hΔ _).trans (h₀ w hw hq)
    obtain ⟨p,hp,hp'⟩ := near_deriv hJ hf hi hj hk' hs h h₀' h₁ h₂
      (div_nonneg hL h₂.le) h₃' hg
    refine ⟨p,_,hp,(hk'.hellmann hf).sub (hj.hellmann hf),hc.trans_le hz,hp'.trans ?_⟩
    exact (add_le_add (add_le_add_left (err_bound _ h₂ hL ha hs hl hm) _)
      (div_le_div_of_nonneg_right hn h₂.le)).trans (err_near_scalar h₂ hg hk he hz hε)

end DirtyBH.Res
