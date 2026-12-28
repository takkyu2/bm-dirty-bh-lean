module

public import DirtyBH.Inactive

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}


theorem same_level (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 ≤ β) (hr : 0 ≤ r) (he : ε ≤ 1/2) (he' : (Fintype.card I:ℝ)*ε ≤ 1/8)
    (hm : swing J μ β r v ≤ 1/2)
    {k l : ℤ} (hk : 1-ε ≤ share (ham v μ J) β k) (hl : 1-ε ≤ share (ham v (μ+r) J) β l) :
    k = l := by
  have h₁ := abs_le.mp (near_charge v μ hJ hb hk he)
  have h₂ := abs_le.mp (near_charge v (μ+r) hJ hb hl he)
  have h₃ := mean_mono v hJ hb (by linarith : μ-r ≤ μ)
  have h₄ := mean_mono v hJ hb (by linarith : μ ≤ μ+r)
  unfold swing at hm
  have ha : (k:ℝ) < l+1 ∧ (l:ℝ) < k+1 := by constructor <;> linarith
  have ha' : k < l+1 ∧ l < k+1 := by exact_mod_cast ha
  omega

theorem band_cost (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hb : 0 < β) (hu : 0 ≤ u) (hb' : u ≤ β/2)
    (hr : 0 ≤ r) (he : 0 ≤ ε) (he' : ε ≤ 1/2) (heq : (Fintype.card I:ℝ)*ε ≤ 1/8)
    (hη : 0 < η) (ha : 1 ≤ β*η) (heβ : 8 ≤ ε * (β*η)) (x : I) :
    neutral (ham v μ J) β u x ≤
      (3*ε + u/β + 2*Real.exp (-(u*r))) +
      2*(swing J μ β η v + swing J (μ+r) β η v) +
      2*(swing J μ β r v * tower J β u x v) := by
  have h₁ := swing_nn μ hJ hb.le hη.le v
  have h₂ := swing_nn (μ+r) hJ hb.le hη.le v
  have h₃ := swing_nn μ hJ hb.le hr v
  have h₄ := tower_nn hJ hs hb.le x u v
  have h₅ := mul_nonneg h₃ h₄
  have h₆ := div_nonneg hu hb.le
  have h₇ := Real.exp_pos (-(u*r))
  by_cases h : swing J μ β η v + swing J (μ+r) β η v ≤ 1/2
  · obtain ⟨k,hk⟩ := concentrated v μ hJ hb.le ha heβ (by linarith)
    obtain ⟨l,hl⟩ := concentrated v (μ+r) hJ hb.le ha heβ (by linarith)
    rcases le_total (swing J μ β r v) (1/2) with h'|h'
    · obtain rfl := same_level v μ hJ hb.le hr he' heq h' hk hl
      exact (inactive v μ hJ hs hb hu (by linarith) hr x hk hl he').trans (by linarith)
    · refine (projection_error v μ hJ hs hu hb' x hk he').trans ?_
      linarith [mul_le_mul_of_nonneg_right h' h₄]
  · have hc := (neutral_le v μ hJ hs hu (by linarith : u ≤ β) x).trans
      (obs_range v μ hJ hs hu (by linarith : u ≤ β) false x).2
    linarith

end DirtyBH.Neutral
