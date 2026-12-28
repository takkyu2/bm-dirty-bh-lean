module

public import DirtyBH.PinLink

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.FacePin

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res Mobility
variable {A X Y : Mat I} {v : I → ℝ} {d : I → I → ℕ}
open Optics
variable {n : ℕ} {p : ℝ} {i : I}

theorem trim_lock (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hm : |μ| ≤ 2*W) (hn : 41 ≤ n) (x : I)
    (hi : linked (Scale.sub J (ball d x (len (n+1)))) t)
    (hs : eps n ≤ slack W t (Fintype.card (ball d x (len (n+1)))))
    (hb : 1 ≤ β) (hc : 32 ≤ slack W t (Fintype.card (ball d x (len (n+1)))) *
      (β*interval W n)) (i : I) (hp : |p| ≤ W) :
    |pm W i p J β x μ - pm W i p (restrictJ (ball d x (len (n+1))) J) β x μ| ≤
      eps n + eps n := by
  let _ := iid_prob (I := I) hW
  let D := ball d x (len (n+1))
  have hb' : 0 ≤ β := by linarith
  have hj := nonneg_restrict D g.nn
  have h₁ : Integrable (fun v => Pressure.rho J β x μ (lock i p v)) (iid I W) :=
    iid_int hW ((green_ct μ β g.nn hb' x x).comp (lock_ct i p))
  have h₂ : Integrable (fun v => Pressure.rho (restrictJ D J) β x μ (lock i p v)) (iid I W) :=
    iid_int hW ((green_ct μ β hj hb' x x).comp (lock_ct i p))
  rw [pm,pm,← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans ((Scale.rare (eps_pos n).le zero_le_one
    (near_locked g hW ht ht' hm hn x hi hs hb hc i hp)
    (h₁.sub h₂).abs ?_ ?_).trans_eq (by rw [mul_one]))
  · intro v
    have h₁ := green_range (lock i p v) μ g.nn g.symm hb' le_rfl x x
    have h₂ := green_range (lock i p v) μ hj (symm_restrict D g.symm) hb' le_rfl x x
    change |green _ β β x x - green _ β β x x| ≤ _
    rw [abs_le]; constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  · intro v hv
    have hx := step_time g (len_pos (n+1)) ht (eps_pos n).le hb' le_rfl
      (v := lock i p v) (x := x) (μ := μ) (not_not.mp hv) x
    rw [ite_eq_left (inside g (len_pos _) x)] at hx
    exact hx

theorem trim_deriv (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hm : |μ| ≤ 2*W) (hn : 41 ≤ n) (x : I)
    (hi : linked (Scale.sub J (ball d x (len (n+1)))) t)
    (hs : eps n ≤ slack W t (Fintype.card (ball d x (len (n+1)))))
    (hb : 1 ≤ β) (hc : 32 ≤ slack W t (Fintype.card (ball d x (len (n+1)))) *
      (β*interval W n)) :
    |dm W J β x μ - dm W (restrictJ (ball d x (len (n+1))) J) β x μ| ≤
      (Fintype.card I:ℝ) * (eps n + eps n) / W := by
  let K := restrictJ (ball d x (len (n+1))) J
  have hh (i : I) (p : ℝ) (hp : p = W ∨ p = -W) :
      |pm W i p J β x μ - pm W i p K β x μ| ≤ eps n + eps n := by
    apply trim_lock g hW ht ht' hm hn x hi hs hb hc
    rcases hp with rfl|rfl <;> simp [abs_of_pos hW]
  unfold dm
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _ : I, (eps n + eps n)/W) ?_ ?_)
  · refine sum_le_sum fun i _ => ?_
    have h₁ := abs_le.mp (hh i (-W) (.inr rfl))
    have h₂ := abs_le.mp (hh i W (.inl rfl))
    change |(pm W i (-W) J β x μ - pm W i W J β x μ)/(2*W) -
      (pm W i (-W) K β x μ - pm W i W K β x μ)/(2*W)| ≤ _
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*W),
      div_le_iff₀ (by positivity), show (eps n + eps n)/W*(2*W) = 2*(eps n + eps n) by field_simp,abs_le]
    constructor <;> linarith
  · simp [mul_div_assoc]

end DirtyBH.FacePin
