module

public import DirtyBH.GreenJump

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {d : I → I → ℕ} {a C : ℝ} {v : I → ℝ} {x y o : I} {l N : ℕ}

theorem green_rings (g : Layout d J t) (hl : 0 < l) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ β) (hc : 0 ≤ C)
    (R : ℕ → ℕ) (hR : ∀ m, R m + l < R (m+1))
    (hu : ∀ m, m < N → R m + l ≤ d o y)
    (hC : ∀ m, m < N → cost t (R m) * β ≤ C)
    (h : ∀ m, m < N → ∀ z, d o z = R m → near d J t μ β l a v z)
    (hx : d o x < R 0) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ β) :
    green (ham v μ J) β s x y ≤ (C*a)^N := by
  induction N generalizing R x s with
  | zero => simpa only [pow_zero] using (green_range v μ g.nn g.symm hs hs' x y).2
  | succ N ih =>
    have h₀ := hu 0 (Nat.succ_pos _)
    rw [pow_succ',mul_assoc]
    refine green_jump g (Nat.zero_le _ |>.trans_lt hx) ht hc (by positivity) hs hs' hx
      (le_trans (Nat.le_add_right _ _) h₀) ?_ ?_
    · intro j _ _
      exact (mul_le_mul_of_nonneg_left (susc_le_time v μ
        (nonneg_restrict _ g.nn) (symm_restrict _ g.symm) hb _ _)
          (cost_pos ht (Nat.zero_le _ |>.trans_lt hx)).le).trans (hC 0 (Nat.succ_pos _))
    intro i hi u h₁ h₂
    refine green_step g hl ht ha (by positivity) h₁ h₂ (h 0 (Nat.succ_pos _) i hi)
      (by have := g.tri o i y; omega) ?_
    intro j hj r hr hr'
    exact ih (fun m => R (m+1)) (fun m => hR (m+1))
      (fun m hm => hu (m+1) (Nat.succ_lt_succ hm))
      (fun m hm => hC (m+1) (Nat.succ_lt_succ hm))
      (fun m hm => h (m+1) (Nat.succ_lt_succ hm))
      (lt_of_le_of_lt (g.tri o i j) (by rw [hi,hj]; exact hR 0)) r hr hr'

end DirtyBH.Res
