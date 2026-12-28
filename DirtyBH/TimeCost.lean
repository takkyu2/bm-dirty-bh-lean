module

public import DirtyBH.ColdTail

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}

open Optics

def price (W : ℝ) := 22 + 4/W + 64/W^2

theorem price_pos (hW : 0 < W) : 0 < price W := by unfold price; positivity

theorem small_upper {b q Q : ℝ} (hW : 0 < W) (hq : 0 ≤ q) (hQ : 1 ≤ Q) (hq' : q ≤ Q)
    (hu : 0 < u) (hr : 0 < r) (he : r/u ≤ b) (hx : Real.exp (-(u*r)) ≤ b)
    {n : ℕ} (hn : eps n ≤ b) : 15*eps n + smallCost q W u r ≤
    (21 + 4/W + 64/W^2) * Q^3 * b := by
  have hb := (eps_pos n).le.trans hn
  have hQ' : 0 < Q := by linarith
  have h : b ≤ Q^3 * b := le_mul_of_one_le_left hb (one_le_pow₀ hQ)
  have h₁ : q^2 ≤ Q^3 :=
    (pow_le_pow_left₀ hq hq' _).trans (pow_le_pow_right₀ hQ (by decide))
  have h₂ : q+1 ≤ 2*Q := by linarith
  have h₃ : 4*q^2*(r/u/W) ≤ 4*Q^3*(b/W) := by gcongr
  have h₄ : 8*(q+1)^3*(r/u)/W^2 ≤ 8*(2*Q)^3*b/W^2 := by gcongr
  unfold smallCost
  calc
    _ ≤ 21 * (Q^3*b) + 4*Q^3*(b/W) + 8*(2*Q)^3*b/W^2 := by
      linarith only [hn,he,hx,h,h₃,h₄]
    _ = _ := by ring

theorem price_bound (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hu : 0 < u) (hr : 0 < r) (he : r/u ≤ W) (a : Bool)
    {b : ℝ} (hb : r/u ≤ b) (hx : Real.exp (-(u*r)) ≤ b)
    {n : ℕ} (hn : 41 ≤ n) (hn' : eps n ≤ b) :
    |coldP W t μ u a| ≤ price W * (cap (len (n+1)):ℝ)^5 * b := by
  let Q : ℝ := cap (len (n+1))
  let q : ℝ := Fintype.card (Patch (n+1))
  have hQ : 1 ≤ Q := by unfold Q; rw [cap_len]; exact one_le_pow₀ (by norm_num)
  have hq : q ≤ Q := by unfold Q q; exact_mod_cast patch_size (n+1)
  have hp := (eps_pos n).le.trans hn'
  let f := zeroObs W t μ u
  have h₁ : (cap (len n):ℝ) ≤ Q := by
    unfold Q
    rw [cap_len,cap_len]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : |∑ i ∈ frame (len n), lin a i ^ 2 * f false i i 0| ≤
      Q^2 * ((21 + 4/W + 64/W^2) * Q^3 * b) := by
    refine (sum_cap a (fun i => f false i i 0) (Subset.refl _)
      (B := 15*eps n + smallCost q W u r) (by have := eps_pos n; unfold smallCost q; positivity)
      (fun i hi => local_est hW ht ht' μ hu hr he hn hi)).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _)
      (small_upper hW (by unfold q; positivity) hQ hq hu hr hb hx hn')
      (by have := eps_pos n; unfold smallCost q; positivity) (sq_nonneg _)
  have hh := abs_sub_le (coldP W t μ u a) (Optics.piece a (len n) f) 0
  simp only [sub_zero] at hh
  refine hh.trans ((add_le_add (d := Q^2 * ((21 + 4/W + 64/W^2) * Q^3 * b)) (cold_tail hW ht ht' μ hu.le (n := n) ⟨by omega,Or.inr hn⟩ a) ?_).trans ?_)
  · rw [Optics.piece,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans hs
  · calc
      _ ≤ Q^5 * b + Q^2 * ((21 + 4/W + 64/W^2) * Q^3 * b) :=
        add_le_add_left (hn'.trans (le_mul_of_one_le_left hp (one_le_pow₀ hQ))) _
      _ = price W * Q^5 * b := by unfold price; ring

end DirtyBH.Neutral
