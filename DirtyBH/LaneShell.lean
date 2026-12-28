module

public import DirtyBH.Eighth

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Band Real
variable {τ c K B s v u z : ℝ} {k n m L : ℕ}

theorem lane_shell {θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u, shell c u n → Lane k n (n/8) (2^(n-n/8)) u (θ*u) := by
  filter_upwards [eventually_gt_atTop k,eighth (C := 10000) (by norm_num),
    eighth (C := 8*c) (by positivity),eighth (C := 1000000/(θ*c)) (by positivity)]
    with n h hn hh hd u hu
  let m := n/8
  have hm : 5*m ≤ n := by unfold m; omega
  have hnp : 1 ≤ n := by omega
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hnp
  have h₁ : (n:ℝ) ≤ (n:ℝ)^5 := le_self_pow₀ hnr (by decide)
  have h₂ : (n:ℝ)^2 ≤ (n:ℝ)^5 := pow_le_pow_right₀ hnr (by decide)
  have ha : n^2 ≤ 2^m := by
    have h₃ : (n:ℝ)^2 ≤ 2^m := by linarith only [hn,h₂,h₁,hnr]
    exact_mod_cast h₃
  have he : (2:ℝ)^(n-m)*2^m = 2^n := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have hf : 8*c ≤ 2^m := by
    have hg : (1:ℝ) ≤ (n:ℝ)^5 := hnr.trans h₁
    linarith only [hh,mul_le_mul_of_nonneg_left hg hc.le]
  refine ⟨laneFit (h.trans_le (le_self_pow₀ hnp (by decide))) hm ha,?_,?_,?_,?_,?_⟩
  · push_cast
    calc
      4*u ≤ 2^n*(8*c) := by linarith only [hu.2]
      _ ≤ 2^n*2^m := by gcongr
      _ = (2:ℝ)^(n-m)*4^m := by
        rw [← he, mul_assoc,← mul_pow]
        norm_num
  · linarith only [hn,h₁]
  · rw [len_pow]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · push_cast
    exact (powBound _).trans (exp_le_exp.mpr (Nat.cast_le.mpr (Nat.sub_le _ _)))
  · push_cast
    rw [div_mul_eq_mul_div] at hd
    have hj := (div_le_iff₀ (mul_pos hθ hc)).mp hd
    have ht := mul_le_mul_of_nonneg_right hj (show 0 ≤ (2:ℝ)^(n-m) by positivity)
    refine ht.trans ?_
    calc
      _ = θ*(c*((2:ℝ)^(n-m)*2^m)) := by unfold m; ring
      _ ≤ θ*u := by rw [he]; exact mul_le_mul_of_nonneg_left hu.1 hθ.le

end DirtyBH.Res
