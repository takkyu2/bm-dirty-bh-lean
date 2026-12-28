module

public import DirtyBH.JumpCost

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Jump

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res FacePin
variable {v : I → ℝ} {d : I → I → ℕ}

open Band Real Optics
variable {τ c K B s w u z : ℝ} {k n L : ℕ}
attribute [local simp] log_mul log_div log_inv log_pow

variable (x : Sweep W μ t τ c K B s w k n u z)

include x in
theorem smaller (hz : z = (1/1000)*2^n) :
    exp z * (2*exp (10*n)) *
      (4*exp (-200*n)*(exp (10*n)*(3*eps n/W))) < 1/2 := by
  have hW := x.hw.width
  have he := eps_pos n
  rw [← log_lt_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) [eps]
  linarith only [hz,show 0 ≤ (2:ℝ)^n by positivity,x.big,x.width',logBound (show (0:ℝ)<2 by norm_num),
    logBound (show (0:ℝ)<3 by norm_num),logBound (show (0:ℝ)<4 by norm_num),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ (2:ℝ)^n by positivity)]

include x in
theorem positive_at (y : Lane k n (n/8) L u z) (hz : z = (1/1000)*2^n)
    (hn : deep W t n) : 0 < kappa W t μ := by
  by_contra! hk
  have h := x.hw
  have hW := h.width
  have he := eps_pos n
  have hg (i : Cycle n) : cdm W (bond t) i μ ≤ 3*eps n/W := by
    linarith only [hk,(abs_le.mp (torus_error h.width h.ht h.weak h.depth hn i)).2]
  have hh : ∑ i : Cycle n, cdm W (bond t) i μ ≤ exp (10*n)*(3*eps n/W) := by
    refine (sum_le_sum fun i _ => hg i).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((patch_larger n).trans x.card) (by positivity)
  obtain ⟨H,hH,hu,hj⟩ := many_jumps x y
  apply (smaller x hz).not_ge
  exact hj.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (by positivity)) hH).trans
      (mul_le_mul_of_nonneg_right hu (by positivity)))

theorem kappa_left (h : Interior W μ t τ) : 0 < kappa W t μ := by
  obtain ⟨c,K,B,w,k,f⟩ := fixed_exists h (by norm_num : (0:ℝ) < 1)
  have ht : 0 < (1/1000:ℝ) := by norm_num
  obtain ⟨n,hn,h₀,h₁,h₂⟩ := ((deep_late h.width h.ht).and (f.eventually.and
    ((fine_shell one_pos ht (by norm_num)).and (lane_shell one_pos ht k)))).exists
  have hs : Band.shell 1 (2^n) n := by
    unfold Band.shell
    constructor <;> linarith [show 0 < (2:ℝ)^n by positivity]
  exact positive_at (h₀ _ _ (h₁ _ hs)) (h₂ _ hs) rfl hn

end DirtyBH.Jump
