module

public import DirtyBH.SweepSampling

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
attribute [local simp] log_mul log_div log_inv log_pow
variable (x : Sweep W μ t τ c K B s v k n u z)
variable (y : Lane k n m L u z)

include x y in
theorem Sweep.preparation :
    ((coarseGrid n:ℝ)+1)^((L+1)*cap (3*n^2)) ≤ exp z := by
  refine (pow_le_pow_left₀ (by positivity) x.coarse _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  unfold cap
  push_cast
  have hl : (1:ℝ) ≤ L := by exact_mod_cast y.fit.pos
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (n:ℝ)^5 by positivity),
    y.cheap,x.toFine.zpos]

include x y in
theorem Sweep.price :
    ((coarseGrid n:ℝ)+1)^((L+1)*cap (3*n^2)) * ((Fintype.card (Patch (n+3+1)):ℝ)+1) *
      L*((fineGrid u z:ℝ)+1)^2 ≤ exp (2*u+10*z) := by
  calc
    _ ≤ exp z * (2*exp (10*n)) * exp n * exp (u+3*z)^2 := by
      gcongr
      · exact x.preparation y
      · exact x.card'
      · exact y.size
      · exact x.fine
    _ ≤ _ := by
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity)
      linarith only [x.big,x.gap, logBound (show (0:ℝ) < 2 by norm_num)]

include x y in
theorem Sweep.signal {d : ℝ} (a : Bool) (ht : t ≤ W/850) (hm : 41 ≤ m) (hz : 40*z ≤ d*u)
    {N : ℕ} {g : Packet N} (hg : windowed g)
    (hf : ∀ E, wave g E = bump (s/exp (-u)) E ^ ((2^n:ℕ)+1)) :
    exp (-u)^2 / exp (d*u) ≤
      ∫ v, localDip g t μ a (n+3) v^2 ∂iid (Patch (n+3+1)) W := by
  have h := square_bound a (x.visible hg hf) x.hw ht hm x.core y.fit (x.sampling y) (x.axis y)
  have ha := h.trans (mul_le_mul_of_nonneg_right (x.price y)
    (integral_nonneg fun _ => sq_nonneg _))
  refine le_of_mul_le_mul_left (le_trans ?_ ha) (exp_pos _)
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity)
  linarith only [x.big,x.gap,hz, logBound (show (0:ℝ) < 2048 by norm_num)]

end DirtyBH.Res
