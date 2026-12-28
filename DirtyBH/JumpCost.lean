module

public import DirtyBH.TorusCells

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
variable {τ c K B s w u z : ℝ} {k n m L : ℕ}
attribute [local simp] log_mul log_div log_inv log_pow

abbrev Cycle (n : ℕ) := Torus (Charge.side (n+2))

theorem patch_larger (n : ℕ) :
    (Fintype.card (Cycle n):ℝ) ≤ Fintype.card (Patch (n+3+1)) := by
  have h (k : ℕ) : Fintype.card (Torus k) = k*k := by simp [Torus]
  have hh (k : ℕ) : Fintype.card (Patch k) = (frame (len k)).card := Fintype.card_coe _
  rw [show Fintype.card (Cycle n) = _ from h _,Charge.side,Nat.cast_mul,← sq,
    hh,frame_count (len_pos _)]
  have hp : 1 ≤ (len (n+2):ℝ) := by exact_mod_cast len_pos (n+2)
  rw [len_succ (n+3),len_succ (n+2)]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith

theorem allowance_le {b : ℝ} (hb : 0 < b) (n : ℕ) :
    allowance (Cycle n) b ≤ allowance (Patch (n+3+1)) b := by
  unfold allowance
  gcongr
  exact Nat.cast_le.mp (patch_larger n)

variable (x : Sweep W μ t τ c K B s w k n u z)

include x in
theorem resolution : Resolution (Cycle n) t (exp (-200*n))
    (exp (-600*n)) (exp (-300*n)) (n^2) := by
  have hr := x.resolution
  have ht := x.hw.ht
  refine ⟨le_trans ?_ hr.barrier,le_trans ?_ hr.error,hr.small,hr.projection,hr.tiny⟩
  · gcongr
    exact Nat.cast_le.mp (patch_larger n)
  · gcongr
    exact Nat.cast_le.mp (patch_larger n)

include x in
theorem margin : Fintype.card (Cycle n) * (allowance (Cycle n) (exp (-200*n))/W) ≤ 1/4 := by
  have hW := x.hw.width
  refine le_trans ?_ x.ordinary
  exact mul_le_mul (patch_larger _) (div_le_div_of_nonneg_right
    (allowance_le (exp_pos _) _) hW.le) (by unfold allowance; positivity) (by positivity)

theorem torus_room (y : Lane k n (n/8) L u z) : 16*n^2 < Charge.side (n+2) := by
  have hh : n^2 ≤ len n :=
    y.fit.short.trans (Nat.pow_le_pow_right (by norm_num : 0 < (16:ℕ)) (by omega))
  rw [Charge.side,len_succ (n+1),len_succ]
  have := len_pos n
  omega

include x in
theorem many_jumps (y : Lane k n (n/8) L u z) :
    ∃ H : ℝ, 0 ≤ H ∧ H ≤ exp z * (2*exp (10*n)) ∧
      1/2 ≤ H * (4*exp (-200*n)*∑ i : Cycle n, cdm W (bond t) i μ) := by
  have h := x.hw
  have g := torus (L := Charge.side (n+2)) h.ht.le
  obtain ⟨pt,hu⟩ := periodic_grounds h.ht x.core h.pos y.fit.thick (torus_room y)
  have hm : |μ| < 2*W := by
    rw [abs_lt]; constructor <;> linarith only [h.ht,h.weak,h.sign,h.left,h.pos]
  have hj := jump_cost hu h hm (torus_link (side_lt _) t) x.well (resolution x)
    x.prec (delta_le n) x.cover ((allowance_le (exp_pos _) _).trans x.inside) (margin x)
  refine ⟨_,by positivity,?_,hj⟩
  have hh : (halo radius pt (n^2)).card ≤ (L+1)*cap (3*n^2) := by
    refine (halo_card g pt (Nat.zero_le _ |>.trans_lt y.fit.thick)).trans ?_
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (by have := y.fit.pos; omega)
  have hf : 1 ≤ (coarseGrid n:ℝ)+1 := by simp
  exact mul_le_mul ((pow_le_pow_right₀ hf hh).trans (x.preparation y))
    ((add_le_add_left (patch_larger n) 1).trans x.card') (by positivity) (exp_pos _).le

end DirtyBH.Jump
