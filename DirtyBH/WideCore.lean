module

public import DirtyBH.Neighbours

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {m k r : ℕ} {x : I} {f : I → Site} {z : Site}

variable {τ : ℝ}

def WideCore (t τ : ℝ) (k : ℕ) := 0 < k ∧ 8*t ≤ k*τ

theorem wide_exists (ht : 0 < t) (hτ : 0 < τ) : ∃ k, WideCore t τ k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8*t/τ)
  have hp : 0 < (k:ℝ) := lt_trans (by positivity) hk
  exact ⟨k,by exact_mod_cast hp,((div_lt_iff₀ hτ).mp hk).le⟩

theorem frame_count (hk : 0 < k) :
    ((frame k).card:ℝ) = (2*(k:ℝ)-1)^2 := by
  rw [frame,card_product,Int.card_Ioo]
  have he : (((k:ℤ) - -(k:ℤ) - 1).toNat:ℝ) = 2*(k:ℝ)-1 := by
    have hh : (((k:ℤ) - -(k:ℤ) - 1).toNat:ℤ) = 2*(k:ℤ)-1 := by omega
    exact_mod_cast hh
  rw [Nat.cast_mul,he,sq]

theorem WideCore.bound (h : WideCore t τ k) (hτ : 0 < τ) :
    (frame (k+1)).card*(4*t-τ) ≤ (frame k).card*(4*t) := by
  rw [frame_count (Nat.succ_pos _),frame_count h.1,Nat.cast_succ]
  linarith only [hτ,mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hτ.le]

omit [DecidableEq I] in
theorem CoreMap.chamber (u : CoreMap f J t x k) (h : WideCore t τ k) (hτ : 0 < τ) :
    Chamber J x (square f (k+1)) t τ (2*k) (cap (k+1)) := by
  refine ⟨?_,?_,?_,square f k,?_,fun _ hi => (u.four hi).ge,?_⟩
  · simp [u.centre,frame_mem]
  · rw [u.count le_rfl]; exact frame_bound _
  · intro i hi
    have he := in_square.mp hi
    apply u.path he
    rw [frame_mem] at he
    unfold taxi
    omega
  · intro i hi
    simp only [in_square,frame_mem] at hi ⊢
    omega
  rw [u.count le_rfl,u.count (Nat.le_succ k)]
  exact h.bound hτ

end DirtyBH.Res
