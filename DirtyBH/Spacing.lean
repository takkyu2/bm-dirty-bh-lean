module

public import DirtyBH.GapTail

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {G : ℝ}

theorem count_range (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i) :
    count0 (ham v μ J) ∈ Set.Icc (0:ℝ) (Fintype.card I) :=
  isClosed_Icc.mem_of_tendsto (count0_lim (ham_symm v μ hs))
    ((eventually_ge_atTop 0).mono fun _ hb => mean_range v μ hJ hb)

/-- A deterministic grid suffices to isolate a background, even after imposing
constraints on its disorder. No independence between its sites is needed. -/
theorem grid_gap (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (G : ℝ) :
    ∃ k : Fin (Fintype.card I+1), swing0 J μ G (v + fun _ => 2*(k.val:ℝ)*G) < 1 := by
  by_contra! h
  let f := fun k : ℕ => count0 (ham v (μ+G-2*k*G) J)
  have he (k : ℕ) (hk : k < Fintype.card I+1) : 1 ≤ f k - f (k+1) := by
    have hh := h ⟨k,hk⟩
    unfold swing0 at hh
    simp only [shift_pot] at hh
    unfold f
    push_cast
    rw [show μ + G - 2*((k:ℝ)+1)*G = μ - G - 2*k*G by ring]
    exact hh
  have hh : (Fintype.card I:ℝ)+1 ≤ f 0 - f (Fintype.card I+1) := by
    rw [← sum_range_sub' f]
    simpa using sum_le_sum (s := range (Fintype.card I+1))
      (fun k hk => he k (mem_range.mp hk))
  have hb (k) : f k ∈ Set.Icc (0:ℝ) (Fintype.card I) := count_range v _ hJ hs
  linarith only [hh,(hb 0).2,(hb (Fintype.card I+1)).1]

end DirtyBH.Res
