module

public import DirtyBH.CoreMap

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

omit [DecidableEq I] in
theorem CoreMap.count (u : CoreMap f J t x k) (hr : r ≤ k+1) :
    (square f r).card = (frame r).card := by
  refine card_bij (fun i _ => f i) (fun i hi => in_square.mp hi)
    (fun _ _ _ _ he => u.inject he) ?_
  intro y hy
  obtain ⟨i,rfl⟩ := u.fill _ ((frame_mem y).mpr (((frame_mem y).mp hy).trans_le hr))
  exact ⟨i,in_square.mpr hy,rfl⟩

theorem step_inside {p : Site} (hp : p ∈ frame k) (hz : z ∈ spokes) :
    p+z ∈ frame (k+1) := by
  rw [spokes_spec] at hz
  rw [frame_mem] at hp ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  omega

omit [DecidableEq I] in
theorem CoreMap.four (u : CoreMap f J t x k) {i : I} (hi : i ∈ square f k) :
    ∑ j ∈ square f (k+1), J i j = 4*t := by
  have he (j : I) : J i j = if f j-f i ∈ spokes then t else 0 := by
    simp only [u.edges,gridBond,spokes_spec,Prod.fst_sub,Prod.snd_sub]
    split_ifs <;> first | rfl | omega
  let S := (square f (k+1)).filter fun j => f j - f i ∈ spokes
  have hc : S.card = spokes.card := by
    refine card_bij (fun j _ => f j-f i) (fun j hj => (mem_filter.mp hj).2)
      (fun _ _ _ _ he => u.inject (sub_left_inj.mp he)) ?_
    intro z hz
    have hh := step_inside (in_square.mp hi) hz
    obtain ⟨j,hj⟩ := u.fill _ hh
    have he : f j-f i = z := by rw [hj,add_sub_cancel_left]
    exact ⟨j,mem_filter.mpr ⟨in_square.mpr (hj.symm ▸ hh),he.symm ▸ hz⟩,he⟩
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,hc,show spokes.card = 4 by decide]
  norm_num

end DirtyBH.Res
