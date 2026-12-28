module

public import DirtyBH.PairLevels

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {B : Basis H} {i j : Conf I} {b z : ℝ}

theorem density_total (B : Basis H) (i : Conf I) : ∑ x, density B x i = B.q i := by
  have h : chargeTest (fun _ : I => 1) = mass := by ext m; simp [chargeTest,mass]
  have hh := rotate_charge B (fun _ => 1) i
  rw [h,← show total I = diagonal mass from rfl,B.rotate_number,diagonal_apply_eq] at hh
  simpa [moment] using hh.symm

theorem empty_site (hq : B.q i = 0) (x : I) : density B x i = 0 := by
  have he := single_le_sum (f := fun y => density B y i) (fun y _ =>
    (density_mem B y i).1) (mem_univ x)
  rw [density_total,hq] at he
  exact le_antisymm he (density_mem _ _ _).1

omit [DecidableEq I] in
theorem mass_zero {m : Conf I} (h : mass m = 0) : m = fun _ => false := by
  funext x
  have he := single_le_sum (f := fun y => pop m y) (fun y _ =>
    by unfold pop; split <;> norm_num) (mem_univ x)
  rw [← mass,h] at he
  cases hx : m x
  · rfl
  · norm_num [pop,hx] at he

theorem empty_unique (hi : B.q i = 0) (hj : B.q j = 0) : i = j := by
  by_contra hn
  have h := B.orthogonal i j
  rw [ite_eq_right hn,dotProduct] at h
  obtain ⟨m,hm⟩ := column_ne B.U i
  obtain ⟨n,hn⟩ := column_ne B.U j
  have he : n = m := (mass_zero ((B.fixed j _ hn).trans hj)).trans
    (mass_zero ((B.fixed i _ hm).trans hi)).symm
  subst n
  rw [sum_eq_single_of_mem m (mem_univ _)] at h
  · exact mul_ne_zero hm hn h
  intro k _ hk
  by_cases ha : B.ket i k = 0
  · rw [ha,zero_mul]
  exact (hk ((mass_zero ((B.fixed i _ ha).trans hi)).trans
    (mass_zero ((B.fixed i _ hm).trans hi)).symm)).elim

theorem single_site (hi : B.q i = 0) (hj : B.q j = 1) (x : I) :
    density B x j = source B x i j ^ 2 := by
  rw [← source_in,sum_eq_single_of_mem i (mem_univ _)]
  intro k _ hk
  by_cases ha : source B x k j = 0
  · simp [ha]
  exact (hk (empty_unique (by linarith only [source_charge B x ha,hj]) hi)).elim

theorem moment_empty (hq : B.q i = 0) (v : I → ℝ) : moment B v i = 0 := by
  simp [moment,empty_site hq]

end DirtyBH.Res
