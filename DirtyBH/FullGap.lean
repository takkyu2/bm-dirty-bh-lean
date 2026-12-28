module

public import DirtyBH.TraceCost

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {E G N : ℝ} {B : Basis H}

theorem double_part (B : Basis H) (u : ℝ) :
    part H u * part H u - part H (u+u) =
      ∑ i, Real.exp (-u*B.e i) * ∑ j ∈ univ.erase i, Real.exp (-u*B.e j) := by
  simp only [part_form B.form]
  rw [Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_sum_erase univ (fun j => Real.exp (-u*B.e j)) (mem_univ i),
    mul_add,← Real.exp_add,show -(u+u)*B.e i = -u*B.e i + -u*B.e i by ring]
  ring

theorem part_sq (B : Basis H) (u : ℝ) : part H (u+u) ≤ part H u * part H u := by
  rw [← sub_nonneg,double_part B]
  exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem remainder_test (B : Basis H) {i j : Conf I} (hn : j ≠ i) (u : ℝ) :
    Real.exp (-u*(3*B.e i + B.e j)) ≤ remainder H u := by
  have hh : Real.exp (-u*B.e i) * Real.exp (-u*B.e j) ≤ part H u * part H u - part H (u+u) := by
    rw [double_part B]
    refine le_trans ?_ (single_le_sum (f := fun i => Real.exp (-u*B.e i) *
      ∑ j ∈ univ.erase i, Real.exp (-u*B.e j))
      (fun _ _ => mul_nonneg (Real.exp_pos _).le
        (sum_nonneg fun _ _ => (Real.exp_pos _).le)) (mem_univ i))
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => Real.exp (-u*B.e j)) (fun _ _ => (Real.exp_pos _).le)
        (mem_erase.mpr ⟨hn,mem_univ _⟩)) (Real.exp_pos _).le
  have hk : Real.exp (-(u+u)*B.e i) ≤ part H (u+u) := by
    rw [part_form B.form]
    exact single_le_sum (f := fun j => Real.exp (-(u+u)*B.e j)) (fun _ _ => (Real.exp_pos _).le)
      (mem_univ i)
  have h := mul_le_mul hh hk (Real.exp_pos _).le (sub_nonneg.mpr (part_sq B _))
  rw [← Real.exp_add,← Real.exp_add,show -u*B.e i + -u*B.e j + -(u+u)*B.e i =
      -u*(3*B.e i + B.e j) by ring] at h
  unfold remainder
  linarith only [h,part_sq B (u+u)]

/-- Neutral excitations are included. The ground state need not be assumed simple,
and the graph need not be connected. -/
theorem charged.full (h : charged B E N G) (hh : ∀ u, 0 ≤ u → Apply univ (hot H H u) 0)
    {i j : Conf I} (hi : B.e i = E) (hne : j ≠ i) : E+G ≤ B.e j := by
  obtain ⟨f,hf,hb⟩ := h.remainder_le hh
  have h' := hf.test (b := 3*B.e i + B.e j) fun u hu =>
    (remainder_test B hne u).trans (hb _ hu)
  linarith only [hi,h']

theorem full_gap {v : I → ℝ} (hJ : ∀ i j, 0 ≤ J i j)
    {B : Basis (ham v μ J)} (h : charged B E N G)
    {i j : Conf I} (hi : B.e i = E) (hne : j ≠ i) : E+G ≤ B.e j :=
  h.full (fun _ hu => unmarked v μ hJ hu) hi hne

end DirtyBH.Res
