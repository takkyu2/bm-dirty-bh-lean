module

public import DirtyBH.BothThermal

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Wire


variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {D : Finset I} {x y : I} {u : ℝ}

theorem full_green (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hx : x ∈ D) (hy : y ∉ D) (hu : 0 ≤ u) (hb : u ≤ β) :
    let H := ham v μ J
    green H β u x y ≤
      ∑ i, ∑ j, if across D i j then J i j *
        convolution β (fun s => green H β s x j) (fun s => green H β s i y) u else 0 := by
  let H := ham v μ J
  have h := single_source hx hy (both_thermal v μ J hJ hu)
    (both_thermal v μ J hJ (sub_nonneg.mpr hb))
  rw [expand_first,heat_mul,sub_add_cancel,both_expand] at h
  have hp : 0 < part H β := part_pos v μ hJ (hu.trans hb)
  have hh := div_le_div_of_nonneg_right ((le_abs_self _).trans h) (mul_pos hp hp).le
  change rawG H β u x y * part H β / (part H β * part H β) ≤ _ at hh
  rw [mul_div_mul_right _ _ hp.ne'] at hh
  refine hh.trans_eq ?_
  simp only [sum_div,conv_raw]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp [mul_div_assoc,H]

/-- Both factors belong to the same full Hamiltonian. Count both
orientations of an edge crossing the separating set. -/
theorem full_susc (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hx : x ∈ D) (hy : y ∉ D) (hb : 0 ≤ β) :
    let H := ham v μ J
    susc H β x y ≤
      ∑ i, ∑ j, if across D i j then J i j * (susc H β x j * susc H β i y) else 0 := by
  intro H
  let e := fun i j u => if across D i j then J i j *
      convolution β (fun s => green H β s x j) (fun s => green H β s i y) u else 0
  have hi (i j : I) : IntervalIntegrable (e i j) volume 0 β := by
    unfold e
    by_cases hij : across D i j
    · simp only [ite_eq_left hij]
      exact (conv_int (green_cont _ _ _ _) (green_cont _ _ _ _) hb).const_mul _
    · simp [ite_eq_right hij]
  have hr (i : I) : IntervalIntegrable (fun u => ∑ j, e i j u) volume 0 β := sum_int (hi i)
  have hs : IntervalIntegrable (fun u => ∑ i, ∑ j, e i j u) volume 0 β :=
    sum_int (f := fun i u => ∑ j, e i j u) hr
  refine (intervalIntegral.integral_mono_on hb ((green_cont H β x y).intervalIntegrable _ _)
    hs (fun u hu => full_green v μ hJ hx hy hu.1 hu.2)).trans_eq ?_
  rw [intervalIntegral.integral_finsetSum (f := fun i u => ∑ j, e i j u) (fun i _ => hr i)]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (f := e i) (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold e
  by_cases hij : across D i j
  · simp only [ite_eq_left hij,intervalIntegral.integral_const_mul]
    rw [conv_product (green_cont _ _ _ _) (green_cont _ _ _ _) hb]
    rfl
  · simp [ite_eq_right hij]

end DirtyBH.Wire
