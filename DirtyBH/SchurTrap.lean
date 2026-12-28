module

public import DirtyBH.SchurSolve

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {D E : Finset I} {x y : I} {u w f b c : I → ℝ} {n : ℕ}

def plusColumn (J : I → I → ℝ) (b : I → ℝ) (x : I) (r : ℝ) (i : I) :=
  b i + J i x*r

omit [Fintype I] in
theorem erase_row (hx : x ∈ D) (i : I) :
    b i + ∑ j ∈ D, J i j * f j =
    plusColumn J b x (f x) i + ∑ j ∈ D.erase x, J i j * f j := by
  rw [← add_sum_erase _ _ hx,plusColumn,add_assoc]

omit [Fintype I] in
theorem erase_diag (hx : x ∈ D) (h : J x x = 0) :
    ∑ j ∈ D, J x j * f j = ∑ j ∈ D.erase x, J x j * f j := by
  rw [← add_sum_erase _ _ hx,h,zero_mul,zero_add]

theorem pivot_identity (r : ℝ) :
    feed J u n D b x - pivot J u n D x * r =
    b x + (∑ j ∈ D.erase x, J x j * solve J u n (D.erase x) (plusColumn J b x r) j) - u x*r := by
  rw [sum_subset (subset_univ (D.erase x)) (f := fun j =>
    J x j * solve J u n (D.erase x) (plusColumn J b x r) j)
    (fun _ _ hj => by rw [solve_out hj,mul_zero])] -- expand the sum
  have h (j : I) : solve J u n (D.erase x) (plusColumn J b x r) j =
      solve J u n (D.erase x) b j + solve J u n (D.erase x) (fun i => J i x) j * r :=
    solve_add r
  simp only [feed,pivot,h,mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
  ring

/-- A strict positive supersolution makes every pivot in the elimination
positive. The same operator bounds all subsolutions, for any source. -/
theorem solve_trap (hJ : ∀ i j, 0 ≤ J i j) (h₀ : ∀ i, J i i = 0)
    (hn : D.card ≤ n) (hw : ∀ i ∈ D, 0 < w i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i ∈ D, b i + ∑ j ∈ D, J i j*w j < u i*w i) :
    ∀ x ∈ D, solve J u n D b x ≤ w x ∧
      ∀ f c : I → ℝ, (∀ i ∈ D, u i*f i ≤ c i + ∑ j ∈ D, J i j*f j) →
        f x ≤ solve J u n D c x := by
  induction n generalizing D b with
  | zero =>
    intro x hx
    have := card_pos.mpr ⟨x,hx⟩
    omega
  | succ n ih =>
    intro x hx
    have hc : (D.erase x).card ≤ n := by rw [card_erase_of_mem hx]; omega
    have hp := hw x hx
    have h₁ := ih (D := D.erase x) (b := plusColumn J b x (w x)) hc
      (fun i hi => hw i (mem_of_mem_erase hi))
      (fun i => add_nonneg (hb _) (mul_nonneg (hJ _ _) hp.le))
      (fun i hi => by rw [← erase_row hx]; exact hs i (mem_of_mem_erase hi))
    have h₂ : feed J u n D b x < pivot J u n D x * w x := by
      apply sub_neg.mp
      rw [pivot_identity]
      have he := hs x hx
      rw [erase_diag hx (h₀ x)] at he
      exact sub_neg.mpr (lt_of_le_of_lt
        (add_le_add_right (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (h₁ i hi).1 (hJ x i)) _) he)
    have h₃ : 0 < pivot J u n D x :=
      pos_of_mul_pos_left ((feed_nn hJ hb).trans_lt h₂) hp.le
    rw [solve_in hx,max_eq_left h₃.le]
    refine ⟨(div_le_iff₀' h₃).mpr h₂.le,?_⟩
    intro f c h
    have hh := h x hx
    rw [erase_diag hx (h₀ x)] at hh
    rw [solve_in hx,max_eq_left h₃.le,le_div_iff₀' h₃]
    apply sub_nonneg.mp
    rw [pivot_identity]
    refine sub_nonneg.mpr (hh.trans (add_le_add_right
      (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hJ x i)) _))
    apply (h₁ i hi).2
    intro j hj
    rw [← erase_row hx]
    exact h j (mem_of_mem_erase hj)

end DirtyBH.Barrier
