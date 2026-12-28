module

public import DirtyBH.BothMarks

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Wire


variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {D : Finset I}

theorem both_generator (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (hJ : ∀ i j, 0 ≤ J i j) :
    Apply D (first (shiftH v μ J) + other (shiftH v μ J)) (bothMarks D J) := by
  have h₁ : Apply D (∑ i, (first (localV i (v i - μ)) + other (localV i (v i - μ)))) 0 := by
    simpa only [sum_const_zero] using
      Apply.sum (G := fun _ => 0) univ (fun i _ => onsite (D := D) i (v i - μ))
  have h₂ : Apply D (∑ i, ∑ j, (first (J i j • hop i j) +
      other (J i j • hop i j))) (bothMarks D J) :=
    Apply.sum _ fun i _ => Apply.sum _ fun j _ => both_weight hJ i j
  simp only [sum_add_distrib, ← first_sum, ← other_sum,diagonal_sum] at h₁ h₂
  have eq (J : I → I → ℝ) : shiftH v μ J =
      shift v μ • (1 : Mat I) - diagonal (diagE v μ) + ∑ i, ∑ j, J i j • hop i j := by
    unfold shiftH ham; abel
  have hh := Apply.add h₁ h₂
  rw [zero_add,add_add_add_comm] at hh
  simpa only [eq,first,other,add_kronecker,kronecker_add] using hh


open scoped Matrix.Norms.Operator

theorem both_thermal (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    {u : ℝ} (hu : 0 ≤ u) :
    let H := ham v μ J
    let K := ham v μ J
    Apply D (hot H K u) (markTime H K (bothMarks D J) u) := by
  have h := both_generator (D := D) v μ J hJ
  let H := ham v μ J
  let K := ham v μ J
  have eq : first (shiftH v μ J) + other (shiftH v μ J) =
      (2*shift v μ) • (1 : Twin I) + gen H K := by
    have ef (A B : Mat I) : first (A-B) = first A - first B := map_sub firstMap A B
    have eo (A B : Mat I) : other (A-B) = other A - other B := map_sub otherMap A B
    unfold shiftH
    rw [ef,eo]
    simp only [gen,first,other,smul_kronecker,kronecker_smul,one_kronecker_one,two_mul,add_smul,H,K]
    abel
  rw [eq] at h
  have hh := Apply.shifted h hu
  unfold insertHeat at hh
  simp_rw [exp_gen] at hh
  exact hh


theorem both_expand (H K : Mat I) (D : Finset I) (J : I → I → ℝ) (β u : ℝ) (x y : I) :
    crossing H K (bothMarks D J) β u x y =
      ∑ i, ∑ j, if across D i j then J i j * rawConv H K β u x y i j else 0 := by
  change crossMap H K β u x y (bothMarks D J) = _
  simp only [bothMarks,map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rw [map_smul,smul_eq_mul]; exact congrArg (_ * ·) (expand_pair ..)
  · exact map_zero _

end DirtyBH.Wire
