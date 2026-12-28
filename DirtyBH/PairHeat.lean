module

public import DirtyBH.Generator
public import DirtyBH.Shift

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open scoped Matrix.Norms.Operator
open NormedSpace

variable {I : Type} [Fintype I] [DecidableEq I] {D : Finset I}

def gen (H K : Mat I) := -(first H + other K)

def hot (H K : Mat I) (u : ℝ) := heat H u ⊗ₖ heat K u

def markTime (H K : Mat I) (B : Twin I) (u : ℝ) :=
  ∫ x in (0:ℝ)..u, hot H K (u-x) * B * hot H K x

def firstMap : Mat I →+* Twin I where
  toFun := first
  map_one' := one_kronecker_one
  map_zero' := by simp [first]
  map_add' A B := add_kronecker A B _
  map_mul' := first_mul

def otherMap : Mat I →+* Twin I where
  toFun := other
  map_one' := one_kronecker_one
  map_zero' := by simp [other]
  map_add' A B := kronecker_add _ A B
  map_mul' := other_mul

theorem first_exp (H : Mat I) : first (exp H) = exp (first H) := by
  refine NormedSpace.map_exp firstMap ?_ _
  apply continuous_matrix
  intro i j
  change Continuous fun X : Mat I => X i.1 j.1 * (1:Mat I) i.2 j.2
  exact (continuous_id.matrix_elem _ _).mul continuous_const

theorem other_exp (H : Mat I) : other (exp H) = exp (other H) := by
  refine NormedSpace.map_exp otherMap ?_ _
  apply continuous_matrix
  intro i j
  change Continuous fun X : Mat I => (1:Mat I) i.1 j.1 * X i.2 j.2
  exact continuous_const.mul (continuous_id.matrix_elem _ _)

theorem exp_gen (H K : Mat I) (u : ℝ) : exp (u • gen H K) = hot H K u := by
  have h (A B : Mat I) : Commute (first A) (other B) := by
    show first A * other B = other B * first A
    simp [first,other,← mul_kronecker_mul]
  have he : u • gen H K = first ((-u) • H) + other ((-u) • K) := by
    unfold gen first other
    rw [smul_kronecker,kronecker_smul,← smul_add, neg_smul, smul_neg]
  rw [he,Matrix.exp_add_of_commute _ _ (h _ _),← first_exp,← other_exp,both]
  rfl

theorem thermal (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    {u : ℝ} (hu : 0 ≤ u) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    Apply D (hot H K u) (markTime H K (mark D J) u) := by
  have h := generator (D := D) v μ J hJ
  let H := ham v μ J
  let K := ham v μ (restrictJ D J)
  have eq : first (shiftH v μ J) + other (shiftH v μ (restrictJ D J)) =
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

end DirtyBH.Wire
