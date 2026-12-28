module

public import DirtyBH.Calibration

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Mobility
variable {v : I → ℝ} {B : Basis (ham v μ J)} {i : Conf I}

theorem local_cost (x p q : I) :
    hop x x * hop p q - (lower x)ᵀ * hop p q * lower x =
    if p = x then hop x q else 0 := by
  have hc : lower q * lower x = lower x * lower q := by
    by_cases h : q = x
    · rw [h]
    exact (bit_comm h false false).eq
  by_cases h : p = x
  · subst p
    have hh : (lower x)ᵀ * (lower x)ᵀ = 0 := by
      rw [← transpose_mul,lower_sq,transpose_zero]
    have he := congrArg (fun A : Mat I => (lower x)ᵀ*A) (anticom x)
    rw [Matrix.mul_add,← mul_assoc,← mul_assoc (lower x)ᵀ (lower x)ᵀ,hh,zero_mul,add_zero,
      mul_one] at he
    rw [ite_eq_left rfl,hop,hop,← mul_assoc _ (lower x)ᵀ,he,← mul_assoc (lower x)ᵀ,hh,
      zero_mul,zero_mul,sub_zero]
  · have h' : lower x * (lower p)ᵀ = (lower p)ᵀ * lower x := by
      rw [upper_eq]
      exact (bit_comm (Ne.symm h) false true).eq
    simp only [hop,mul_assoc,h,ite_false]
    rw [← mul_assoc (lower x) (lower p)ᵀ,h',mul_assoc,hc,sub_self]

theorem remove_identity (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (x : I) :
    (lower x)ᵀ * ham v μ J * lower x =
    hop x x * ham v μ J - (v x-μ) • hop x x + ∑ y, J x y • hop x y := by
  let f := fun y => v y-μ
  have e : diagonal (diagE v μ) = Optics.field f := by simp [Optics.field,diagE,f]
  have h₁ := congrArg (fun A : Mat I => (lower x)ᵀ * A) (Optics.field_comm f x)
  rw [← mul_assoc,Matrix.mul_add,← mul_assoc,mul_smul_comm] at h₁
  have h₂ : hop x x * Optics.field f = (lower x)ᵀ * Optics.field f * lower x +
      (v x-μ) • hop x x := h₁
  have h₃ : hop x x * (∑ p, ∑ q, J p q • hop p q) -
      (lower x)ᵀ * (∑ p, ∑ q, J p q • hop p q) * lower x =
      ∑ y, J x y • hop x y := by
    simp only [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib,mul_smul_comm,smul_mul_assoc,
      ← smul_sub,local_cost]
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp
    · intro p _ hp; simp [hp]
  rw [ham,e,mul_sub,sub_mul,mul_sub,h₂]
  rw [← h₃]
  abel

end DirtyBH.Res
