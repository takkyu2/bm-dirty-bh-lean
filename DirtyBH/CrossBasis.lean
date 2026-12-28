module

public import DirtyBH.ColdWire

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {B : Basis H} {i j : Conf I} {E u : ℝ}

/-- Two consecutive charges minimizing the same shifted Hamiltonian. -/
structure Cross (B : Basis H) (i j : Conf I) : Prop where
  next : B.q j = B.q i + 1
  eq : B.e j = B.e i
  low : ∀ k, B.e i ≤ B.e k
  rest : ∀ k, B.e k = B.e i → k = i ∨ k = j

theorem Cross.ne (h : Cross B i j) : i ≠ j := by
  intro he
  have hh := h.next
  rw [he] at hh
  linarith

theorem trace_rotate (U : (Mat I)ˣ) (A : Mat I) : trace (rotate U A) = trace A := by
  rw [rotate,trace_mul_cycle]
  simp

theorem Basis.split (B : Basis H) (d : Conf I → ℝ) (A : Mat I) :
    trace (B.U.val * diagonal d * (↑B.U⁻¹ : Mat I) * A) = ∑ k, d k * rotate B.U A k k := by
  rw [mul_assoc,mul_assoc,trace_mul_comm (B.U.val),mul_assoc]
  simp only [trace,diag_apply,diagonal_mul,rotate]

theorem Cross.tr (h : Cross B i j) (A : Mat I) :
    trace (B.bottom (B.e i) * A) = rotate B.U A i i + rotate B.U A j j := by
  classical
  rw [Basis.bottom,B.split,← sum_subset (subset_univ ({i,j} : Finset _))]
  · simp [h.ne,h.eq]
  · intro k _ hk
    have hh : B.e k ≠ B.e i := fun he => hk (by simpa using h.rest _ he)
    simp [hh]

theorem Cross.two (h : Cross B i j) : trace (B.bottom (B.e i)) = 2 := by
  simpa [rotate,show (1:ℝ)+1=2 by norm_num] using h.tr 1

theorem Basis.prod (B : Basis H) (d f : Conf I → ℝ) :
    B.U.val * diagonal d * (↑B.U⁻¹ : Mat I) * (B.U.val * diagonal f * (↑B.U⁻¹ : Mat I)) =
      B.U.val * diagonal (fun k => d k * f k) * (↑B.U⁻¹ : Mat I) := by
  rw [← diagonal_mul_diagonal]
  simp [mul_assoc]
  rw [← mul_assoc,diagonal_mul_diagonal]

theorem Basis.project (B : Basis H) (E : ℝ) :
    B.bottom E * B.bottom E = B.bottom E := by
  classical
  rw [Basis.bottom,B.prod]
  congr 3
  funext k
  split <;> simp

theorem Basis.absorb (B : Basis H) (E u : ℝ) :
    B.bottom E * hot0 H E u = B.bottom E ∧ hot0 H E u * B.bottom E = B.bottom E := by
  classical
  rw [hot0_form B,Basis.bottom,B.prod,B.prod]
  constructor <;> congr 3 <;> funext k <;> by_cases hk : B.e k = E <;> simp [hk]

end DirtyBH.Res
