module

public import DirtyBH.TwoModes
public import DirtyBH.Strand

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {i j : Conf I} {T : Mat I} {B : Basis H}

theorem Cross.lines (h : Cross B i j) (x : I) :
    let P := B.bottom (B.e i)
    trace (P * lower x * P * (lower x)ᵀ) = source B x i j ^ 2 := by
  dsimp only
  rw [h.off _ (show jump (-1) (lower x) from bit_jump x false),rotate_trans B.orth,transpose_apply,sq]
  rfl

theorem Cross.green (h : Cross B i j) (hp : permitted (B.bottom (B.e i)))
    (ht : permitted T) (ht' : jump 0 T)
    (ha : B.bottom (B.e i)*T = B.bottom (B.e i)) (hb : T*B.bottom (B.e i) = B.bottom (B.e i))
    (x : I) : |greens B T x j - greens B T x i| ≤ source B x i j ^ 2 := by
  let A := lower x * T * (lower x)ᵀ
  have hA : jump 0 A := by
    have hh : jump (-1) (lower x) := bit_jump x false
    have hh' : jump 1 (lower x)ᵀ := bit_jump x true
    simpa using (hh.mul ht').mul hh'
  have h' := pt_g hp ht (B.project _) ha hb x
  let P := B.bottom (B.e i)
  change |trace (P * lower x * T * (lower x)ᵀ * P * lower x * T * (lower x)ᵀ) * trace P -
    trace (P * lower x * T * (lower x)ᵀ) * trace (P * lower x * T * (lower x)ᵀ)| ≤ _ at h'
  have hh : P * lower x * T * (lower x)ᵀ = P * A := by simp only [A,mul_assoc]
  have hh' : P * A * P * lower x * T * (lower x)ᵀ = P * A * P * A := by simp only [A,mul_assoc]
  rw [hh,hh',h.diag _ hA,h.two,h.tr,h.lines x] at h'
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [sq_abs]
  change (rotate B.U A j j - rotate B.U A i i)^2 ≤ _
  linarith only [(abs_le.mp h').2]

def qPlus (B : Basis H) (T : Mat I) (x : I) (i j : Conf I) :=
  rotate B.U (hop x x * T * (lower x)ᵀ) j i

def qMinus (B : Basis H) (T : Mat I) (x : I) (i j : Conf I) :=
  rotate B.U ((lower x)ᵀ * T * hop x x) j i

def removeGreen (B : Basis H) (T : Mat I) (x : I) (i : Conf I) :=
  rotate B.U ((lower x)ᵀ * T * lower x) i i

theorem Cross.plus (h : Cross B i j) (hp : permitted (B.bottom (B.e i)))
    (ht : permitted T)
    (ha : B.bottom (B.e i)*T = B.bottom (B.e i)) (hb : T*B.bottom (B.e i) = B.bottom (B.e i))
    (x : I) :
    let ρ := source B x i j
    |ρ * qPlus B T x i j * 2 - (greens B T x i + greens B T x j)*ρ^2| ≤
      ρ^2 * (density B x i + density B x j) := by
  let P := B.bottom (B.e i)
  let R := (lower x)ᵀ
  have hf : jump (-1) (lower x) := bit_jump x false
  have h' := pt_1 hp ht (B.project _) ha hb x
  dsimp only at h'
  rw [show P * lower x * P * R * lower x * T * R =
        P * lower x * P * (hop x x * T * R) by simp only [hop,R,mul_assoc],
    show P * lower x * T * R = P * (lower x * T * R) by simp only [mul_assoc],
    show P * R * lower x = P * hop x x by rw [mul_assoc]; rfl,
    h.off _ hf,h.two,h.tr,h.lines x,h.tr] at h'
  exact h'

theorem Cross.minus (h : Cross B i j) (hp : permitted (B.bottom (B.e i)))
    (ht : permitted T)
    (ha : B.bottom (B.e i)*T = B.bottom (B.e i)) (hb : T*B.bottom (B.e i) = B.bottom (B.e i))
    (x : I) :
    let ρ := source B x i j
    |ρ * qMinus B T x i j * 2 - (removeGreen B T x i + removeGreen B T x j)*ρ^2| ≤
      ρ^2 * (density B x i + density B x j) := by
  let P := B.bottom (B.e i)
  let R := (lower x)ᵀ
  have hf : jump (-1) (lower x) := bit_jump x false
  have h' := pt_0 hp ht (B.project _) ha hb x
  dsimp only at h'
  rw [show P * lower x * P * R * T * R * lower x =
        P * lower x * P * (R * T * hop x x) by simp only [hop,R,mul_assoc],
    show P * R * T * lower x = P * (R * T * lower x) by simp only [mul_assoc],
    show P * R * lower x = P * hop x x by rw [mul_assoc]; rfl,
    h.off _ hf,h.two,h.tr,h.lines x,h.tr] at h'
  exact h'

end DirtyBH.Res
