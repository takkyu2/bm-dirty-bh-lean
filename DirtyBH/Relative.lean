module

public import DirtyBH.SourceSum

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : I → ℝ} {i j : Conf I} {B : Basis (ham v μ J)} {E u : ℝ}

theorem Cross.sandwich (h : Cross B i j) (hJ : ∀ i j, 0 ≤ J i j) (x : I) (hu : 0 ≤ u) :
    let T := hot0 (ham v μ J) (B.e i) u
    let ρ := source B x i j
    let m := density B x i + density B x j
    |greens B T x j - greens B T x i| ≤ ρ^2 ∧
    |ρ * qPlus B T x i j * 2 - (greens B T x i + greens B T x j)*ρ^2| ≤ ρ^2 * m ∧
    |ρ * qMinus B T x i j * 2 - (removeGreen B T x i + removeGreen B T x j)*ρ^2| ≤
      ρ^2 * m := by
  have hp := B.permitted_bottom hJ h.low
  have ht := hot0_permitted hJ v μ (B.e i) hu
  obtain ⟨ha,hb⟩ := B.absorb (B.e i) u
  exact ⟨h.green hp ht hot0_jump ha hb x,h.plus hp ht ha hb x,h.minus hp ht ha hb x⟩

theorem removal_bound {H : Mat I} (A : Basis H) (x : I)
    (h : ∀ k, E ≤ A.e k) (hu : 0 ≤ u) (l : Conf I) :
    removeGreen A (hot0 H E u) x l ∈ Set.Icc (0:ℝ) (density A x l) := by
  rw [removal_sum,← source_in]
  exact ⟨sum_nonneg fun _ _ => by positivity,sum_le_sum fun k _ =>
    mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (sub_nonneg.mpr (h k))))⟩

theorem compare_mid {ρ q a b m : ℝ} (hp : ρ ≠ 0)
    (h : |ρ*q*2-(a+b)*ρ^2| ≤ ρ^2*m) :
    |q/ρ*2-(a+b)| ≤ m := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hp)
  rw [← abs_of_nonneg (sq_nonneg ρ),← abs_mul]
  rw [abs_of_nonneg (sq_nonneg ρ),show ρ^2*(q/ρ*2-(a+b)) = ρ*q*2-(a+b)*ρ^2 by field_simp]
  exact h

/-- The error below is controlled after division by the transfer amplitude. -/
theorem Cross.relative (h : Cross B i j) (hJ : ∀ i j, 0 ≤ J i j) (x : I)
    (hp : source B x i j ≠ 0) (hu : 0 ≤ u) :
    let T := hot0 (ham v μ J) (B.e i) u
    let ρ := source B x i j
    let m := density B x i + density B x j
    |qPlus B T x i j/ρ - greens B T x i| ≤ (m+ρ^2)/2 ∧
    |qMinus B T x i j/ρ| ≤ m := by
  obtain ⟨hg,hp',hm⟩ := h.sandwich hJ x hu
  have ha := abs_le.mp (compare_mid hp hp')
  have hb := abs_le.mp hg
  have hc := abs_le.mp (compare_mid hp hm)
  have hd := removal_bound B x h.low hu i
  have he := removal_bound B x h.low hu j
  dsimp only
  constructor
  · rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  · rw [abs_le]
    constructor <;> linarith only [hc.1,hc.2,hd.1,hd.2,he.1,he.2]

end DirtyBH.Res
