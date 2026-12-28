module

public import DirtyBH.Word

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

/-- A real, orthonormal energy basis with definite occupation number in each column. -/
structure Basis (H : Mat I) where
  U : (Mat I)ˣ
  e : Conf I → ℝ
  q : Conf I → ℝ
  orth : ↑U⁻¹ = (U.val)ᵀ
  form : H = ↑U * diagonal e * ↑U⁻¹
  sector : ∀ m i, U.val m i ≠ 0 → mass m = q i

def costH (H : Mat I) := ∑ m, ∑ n, |H m n|

theorem cost_nn (H : Mat I) : 0 ≤ costH H :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem cost_row (H : Mat I) (m : Conf I) : ∑ n, |H m n| ≤ costH H :=
  single_le_sum (f := fun m => ∑ n, |H m n|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ m)

variable {U : (Mat I)ˣ} {z : Conf I → ℝ} {b : ℝ}

theorem diagonal_bound (hc : Commute (total I) H)
    (hf : (H + b • total I)*U.val = U.val * diagonal z)
    {m i : Conf I} (hm : U.val m i ≠ 0) :
    |z i - b * mass m| ≤ costH H := by
  classical
  let S := univ.filter (fun n : Conf I => mass n = mass m)
  have h : m ∈ S := by simp [S]
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun y => |U.val y i|) ⟨m,h⟩
  have hx' := (mem_filter.mp hx).2
  have hp : 0 < |U.val x i| := (abs_pos.mpr hm).trans_le (hmax m h)
  have he := congrArg (fun A : Mat I => A x i) hf
  rw [add_mul,smul_mul_assoc,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,total,diagonal_mul,
    mul_diagonal,hx'] at he
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_mul,show (z i - b * mass m) * U.val x i = (H * U.val) x i by linarith only [he],
    Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (cost_row H x) hp.le))
  rw [Finset.sum_mul]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : H x y = 0
  · simp [hy]
  have hh := congrArg (fun A : Mat I => A x y) hc.eq
  rw [total,diagonal_mul,mul_diagonal,mul_comm (H x y)] at hh
  have hs : y ∈ S := mem_filter.mpr ⟨mem_univ _,(mul_right_cancel₀ hy hh).symm.trans hx'⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hmax _ hs) (abs_nonneg _)

theorem same_charge (hc : Commute (total I) H)
    (hf : (H + (2*costH H+1) • total I)*U.val = U.val * diagonal z)
    {m n i : Conf I} (hm : U.val m i ≠ 0) (hn : U.val n i ≠ 0) :
    mass m = mass n := by
  obtain ⟨a,ha⟩ := mass_int m
  obtain ⟨b,hb⟩ := mass_int n
  have h₁ := abs_le.mp (diagonal_bound hc hf hm)
  have h₂ := abs_le.mp (diagonal_bound hc hf hn)
  have hp : 0 < 2*costH H+1 := by linarith [cost_nn H]
  rcases lt_trichotomy a b with h|h|h
  · have h' : mass m+1 ≤ mass n := by rw [ha,hb]; exact_mod_cast (show a+1≤b by omega)
    linarith only [h₁.2,h₂.1,mul_le_mul_of_nonneg_left h' hp.le]
  · rw [ha,hb,h]
  · have h' : mass n+1 ≤ mass m := by rw [ha,hb]; exact_mod_cast (show b+1≤a by omega)
    linarith only [h₁.1,h₂.2,mul_le_mul_of_nonneg_left h' hp.le]

theorem column_ne (U : (Mat I)ˣ) (i : Conf I) : ∃ m, U.val m i ≠ 0 := by
  by_contra! h
  have e := congrArg (fun A : Mat I => A i i) U.inv_val
  simp [Matrix.mul_apply,h] at e

theorem resolved (hs : Hᵀ = H) (hc : Commute (total I) H) : Nonempty (Basis H) := by
  let b := 2*costH H+1
  have hh : (H + b • total I)ᵀ = H + b • total I := by
    rw [transpose_add,hs,transpose_smul,total,diagonal_transpose]
  obtain ⟨U,z,hu,hz⟩ := decompose hh
  have hf : (H + b • total I)*U.val = U.val * diagonal z := by simp [hz,mul_assoc]
  choose m hm using column_ne U
  let q := fun i => mass (m i)
  have hq (x i) (hx : U.val x i ≠ 0) : mass x = q i := same_charge hc hf hx (hm i)
  have he : H*U.val = U.val * diagonal (fun i => z i - b*q i) := by
    ext x i
    have e := congrArg (fun A : Mat I => A x i) hf
    rw [add_mul,smul_mul_assoc,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,total,diagonal_mul,
      mul_diagonal] at e
    rw [mul_diagonal]
    by_cases h : U.val x i = 0
    · simpa [h] using e
    · rw [hq _ _ h] at e
      linarith only [e]
  exact ⟨⟨U,fun i => z i - b*q i,q,hu,by rw [← he,mul_assoc]; simp,hq⟩⟩

end DirtyBH.Res
