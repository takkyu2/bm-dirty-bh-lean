module

public import DirtyBH.Sparse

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

theorem guard_side (g : Sparse J) (h : y ∈ mates J x) (hy : 0 < u y) :
    guardAt J u y ≤ risk (u y)*side J u x y/850 := by
  rw [risk,clip,ite_eq_left hy]
  rcases le_total (u y) (1/3400) with hl|hl
  · rw [max_eq_right hl]
    refine (min_le_left _ _).trans ?_
    linarith only [side_ge J u x y]
  rw [max_eq_left hl]
  refine (min_le_right _ _).trans ?_
  rw [← add_sum_erase _ _ (g.back h),side]
  have hx := weight_range (u x)
  field_simp
  linarith

theorem guard_valid (g : Sparse J) (hs : ∀ i ∈ D, ¬obstacle J u i)
    (x : I) (hx : x ∈ D) :
    0 + ∑ j ∈ D, edgeScale J x j*guardAt J u j < u x*guardAt J u x := by
  have hp (i : I) (hi : i ∈ D) : 0 < u i :=
    lt_of_le_of_lt (burden_nn _ _ _) (lt_of_not_ge (hs i hi))
  have hu := hp x hx
  have he : (∑ j ∈ D, edgeScale J x j*guardAt J u j) =
      (∑ j ∈ mates J x, if j ∈ D then guardAt J u j else 0)/850 := by
    rw [← edge_sum]
    simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [zero_add,he,guardAt, mul_min_of_nonneg _ _ hu.le,lt_min_iff]
  constructor
  · rw [mul_one]
    have h : burden J u x < u x := lt_of_not_ge (hs x hx)
    refine lt_of_le_of_lt ?_ h
    unfold burden
    rw [show ∀ a : ℝ, a/850^2 = (a/850)/850 from fun _ => by ring]
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 850)
    rw [sum_div]
    refine sum_le_sum fun i hi => ?_
    split
    · next hi' => exact guard_side g hi (hp i hi')
    · exact div_nonneg (mul_nonneg (risk_nn _) (zero_le_one.trans (side_ge ..))) (by norm_num)
  · have hh : (∑ j ∈ mates J x, if j ∈ D then guardAt J u j else 0) ≤
        ∑ j ∈ mates J x, weight (u j) := by
      refine sum_le_sum fun j _ => ?_
      split
      · next hj => exact guard_le g (hp j hj)
      · exact weight_nn _
    field_simp
    linarith

theorem comparison (g : Sparse J) (hs : ∀ i ∈ D, ¬obstacle J u i)
    (hx : x ∈ D) (hf : ∀ i ∈ D, u i*f i ≤ b i + ∑ j ∈ D, edgeScale J i j*f j) :
    f x ≤ solve (edgeScale J) u D.card D b x := by
  have hw (i : I) (hi : i ∈ D) : 0 < guardAt J u i :=
    guard_pos ((burden_nn _ _ _).trans_lt (lt_of_not_ge (hs i hi)))
  have hz : ∀ i, edgeScale J i i = 0 := by simp [edgeScale,g.self]
  exact (solve_trap (edgeScale_nn _) hz le_rfl hw (b := fun _ => 0) (fun _ => le_rfl)
    (guard_valid g hs) x hx).2 f b hf

end DirtyBH.Barrier
