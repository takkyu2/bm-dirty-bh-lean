module

public import DirtyBH.Risk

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

/-- The directed neighbor lists have no repeated vertices. -/
structure Sparse (J : I → I → ℝ) : Prop where
  self : ∀ i, J i i = 0
  sym : ∀ i j, J i j = J j i
  deg : ∀ i, (univ.filter (fun j => J i j ≠ 0)).card ≤ 4

def mates (J : I → I → ℝ) (i : I) := univ.filter (fun j => J i j ≠ 0)

omit [DecidableEq I] in
@[simp]
theorem mem_mates : y ∈ mates J x ↔ J x y ≠ 0 := by simp [mates]

omit [DecidableEq I] in
theorem Sparse.out (g : Sparse J) (x : I) : x ∉ mates J x := by simp [g.self]

omit [DecidableEq I] in
theorem Sparse.back (g : Sparse J) (h : y ∈ mates J x) : x ∈ mates J y := by
  rwa [mem_mates,g.sym,← mem_mates]

theorem Sparse.rest (g : Sparse J) (h : y ∈ mates J x) :
    ((mates J y).erase x).card ≤ 3 := by
  rw [card_erase_of_mem (g.back h)]
  have : (mates J y).card ≤ 4 := g.deg y
  omega

/-- A fixed scalar majorant for the normalized hopping. -/
def edgeScale (J : I → I → ℝ) (i j : I) : ℝ := if J i j ≠ 0 then 1/850 else 0

omit [Fintype I] [DecidableEq I] in
theorem edgeScale_nn (J : I → I → ℝ) (i j : I) : 0 ≤ edgeScale J i j := by
  unfold edgeScale
  split <;> norm_num

omit [DecidableEq I] in
theorem edge_sum (J : I → I → ℝ) (i : I) (f : I → ℝ) :
    ∑ j, edgeScale J i j*f j = (∑ j ∈ mates J i, f j)/850 := by
  simp only [edgeScale,ite_mul,zero_mul,← sum_filter,mates,← mul_sum]
  ring

def side (J : I → I → ℝ) (u : I → ℝ) (i j : I) :=
  1.01 + ∑ k ∈ (mates J j).erase i, weight (u k)

def burden (J : I → I → ℝ) (u : I → ℝ) (i : I) :=
  (∑ j ∈ mates J i, risk (u j)*side J u i j)/850^2

theorem side_ge (J : I → I → ℝ) (u : I → ℝ) (i j : I) : 1 ≤ side J u i j :=
  le_add_of_le_of_nonneg (by norm_num) (sum_nonneg fun _ _ => weight_nn _)

theorem burden_nn (J : I → I → ℝ) (u : I → ℝ) (i : I) : 0 ≤ burden J u i :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (risk_nn _)
    (zero_le_one.trans (side_ge ..))) (by norm_num)

def obstacle (J : I → I → ℝ) (u : I → ℝ) (i : I) := u i ≤ burden J u i

/-- A supersolution using two levels of the neighboring energy field. -/
def guardAt (J : I → I → ℝ) (u : I → ℝ) (i : I) :=
  min 1 ((0.01 + ∑ j ∈ mates J i, weight (u j))/(850*u i))

omit [DecidableEq I] in
theorem guard_pos (h : 0 < u x) : 0 < guardAt J u x :=
  lt_min one_pos (div_pos (add_pos_of_pos_of_nonneg (by norm_num)
    (sum_nonneg fun _ _ => weight_nn _)) (by positivity))

omit [DecidableEq I] in
theorem guard_le (g : Sparse J) (h : 0 < u x) : guardAt J u x ≤ weight (u x) := by
  have h₁ : (∑ j ∈ mates J x, weight (u j)) ≤ 4 := by
    refine (sum_le_sum (fun _ _ => weight_range _)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show (mates J x).card ≤ 4 from g.deg _)
  rw [weight,clip,ite_eq_left h]
  rcases le_total (u x) (4.01/850) with hl|hl
  · rw [max_eq_right hl,← mul_div_assoc,mul_one,div_self (by norm_num)]
    exact min_le_left _ _
  rw [max_eq_left hl,← mul_div_assoc,mul_one]
  refine (min_le_right _ _).trans ?_
  rw [div_le_div_iff₀ (by positivity) h]
  linarith only [mul_le_mul_of_nonneg_right h₁ h.le]

end DirtyBH.Barrier
