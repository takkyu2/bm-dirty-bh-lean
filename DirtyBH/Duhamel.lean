module

public import DirtyBH.Exponential

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open scoped Matrix.Norms.Operator
open NormedSpace intervalIntegral

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Directional derivative insertion, in the time order of matrix products. -/
def insertHeat (A B : Sq α) (u x : ℝ) := exp ((u-x) • A) * B * exp (x • A)

def blockOff : Sq (α ⊕ α) →L[ℝ] Sq α where
  toFun X := X.toBlocks₁₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_matrix fun i j => continuous_id.matrix_elem (Sum.inl i) (Sum.inr j)

omit [Fintype α] [DecidableEq α] in
theorem tri_scale (A B : Sq α) (x : ℝ) : x • tri A B = tri (x • A) (x • B) := by
  simp [tri,fromBlocks_smul]

theorem tri_diff (A B : Sq α) (u x : ℝ) :
    HasDerivAt (fun z : ℝ => blockOff (exp ((u-z) • tri A 0) * exp (z • tri A B)))
      (insertHeat A B u x) x := by
  have h₁ := (hasDerivAt_exp_smul_const (tri A 0) (u-x)).scomp x ((hasDerivAt_id' x).const_sub u)
  have h₂ := hasDerivAt_exp_smul_const' (tri A B) x
  convert blockOff.hasFDerivAt.comp_hasDerivAt x (h₁.mul h₂) using 1
  all_goals try rfl
  simp only [Function.comp_apply,neg_one_smul,neg_mul,mul_assoc,← mul_sub,
    neg_add_eq_sub, ← sub_mul]
  erw [tri_scale,tri_scale,tri_exp,tri_exp]
  have he : tri A B - tri A 0 = fromBlocks (0 : Sq α) B (0 : Sq α) (0 : Sq α) := by
    rw [sub_eq_iff_eq_add]; simp [tri,fromBlocks_add]
  erw [he]
  unfold tri
  rw [fromBlocks_multiply,fromBlocks_multiply]
  simp only [mul_zero,zero_mul,zero_add,add_zero]
  rw [insertHeat, mul_assoc]
  rfl

theorem exp_cont (A : Sq α) : Continuous fun x : ℝ => exp (x • A) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_exp_smul_const A x).continuousAt

theorem inserted_cont (A B : Sq α) (u : ℝ) : Continuous (insertHeat A B u) :=
  (((exp_cont A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (exp_cont A)

theorem no_off (A : Sq α) : offExp A 0 = 0 := by
  have h (n : ℕ) : multi A 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [multi,ih]
  have hp (n : ℕ) : offPol A 0 n = 0 := by simp [offPol,h]
  exact tendsto_nhds_unique (off_lim A 0) (by rw [funext hp]; exact tendsto_const_nhds)

theorem duhamel (A B : Sq α) (u : ℝ) :
    offExp (u • A) (u • B) = ∫ x in (0:ℝ)..u, insertHeat A B u x := by
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => tri_diff A B u x)
    ((inserted_cont A B u).intervalIntegrable _ _)]
  simp only [sub_self,sub_zero,zero_smul,exp_zero,mul_one,one_mul,tri_scale,smul_zero,tri_exp,no_off]
  change _ = _ - (0 : Sq α)
  rw [sub_zero]; rfl

variable {I : Type} [Fintype I] [DecidableEq I] {D : Finset I} {A B : Twin I}

theorem Apply.transfer (h : Apply D A B) {u : ℝ} (hu : 0 ≤ u) :
    Apply D (NormedSpace.exp (u • A)) (∫ x in (0:ℝ)..u, insertHeat A B u x) := by
  rw [← duhamel]
  exact (Apply.scale hu h).exp

end DirtyBH.Wire
