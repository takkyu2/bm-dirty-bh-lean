module

public import DirtyBH.Averaging

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Block

variable {I O K : Type} [Fintype I] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq O] [DecidableEq K]

open scoped Matrix.Norms.Operator
open NormedSpace

def L (e : I ⊕ O ≃ K) (i : I) := e (.inl i)
def R (e : I ⊕ O ≃ K) (j : O) := e (.inr j)

def dec (e : I ⊕ O ≃ K) : Conf K ≃ Conf I × Conf O :=
  (e.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def splitM (e : I ⊕ O ≃ K) := Matrix.reindexAlgEquiv ℝ ℝ (dec e)

variable (e : I ⊕ O ≃ K)

theorem split_apply (A : Mat K) (m n : Conf K) :
    splitM e A (dec e m) (dec e n) = A m n := by
  change A ((dec e).symm (dec e m)) ((dec e).symm (dec e n)) = _
  simp

theorem split_tr (A : Mat K) : trace (splitM e A) = trace A :=
  (dec e).symm.sum_comp (fun m => A m m)

theorem split_exp (A : Mat K) : splitM e (exp A) = exp (splitM e A) := by
  apply NormedSpace.map_exp
  exact continuous_matrix fun i j => continuous_id.matrix_elem ((dec e).symm i) ((dec e).symm j)

theorem split_transpose (A : Mat K) : splitM e Aᵀ = (splitM e A)ᵀ := rfl

theorem split_lower (i : I) :
    splitM e (lower (L e i)) = lower i ⊗ₖ (1 : Mat O) := by
  ext m n
  obtain ⟨m,rfl⟩ := (dec e).surjective m
  obtain ⟨n,rfl⟩ := (dec e).surjective n
  have hi : Function.Injective (L e) := e.injective.comp Sum.inl_injective
  have hj : L e i ∉ Set.range (R e) := by
    rintro ⟨j,h⟩
    cases e.injective h
  have h : n = Function.update m (L e i) true ↔
      n ∘ L e = Function.update (m ∘ L e) i true ∧ n ∘ R e = m ∘ R e := by
    rw [← (dec e).injective.eq_iff, Prod.ext_iff]
    change (n ∘ L e = Function.update m (L e i) true ∘ L e ∧
      n ∘ R e = Function.update m (L e i) true ∘ R e) ↔ _
    rw [Function.update_comp_eq_of_injective _ hi,
      Function.update_comp_eq_of_notMem_range _ _ hj]
  rw [split_apply,kroneckerMap_apply,Matrix.one_apply]
  change lower (L e i) m n = lower i (m ∘ L e) (n ∘ L e) * (if m ∘ R e = n ∘ R e then 1 else 0)
  simp only [lower,h,Function.comp_apply,← and_assoc]
  by_cases hr : m ∘ R e = n ∘ R e
  · simp [hr.symm]
  · simp [hr,Ne.symm hr]

theorem split_upper (i : I) :
    splitM e (lower (L e i))ᵀ = (lower i)ᵀ ⊗ₖ (1 : Mat O) := by
  rw [split_transpose,split_lower]
  change (lower i)ᵀ ⊗ₖ (1 : Mat O)ᵀ = _
  rw [transpose_one]

theorem split_hop (i j : I) : splitM e (hop (L e i) (L e j)) = hop i j ⊗ₖ (1 : Mat O) := by
  rw [hop,map_mul,split_upper,split_lower,← mul_kronecker_mul,one_mul]
  rfl

theorem split_diag (v : K → ℝ) (μ : ℝ) :
    splitM e (diagonal (diagE v μ)) =
      (diagonal (diagE (v ∘ L e) μ) ⊗ₖ (1 : Mat O)) +
      ((1 : Mat I) ⊗ₖ diagonal (diagE (v ∘ R e) μ)) := by
  rw [← Matrix.diagonal_one,← Matrix.diagonal_one,diagonal_kronecker_diagonal,
    diagonal_kronecker_diagonal,diagonal_add]
  ext m n
  obtain ⟨m,rfl⟩ := (dec e).surjective m
  obtain ⟨n,rfl⟩ := (dec e).surjective n
  rw [split_apply,diagonal_apply,diagonal_apply]
  simp only [(dec e).injective.eq_iff]
  split
  · rw [diagE,← e.sum_comp (fun k => (v k - μ) * pop m k),Fintype.sum_sum_type]
    simp only [mul_one,one_mul]
    rfl
  · rfl

open Wire

def liftL (O : Type) [Fintype O] [DecidableEq O] :
    Mat I →+* Sq (Conf I × Conf O) where
  toFun A := A ⊗ₖ (1:Mat O)
  map_one' := one_kronecker_one
  map_zero' := by simp
  map_add' A B := add_kronecker A B _
  map_mul' := by intro A B; rw [← mul_kronecker_mul,one_mul]

def liftR (I : Type) [Fintype I] [DecidableEq I] :
    Mat O →+* Sq (Conf I × Conf O) where
  toFun A := (1:Mat I) ⊗ₖ A
  map_one' := one_kronecker_one
  map_zero' := by simp
  map_add' A B := kronecker_add _ A B
  map_mul' := by intro A B; rw [← mul_kronecker_mul,one_mul]

theorem factor_exp (A : Mat I) (B : Mat O) :
    exp ((A ⊗ₖ (1:Mat O)) + ((1:Mat I) ⊗ₖ B)) = exp A ⊗ₖ exp B := by
  have hc : Commute (A ⊗ₖ (1:Mat O)) ((1:Mat I) ⊗ₖ B) := by
    simp [Commute,SemiconjBy,← mul_kronecker_mul]
  have hl : Continuous (liftL (I := I) O) := by
    apply continuous_matrix
    intro i j
    change Continuous fun X : Mat I => X i.1 j.1 * (1:Mat O) i.2 j.2
    exact (continuous_id.matrix_elem _ _).mul continuous_const
  have hr : Continuous (liftR (O := O) I) := by
    apply continuous_matrix
    intro i j
    change Continuous fun X : Mat O => (1:Mat I) i.1 j.1 * X i.2 j.2
    exact continuous_const.mul (continuous_id.matrix_elem _ _)
  rw [Matrix.exp_add_of_commute _ _ hc]
  change exp (liftL O A) * exp (liftR I B) = _
  erw [← NormedSpace.map_exp _ hl A,← NormedSpace.map_exp _ hr B]
  change (exp A ⊗ₖ (1 : Mat O)) * ((1 : Mat I) ⊗ₖ exp B) = _
  rw [← mul_kronecker_mul,mul_one,one_mul]

end DirtyBH.Block
