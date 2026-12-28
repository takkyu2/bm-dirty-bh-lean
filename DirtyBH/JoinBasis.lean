module

public import DirtyBH.PairUnit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Block
variable {O K : Type} [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
    {G : Mat O} {A : Mat K}

variable {e : I ⊕ O ≃ K} (d : decomposed e A H G) (B : Basis H) (C : Basis G)

def joinBasis (d : decomposed e A H G) (B : Basis H) (C : Basis G) : Basis A where
  U := pairUnit e B.U C.U
  e := addLevels e B.e C.e
  q := addLevels e B.q C.q
  orth := by
    apply (splitM e).injective
    rw [split_transpose,pairUnit_val,pairUnit_inv,B.orth,C.orth]
    rfl
  form := by
    apply (splitM e).injective
    unfold decomposed at d
    rw [d,map_mul,map_mul,pairUnit_val,pairUnit_inv,split_levels,Matrix.mul_add,Matrix.add_mul]
    have h₁ : B.U.val*(↑B.U⁻¹ : Mat I) = 1 := B.U.val_inv
    have h₂ : C.U.val*(↑C.U⁻¹ : Mat O) = 1 := C.U.val_inv
    simp only [← mul_kronecker_mul,mul_one,h₁,h₂,← B.form,← C.form]
  sector := by
    intro m i hi
    rw [← split_apply e (pairUnit e B.U C.U).val m i,pairUnit_val,kroneckerMap_apply] at hi
    rw [split_mass e,B.sector _ _ (left_ne_zero_of_mul hi),
      C.sector _ _ (right_ne_zero_of_mul hi)]
    rfl

@[simp] theorem joinBasis.energies (i : Conf I) (j : Conf O) :
    (joinBasis d B C).e (pair e i j) = B.e i + C.e j := by
  change addLevels e B.e C.e _ = _
  rw [addLevels,unpair]

@[simp] theorem joinBasis.q (i : Conf I) (j : Conf O) :
    (joinBasis d B C).q (pair e i j) = B.q i + C.q j := by
  change addLevels e B.q C.q _ = _
  rw [addLevels,unpair]

theorem rotate_pairUnit (U : Mat K) (V : Mat I) (W : Mat O)
    (hu : splitM e U = V ⊗ₖ W) (i i' : Conf I) (j j' : Conf O) :
    rotate (joinBasis d B C).U U (pair e i j) (pair e i' j') =
      rotate B.U V i i' * rotate C.U W j j' := by
  change rotate (pairUnit e B.U C.U) _ _ _ = _
  rw [← split_apply e (rotate (pairUnit e B.U C.U) U) (pair e i j) (pair e i' j'),unpair,unpair,rotate,map_mul,map_mul,pairUnit_val,pairUnit_inv,hu,
    ← mul_kronecker_mul,← mul_kronecker_mul,kroneckerMap_apply]
  rfl

omit [Fintype I] [Fintype O] [Fintype K] [DecidableEq I] [DecidableEq O] [DecidableEq K] in
theorem pair_surj (e : I ⊕ O ≃ K) (m : Conf K) : ∃ i j, pair e i j = m :=
  ⟨(dec e m).1,(dec e m).2,(dec e).symm_apply_apply m⟩

end DirtyBH.Res
