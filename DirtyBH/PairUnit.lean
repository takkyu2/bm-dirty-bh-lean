module

public import DirtyBH.SeparatedHam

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


variable (e : I ⊕ O ≃ K)

def pairUnit (U : (Mat I)ˣ) (V : (Mat O)ˣ) : (Mat K)ˣ where
  val := (splitM e).symm (U.val ⊗ₖ V.val)
  inv := (splitM e).symm ((↑U⁻¹ : Mat I) ⊗ₖ (↑V⁻¹ : Mat O))
  val_inv := by rw [← map_mul,← mul_kronecker_mul]; simp
  inv_val := by rw [← map_mul,← mul_kronecker_mul]; simp

theorem pairUnit_val (U : (Mat I)ˣ) (V : (Mat O)ˣ) :
    splitM e (pairUnit e U V).val = U.val ⊗ₖ V.val := (splitM e).apply_symm_apply _

theorem pairUnit_inv (U : (Mat I)ˣ) (V : (Mat O)ˣ) :
    splitM e (↑(pairUnit e U V)⁻¹ : Mat K) = (↑U⁻¹ : Mat I) ⊗ₖ (↑V⁻¹ : Mat O) :=
  (splitM e).apply_symm_apply _

def addLevels (a : Vec I) (b : Vec O) (m : Conf K) := a (dec e m).1 + b (dec e m).2

theorem split_levels (a : Vec I) (b : Vec O) :
    splitM e (diagonal (addLevels e a b)) =
      (diagonal a ⊗ₖ (1:Mat O)) + ((1:Mat I) ⊗ₖ diagonal b) := by
  rw [← Matrix.diagonal_one,← Matrix.diagonal_one,diagonal_kronecker_diagonal,
    diagonal_kronecker_diagonal,diagonal_add]
  ext m n
  obtain ⟨m,rfl⟩ := (dec e).surjective m
  obtain ⟨n,rfl⟩ := (dec e).surjective n
  rw [split_apply,diagonal_apply,diagonal_apply]
  simp only [(dec e).injective.eq_iff,addLevels,mul_one,one_mul]

omit [DecidableEq I] [DecidableEq O] [DecidableEq K] in
theorem split_mass (m : Conf K) : mass m = mass (dec e m).1 + mass (dec e m).2 := by
  rw [mass,← e.sum_comp (fun k => pop m k),Fintype.sum_sum_type]
  rfl

def pair (i : Conf I) (j : Conf O) := (dec e).symm (i,j)

omit [Fintype I] [Fintype O] [Fintype K] [DecidableEq I] [DecidableEq O] [DecidableEq K] in
@[simp] theorem unpair (i : Conf I) (j : Conf O) : dec e (pair e i j) = (i,j) :=
  (dec e).apply_symm_apply _

omit [Fintype I] [Fintype O] [Fintype K] [DecidableEq I] [DecidableEq O] [DecidableEq K] in
@[simp] theorem pair_eq {i i' : Conf I} {j j' : Conf O} :
    pair e i j = pair e i' j' ↔ i = i' ∧ j = j' := by
  simp [pair]

end DirtyBH.Res
