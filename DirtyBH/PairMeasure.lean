module

public import DirtyBH.JoinBasis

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

theorem rot1 (B : Basis H) (i : Conf I) : rotate B.U 1 i i = 1 := by
  simp [rotate]

@[simp] theorem joinBasis.sourceL (x : I) (i i' : Conf I) (j : Conf O) :
    source (joinBasis d B C) (L e x) (pair e i j) (pair e i' j) = source B x i i' := by
  rw [source,rotate_pairUnit d B C _ _ _ (split_lower e x),rot1,mul_one]
  rfl

@[simp] theorem joinBasis.sourceR (x : O) (i : Conf I) (j j' : Conf O) :
    source (joinBasis d B C) (R e x) (pair e i j) (pair e i j') = source C x j j' := by
  rw [source,rotate_pairUnit d B C _ _ _ (right_lower e x),rot1,one_mul]
  rfl

@[simp] theorem joinBasis.densityL (x : I) (i : Conf I) (j : Conf O) :
    density (joinBasis d B C) (L e x) (pair e i j) = density B x i := by
  rw [density,rotate_pairUnit d B C _ _ _ (split_hop e x x),rot1,mul_one]
  rfl

@[simp] theorem joinBasis.densityR (x : O) (i : Conf I) (j : Conf O) :
    density (joinBasis d B C) (R e x) (pair e i j) = density C x j := by
  rw [density,rotate_pairUnit d B C _ _ _ (right_hop e x x),rot1,one_mul]
  rfl

def moment (B : Basis H) (v : I → ℝ) (i : Conf I) := ∑ x, v x*density B x i

def chargeTest (v : I → ℝ) : Vec I := fun m => ∑ x, v x*pop m x

theorem rotate_charge (v : I → ℝ) (i : Conf I) :
    rotate B.U (diagonal (chargeTest v)) i i = moment B v i := by
  simp only [moment,density,hop,occupied,B.element,dotProduct,mulVec_diagonal,
    chargeTest,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem joinBasis.moment_eq (v : K → ℝ) (i : Conf I) (j : Conf O) :
    moment (joinBasis d B C) v (pair e i j) =
      moment B (v ∘ L e) i + moment C (v ∘ R e) j := by
  rw [moment,← e.sum_comp (fun x => v x*density (joinBasis d B C) x (pair e i j)),
    Fintype.sum_sum_type]
  change (∑ x, v (L e x)*density (joinBasis d B C) (L e x) (pair e i j)) +
    ∑ x, v (R e x)*density (joinBasis d B C) (R e x) (pair e i j) = _
  simp only [joinBasis.densityL,joinBasis.densityR,moment,Function.comp_apply]

end DirtyBH.Res
