module

public import DirtyBH.OneGap

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {f g : Vec I} {q : ℝ} {v : I → ℝ} {B : Basis (ham v μ J)}
    {i j : Conf I} {x : I}
variable {a : I → ℝ} {R z : ℝ}

theorem Basis.atMass (B : Basis H) (m : Conf I) : ∃ i, B.q i = mass m := by
  have h := congrArg (fun A : Mat I => A m m) B.U.val_inv
  change (B.U.val*B.U.inv) m m = (1 : Mat I) m m at h
  rw [Matrix.mul_apply,Matrix.one_apply_eq] at h
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  exact ⟨i,(B.sector m i (left_ne_zero_of_mul hi)).symm⟩

theorem Basis.atOne (B : Basis H) (x : I) : ∃ i, First B 1 i :=
  First.exists B (by simpa using B.atMass (oneOn x))

theorem Basis.atZero (B : Basis H) : ∃ i, B.q i = 0 := by
  simpa [mass,pop,noneOn] using B.atMass (noneOn I)

theorem Basis.many (B : Basis H) {i : Conf I} (h : B.q i ≠ 0) (h' : B.q i ≠ 1) :
    2 ≤ B.q i := by
  obtain ⟨m,hm⟩ := column_ne B.U i
  obtain ⟨z,hz⟩ := mass_int m
  have he := (B.sector m i hm).symm.trans hz
  have hp := (B.range i).1
  rw [he] at hp h h' ⊢
  norm_cast at hp h h' ⊢
  omega

theorem empty_energy (hi : B.q i = 0) : B.e i = 0 := by
  have he : ∀ m, rowAt (B.ket i) m = 0 := by
    intro m
    funext x
    have hh := lowered_norm B x i
    rw [empty_site hi,dot_sq] at hh
    have hu := single_le_sum (f := fun n => ((lower x *ᵥ B.ket i) n)^2)
      (fun n _ => sq_nonneg _) (mem_univ m)
    change (lower x *ᵥ B.ket i) m = 0
    nlinarith only [hu,hh]
  rw [← B.energy i,ham_rows]
  simp [he]

end DirtyBH.Res
