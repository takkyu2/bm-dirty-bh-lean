module

public import DirtyBH.Wrap

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Wire


variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {D : Finset I} {i j : I}

def across (D : Finset I) (i j : I) := (i ∈ D ∧ j ∉ D) ∨ (i ∉ D ∧ j ∈ D)
instance (D : Finset I) (i j : I) : Decidable (across D i j) := by unfold across; infer_instance

theorem external_other (hi : i ∉ D) (r : Bool) :
    Probe D ∅ (same (other (tool r i))) := by
  let c : Paint := fun _ => !r
  have he : other (tool r i) = site i (leg r 0 c) := by
    simp [site_leg,choose,c]
  rw [he]
  apply Probe.site i (A := fun _ => leg r 0 c)
  refine ⟨fun h => False.elim (hi h),fun _ => ⟨rfl,_,rfl,fun m n => ?_⟩⟩
  simp [leg,c,bare,Matrix.one_apply]
  split_ifs <;> norm_num

theorem second_out (hi : i ∉ D) (hj : j ∉ D) : Apply D (other (hop i j)) 0 := by
  apply Apply.left0
  have hh := (external_other hi true).mul (external_other hj false) (by simp)
  rw [empty_union] at hh
  rw [hop,other_mul]
  exact hh

theorem second_left (hi : i ∈ D) (hj : j ∉ D) :
    Apply D (other (hop i j)) ((lower i)ᵀ ⊗ₖ lower j) := by
  have h := Apply.boundary (D := D) (fun x => choose true i x * other (tool false j))
    (fun a => by
      simpa using! (choose_probe hi true a).mul (external_other hj false) (by simp)) false
  simpa [choose,tool,hop,other_mul,both] using h

theorem second_right (hi : i ∉ D) (hj : j ∈ D) : Apply D (other (hop i j)) 0 := by
  have h := Apply.boundary (D := D) (fun x => other (tool true i) * choose false j x)
    (fun a => by
      simpa using! (external_other hi true).mul (choose_probe hj false a) (by simp)) true
  simpa [choose,tool,hop,other_mul] using h

def bothMarks (D : Finset I) (J : I → I → ℝ) : Twin I :=
  ∑ i, ∑ j, if across D i j then J i j • ((lower i)ᵀ ⊗ₖ lower j) else 0

theorem both_hop (D : Finset I) (i j : I) :
    Apply D (first (hop i j) + other (hop i j))
      (if across D i j then (lower i)ᵀ ⊗ₖ lower j else 0) := by
  by_cases hi : i ∈ D <;> by_cases hj : j ∈ D
  · simpa [across,hi,hj] using inner_hop hi hj
  · simpa [across,hi,hj] using Apply.add (cross_in hi hj) (second_left hi hj)
  · simpa [across,hi,hj] using Apply.add (cross_out hi hj) (second_right hi hj)
  · simpa [across,hi,hj] using Apply.add (out_hop hi hj) (second_out hi hj)

theorem both_weight (hJ : ∀ i j, 0 ≤ J i j) (i j : I) :
    Apply D (first (J i j • hop i j) + other (J i j • hop i j))
      (if across D i j then J i j • ((lower i)ᵀ ⊗ₖ lower j) else 0) := by
  simpa only [smul_add,smul_ite,smul_zero,first,other,smul_kronecker,kronecker_smul]
    using Apply.scale (hJ i j) (both_hop D i j)

end DirtyBH.Wire
