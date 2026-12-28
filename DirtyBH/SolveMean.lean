module

public import DirtyBH.SolveRow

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

variable {R : I → ℝ}

theorem frac_zero : frac 0 = 0 := by norm_num [frac,Real.zero_rpow]

omit [DecidableEq I] in
theorem chargeUp_int (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) {F : (I → ℝ) → I → ℝ}
    (hf : ∀ i, Integrable (fun v => F v i) (iid I W) ∧ (∫ v, F v i ∂iid I W) ≤ R i) :
    Integrable (fun v => chargeUp J b (F v) x) (iid I W) ∧
    (∫ v, chargeUp J b (F v) x ∂iid I W) ≤ chargeUp J b R x := by
  let _ := iid_prob (I := I) hW
  have hi (j : I) := (hf j).1.const_mul (frac (J x j))
  have hh := integrable_finsetSum univ fun j _ => hi j
  unfold chargeUp
  refine ⟨((integrable_const _).add hh).const_mul _,?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) hh,integral_const,
    probReal_univ,one_smul,integral_finsetSum _ fun j _ => hi j]
  refine mul_le_mul_of_nonneg_left (add_le_add_right (sum_le_sum fun j _ => ?_) _)
    (by norm_num)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hf j).2 (frac_nn (hJ _ _))

/-- Fractional-moment estimate for the scalar majorant. Only the pivot
depends on the site currently averaged. -/
theorem solve_mean (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, 0 ≤ R i) (hd : ∀ i ∈ D, chargeUp J b R i ≤ R i) :
    Integrable (fun v => frac (solve J (energy W μ v) n D b x)) (iid I W) ∧
    (∫ v, frac (solve J (energy W μ v) n D b x) ∂iid I W) ≤ R x := by
  induction n generalizing D x with
  | zero => simpa [solve,frac_zero] using hp x
  | succ n ih =>
    by_cases hx : x ∈ D
    · have he := chargeUp_int (x := x) (b := b) (F := fun v =>
        fun j => frac (solve J (energy W μ v) n (D.erase x) b j)) hW hJ
        (fun j => ih (x := j) (D := D.erase x) fun i hi => hd i (mem_of_mem_erase hi))
      have hf : Measurable (fun v => frac (solve J (energy W μ v) (n+1) D b x)) :=
        frac_meas.comp ((solve_meas J (n+1) D b x).comp (energy_ct (W := W) (μ := μ)).measurable)
      obtain ⟨hi,h⟩ := by_row hW x hf (fun _ => frac_nn (solve_nn hJ hb))
        he.1 (solve_row hW hJ hb hx)
      exact ⟨hi,h.trans (he.2.trans (hd x hx))⟩
    simpa [solve_out hx,frac_zero] using hp x

end DirtyBH.Barrier
