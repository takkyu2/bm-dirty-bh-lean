module

public import DirtyBH.ByRow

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

open Pressure

def energy (W μ : ℝ) (v : I → ℝ) (j : I) := level W μ (v j)

omit [Fintype I] [DecidableEq I] in
@[fun_prop]
theorem energy_ct : Continuous (energy (I := I) W μ) := by
  unfold energy level
  fun_prop

theorem frac_sum (F : I → ℝ) (h : ∀ i, 0 ≤ F i) :
    frac (∑ i, F i) ≤ ∑ i, frac (F i) := by
  suffices ∀ D : Finset I, frac (∑ i ∈ D, F i) ≤ ∑ i ∈ D, frac (F i) from this _
  intro D
  induction D using Finset.induction_on with
  | empty => norm_num [frac,Real.zero_rpow]
  | @insert i D hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (frac_add (h i) (sum_nonneg fun j _ => h j)).trans (add_le_add_right ih _)

def chargeUp (J : I → I → ℝ) (b f : I → ℝ) (x : I) :=
  4*(frac (b x) + ∑ j, frac (J x j) * f j)

theorem feed_frac (hJ : ∀ i j, 0 ≤ J i j) (hb : ∀ i, 0 ≤ b i) :
    4*frac (feed J u n D b x) ≤
      chargeUp J b (fun j => frac (solve J u n (D.erase x) b j)) x := by
  have h (j : I) : 0 ≤ J x j * solve J u n (D.erase x) b j :=
    mul_nonneg (hJ _ _) (solve_nn hJ hb)
  unfold feed chargeUp
  refine mul_le_mul_of_nonneg_left ((frac_add (hb x) (sum_nonneg fun j _ => h j)).trans
    (add_le_add_right ((frac_sum _ h).trans_eq ?_) _)) (by norm_num)
  exact sum_congr rfl fun _ _ => frac_mul (hJ _ _) (solve_nn hJ hb)

theorem solve_row (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hb : ∀ i, 0 ≤ b i)
    (hx : x ∈ D) (v : I → ℝ) :
    Integrable (fun d => frac (solve J (energy W μ (lock x d v)) (n+1) D b x)) (flat W) ∧
    (∫ d, frac (solve J (energy W μ (lock x d v)) (n+1) D b x) ∂flat W) ≤
      chargeUp J b (fun j => frac (solve J (energy W μ v) n (D.erase x) b j)) x := by
  let a := ∑ j, J x j * solve J (energy W μ v) n (D.erase x) (fun i => J i x) j
  have ha : 0 ≤ a := sum_nonneg fun _ _ => mul_nonneg (hJ _ _)
    (solve_nn hJ (fun _ => hJ _ _))
  have he (d : ℝ) (c : I → ℝ) (j : I) :
      solve J (energy W μ (lock x d v)) n (D.erase x) c j =
      solve J (energy W μ v) n (D.erase x) c j := by
    apply solve_congr
    intro i hi
    simp [energy,lock,(mem_erase.mp hi).1]
  have hh (d : ℝ) :
      frac (solve J (energy W μ (lock x d v)) (n+1) D b x) =
      kernelFrac (level W μ d-a)*frac (feed J (energy W μ v) n D b x) := by
    rw [solve_in hx,frac_div (feed_nn hJ hb)]
    simp only [pivot,feed,he,a]
    simp [energy,lock]
  simp only [hh]
  obtain ⟨hi,hm⟩ := pivot_mean (μ := μ) hW ha
  refine ⟨hi.mul_const _,?_⟩
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hm (frac_nn (feed_nn hJ hb))).trans (feed_frac hJ hb)

end DirtyBH.Barrier
