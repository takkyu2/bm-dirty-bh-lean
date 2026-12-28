module

public import DirtyBH.LocalTest

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {d : I → I → ℕ}
open scoped Classical

omit [DecidableEq I] in
theorem touch_row (g : Layout d J t) (i : Tag I) :
    (∑ j, if touch d i j then chance j * price j else 0) ≤ 0.8834 * price i := by
  have aux (b : Bool) :
      (∑ j : I, if touch d i (j,b) then chance (j,b)*price (j,b) else 0) ≤
      (cap (rad i + rad (i.1,b) + 2) : ℝ) * (chance (i.1,b)*price (i.1,b)) := by
    have he : univ.filter (fun j : I => touch d i (j,b)) =
        ball d i.1 (rad i + rad (i.1,b) + 2) := by
      ext j
      rw [Finset.mem_filter,mem_ball]
      simp only [mem_univ,true_and,touch,rad]
      omega
    rw [← sum_filter,he]
    change ∑ _ ∈ ball d i.1 (rad i + rad (i.1,b) + 2),
        chance (i.1,b) * price (i.1,b) ≤ _
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (g.size _ _ (by omega)))
      (by cases b <;> norm_num [price,chance])
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rw [sum_add_distrib]
  refine (add_le_add (aux true) (aux false)).trans ?_
  rcases i with ⟨x,b⟩
  cases b <;> norm_num [cap,rad,chance,price]

def longRoute (d : I → I → ℕ) (J : I → I → ℝ) (W μ : ℝ) :=
  {v | ∃ i, chain (hit d J W μ) (scope d) (touch d) v 303 univ i}

set_option maxHeartbeats 800000 in
theorem route_prob (g : Layout d J t) (hw : Sparse J) (hs : Slopes d J)
    (hW : 0 < W) (hi : Fintype.card I ≤ 2^33) :
    (iid I W).real (longRoute d J W μ) ≤ (2^35:ℝ)⁻¹ := by
  let _ := iid_prob (I := I) hW
  let R := fun i => {v | chain (hit d J W μ) (scope d) (touch d) v 303 univ i}
  have he : longRoute d J W μ = ⋃ i, R i := by ext v; simp [longRoute,R]
  rw [he]
  have h (i) : (iid I W).real (R i) ≤ chance i*price i*(0.8834:ℝ)^303 := by
    have ha : Reads (∅ : Finset I) Set.univ := fun _ _ _ => Iff.rfl
    have hc (j : Tag I) : 1 ≤ price j := by unfold price; split <;> norm_num
    have hz := chain_bound hW (hit_reads (μ := μ) g) hit_meas (hit_prob g hw hs hW)
      hc (by norm_num : (0:ℝ) ≤ 0.8834) (touch_row g) 303 univ i
      ha MeasurableSet.univ (fun _ _ => by simp)
    simpa [R,measureReal_def] using hz
  refine (measureReal_iUnion_fintype_le R).trans ((sum_le_sum fun i _ => h i).trans ?_)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,chance,price,ite_true,Bool.false_eq_true,ite_false,
    sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    (show (Fintype.card I : ℝ) ≤ 2^33 by exact_mod_cast hi) (by positivity)).trans ?_
  rw [show 303 = 3*101 from rfl,pow_mul]
  norm_num

end DirtyBH.Barrier
