module

public import DirtyBH.MomentWard

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


variable {u : ℝ} {v : Torus L → ℝ}

def mixed (a : Bool) (k l i j : Torus L) :=
  grad (metricSq a k) i j - grad (metricSq a l) i j

def defect (a : Bool) (k l i j : Torus L) :=
  mixed a k l i j + 2 * direction a k l * direction a i j

def twoBond (H : Mat (Torus L)) (t β u : ℝ) (B : Torus L → Torus L → Torus L → Torus L → ℝ) :=
  ∑ k, ∑ l, bond t k l * ∑ i, ∑ j, bond t i j * B k l i j * link H β u i j k l

theorem accel_eq (ht : 0 < t) (μ β u : ℝ) (a : Bool) (v : Torus L → ℝ) :
    accel t μ β a v u = twoBond (periodic t μ v) t β u (mixed a) / (2 * (L:ℝ)^2) := by
  let H := periodic t μ v
  have hs : Hᵀ = H := ham_symm _ _ (torus ht.le).symm
  have h (k l x) := pair_link hs β u (bond t) (grad (metricSq a x))
    (grad_skew t _) k l
  unfold accel twoBond
  congr 1
  simp only [paired_right]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  rw [atom_product (fun x => paired H β u (flow (bond t) (grad (metricSq a x))) (hop k l)),h,h]
  simp only [mixed,mul_sub,sub_mul,sum_sub_distrib,mul_assoc,H]

theorem difference_eq (ht : 0 < t) (μ β u : ℝ) (a : Bool) (v : Torus L → ℝ) :
    accel t μ β a v u - current t μ β u a v =
      twoBond (periodic t μ v) t β u (defect a) / (2 * (L:ℝ)^2) := by
  rw [accel_eq ht,current_eq ht]
  have he : twoBond (periodic t μ v) t β u (defect a) =
      twoBond (periodic t μ v) t β u (mixed a) +
        2 * contraction (periodic t μ v) t β u a (fun _ => direction a) := by
    simp only [twoBond,defect,contraction,mul_add,add_mul,sum_add_distrib,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ =>
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he]
  ring


theorem metric_difference (a : Bool) (k i j : Torus L) (he : bond t i j ≠ 0) :
    |grad (metricSq a k) i j| ≤ |direction a i k| + |direction a j k| := by
  have h : |direction a i k| ≤ |direction a j k| + |direction a i j| := by
    simp only [dir_abs]
    exact_mod_cast circ_tri (axis a k) (axis a j) (axis a i)
  have h' : |direction a j k| ≤ |direction a i k| + |direction a i j| := by
    rw [dir_skew a i j,abs_neg]
    simp only [dir_abs]
    exact_mod_cast circ_tri (axis a k) (axis a i) (axis a j)
  have hl : abs (|direction a i k| - |direction a j k|) ≤ 1 := by
    rw [abs_le]
    have := dir_edge a i j he
    constructor <;> linarith
  rw [grad,metricSq,metricSq,← sq_abs,← sq_abs (direction a j k),sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact mul_le_of_le_one_right (by positivity) hl

theorem near_defect (a : Bool) (k l i j : Torus L) (hi : 4*radius k i < L)
    (hj : 4*radius k j < L) (hl : 4*radius k l < L) :
    defect a k l i j = 0 := by
  unfold defect mixed grad metricSq
  rw [← gauge_near a k i l hi hl,← gauge_near a k j l hj hl,← gauge_near a k i j hi hj,
    dir_skew a k l]
  unfold grad gauge
  ring

theorem defect_cost (ht : 0 < t) (a : Bool) (k l i j : Torus L)
    (hk : bond t k l ≠ 0) (hi : bond t i j ≠ 0) (hl : 0 < L) :
    |defect a k l i j| ≤ 32 / (L:ℝ) * ((radius k j:ℝ)+1)^2 := by
  let r := (radius k j:ℝ)+1
  have hr : 1 ≤ r := by unfold r; simp
  have h₁ : radius k i ≤ radius k j + 1 := by
    have h := (torus ht.le).edge i j hi
    have hh := torus_tri k j i
    rw [(torus ht.le).sym j i] at hh
    omega
  have h₂ := (torus ht.le).edge k l hk
  by_cases hn : 4*(radius k j+1) < L
  · rw [near_defect a k l i j (by omega) (by omega) (by omega),abs_zero]
    positivity
  have hrL : (L:ℝ) ≤ 4*r := by unfold r; exact_mod_cast (le_of_not_gt hn)
  have h₃ : radius l i ≤ radius k j + 1 + 1 := by
    have hh := torus_tri l k i
    rw [(torus ht.le).sym l k] at hh
    omega
  have h₄ : radius l j ≤ radius k j + 1 + 1 := by
    have hh := torus_tri l k j
    rw [(torus ht.le).sym l k] at hh
    omega
  have hc : |2 * direction a k l * direction a i j| ≤ 2 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_of_le_one_right (by positivity) (dir_edge _ _ _ hi)).trans
      (mul_le_of_le_one_right (by norm_num) (dir_edge _ _ _ hk))
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (metric_difference a k i j hi) (metric_difference a l i j hi))) hc).trans ?_)
  refine le_trans (b := 8*r) ?_ ?_
  · have hu : (radius k i:ℝ) ≤ r := by unfold r; exact_mod_cast h₁
    have hv : (radius l i:ℝ) ≤ r+1 := by unfold r; exact_mod_cast h₃
    have hw : (radius l j:ℝ) ≤ r+1 := by unfold r; exact_mod_cast h₄
    linarith [dir_le a i k,dir_le a j k,dir_le a i l,dir_le a j l,
      show (radius k j:ℝ) ≤ r from le_add_of_nonneg_right zero_le_one]
  · change 8*r ≤ 32 / (L:ℝ) * r^2
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hrL (show 0 ≤ r by linarith)]

end DirtyBH.Optics
