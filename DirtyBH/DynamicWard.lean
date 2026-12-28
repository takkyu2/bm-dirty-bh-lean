module

public import DirtyBH.Mixed
public import DirtyBH.OpticalLaw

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
theorem twoBond_bound (ht : 0 < t) (hu : 0 ≤ u) (hb : u ≤ β)
    (hv : v ∉ many t μ β L) (B : Torus L → Torus L → Torus L → Torus L → ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (hB : ∀ k l i j, bond t k l ≠ 0 → bond t i j ≠ 0 → |B k l i j| ≤ c * ((radius k j:ℝ)+1)^2) :
    let H := periodic t μ v
    |twoBond H t β u B| ≤ (4*t)*(4*t)*c*((4+2*shellCap)*(L:ℝ)^2) := by
  intro H
  let g := torus (L := L) ht.le
  let w := weighted H β u
  have hw (k j) : 0 ≤ w k j :=
    mul_nonneg (sq_nonneg _) (green_range v μ g.nn g.symm hu hb k j).1
  have h (k l i j) (hk : bond t k l ≠ 0) :
      |bond t i j * B k l i j * link H β u i j k l| ≤ bond t i j * (c * w k j) := by
    by_cases he : bond t i j = 0
    · simp [he]
    have hl : |link H β u i j k l| ≤ green H β u k j := by
      refine (link_bound v μ g.nn hu hb i j k l).trans ?_
      exact mul_le_of_le_one_left (green_range v μ g.nn g.symm hu hb k j).1
        (green_range v μ g.nn g.symm (sub_nonneg.mpr hb) (by linarith : β-u ≤ β) i l).2
    rw [abs_mul,abs_mul,abs_of_nonneg (g.nn i j),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (g.nn i j)
    unfold w weighted
    rw [← mul_assoc c]
    exact mul_le_mul (hB k l i j hk he) hl (abs_nonneg _) (by positivity)
  have h' (k l) (hk : bond t k l ≠ 0) :
      |∑ i, ∑ j, bond t i j * B k l i j * link H β u i j k l| ≤
        4*t*c * (∑ j, w k j) := by
    rw [sum_comm,Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h k l i j hk).trans ?_)
    rw [← Finset.sum_mul,mul_assoc _ c]
    exact mul_le_mul_of_nonneg_right (g.weight j) (mul_nonneg hc (hw k j))
  have hd (k l : Torus L) :
      |bond t k l * ∑ i, ∑ j, bond t i j * B k l i j * link H β u i j k l| ≤
      bond t k l * (4*t*c * (∑ j, w k j)) := by
    by_cases he : bond t k l = 0
    · simp [he]
    rw [abs_mul,abs_of_nonneg (g.nn k l)]
    exact mul_le_mul_of_nonneg_left (h' k l he) (g.nn k l)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_total ht hu hb hv) (by positivity))
  rw [twoBond,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (sum_le_sum fun l _ => hd k l) ?_)
  rw [← Finset.sum_mul,show (∑ l, bond t k l) = ∑ l, bond t l k from sum_congr rfl fun l _ =>
    g.symm k l]
  have hn : 0 ≤ ∑ j, w k j := sum_nonneg fun j _ => hw k j
  exact (mul_le_mul_of_nonneg_right (g.weight k) (by positivity)).trans_eq (by unfold w; ring)

theorem accel_bound (ht : 0 < t) (hu : 0 ≤ u) (hb : u ≤ β)
    (hv : v ∉ many t μ β L) (a : Bool) (hl : 0 < L) :
    |accel t μ β a v u - current t μ β u a v| ≤ coef t * 16 / (L:ℝ) := by
  rw [difference_eq ht,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2 * (L:ℝ)^2),
    div_le_iff₀ (by positivity)]
  exact (twoBond_bound ht hu hb hv (defect a) (by positivity : (0:ℝ) ≤ 32/L)
    (fun k l i j hk hi => defect_cost ht a k l i j hk hi hl)).trans_eq (by unfold coef; ring)

theorem accel_ct (t μ β : ℝ) (a : Bool) (v : Torus L → ℝ) :
    Continuous (accel t μ β a v) :=
  (continuous_finsetSum _ fun _ _ => paired_ct _ _ _ _).div_const _

def ramp (u : ℝ) (f : ℝ → ℝ) := ∫ s in (0:ℝ)..u, (u-s)*f s

theorem taylor_ward (ht : 0 < t) (μ β u : ℝ) (a : Bool) (v : Torus L → ℝ) :
    moment t μ β a v u - moment t μ β a v 0 =
      -u * dia t μ β a v / 2 + ramp u (accel t μ β a v) := by
  let P := moment t μ β a v
  let D := slope t μ β a v
  let A := accel t μ β a v
  have h (s : ℝ) : HasDerivAt (fun x => P x + (u-x)*D x) ((u-s)*A s) s := by
    refine ((moment_deriv _ _ _ _ _ s).add
      (((hasDerivAt_id' s).const_sub u).mul (slope_deriv t μ β a v s))).congr_deriv ?_
    unfold A
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    (((continuous_const.sub continuous_id).mul (accel_ct _ _ _ _ _)).intervalIntegrable 0 u)
  change P u - P 0 = _ + ramp u A
  change ramp u A = _ at hh
  have h0 : D 0 = -dia t μ β a v/2 := initial_slope ht _ _ _ _
  rw [hh,h0]
  ring

end DirtyBH.Optics
