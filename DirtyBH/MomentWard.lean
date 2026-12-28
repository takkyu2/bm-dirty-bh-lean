module

public import DirtyBH.DensitySlope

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

def metricSq (a : Bool) (k i : Torus L) := direction a i k ^ 2

def moment (t μ β : ℝ) (a : Bool) (v : Torus L → ℝ) (u : ℝ) :=
  -(∑ k, localDensity (periodic t μ v) β (metricSq a k) k u) / (2 * (L:ℝ)^2)

def slope (t μ β : ℝ) (a : Bool) (v : Torus L → ℝ) (u : ℝ) :=
  -(∑ k, paired (periodic t μ v) β u (flow (bond t) (grad (metricSq a k))) (hop k k)) /
    (2 * (L:ℝ)^2)

def accel (t μ β : ℝ) (a : Bool) (v : Torus L → ℝ) (u : ℝ) :=
  (∑ k, paired (periodic t μ v) β u (flow (bond t) (grad (metricSq a k)))
    (flow (bond t) (grad (atom k)))) / (2 * (L:ℝ)^2)

theorem moment_deriv (t μ β : ℝ) (a : Bool) (v : Torus L → ℝ) (u : ℝ) :
    HasDerivAt (moment t μ β a v) (slope t μ β a v u) u := by
  exact ((HasDerivAt.fun_sum fun k (_ : k ∈ univ) =>
    density_slope v μ β (bond t) (metricSq a k) k u).neg).div_const _

theorem slope_deriv (t μ β : ℝ) (a : Bool) (v : Torus L → ℝ) (u : ℝ) :
    HasDerivAt (slope t μ β a v) (accel t μ β a v u) u := by
  have h (k : Torus L) := paired_second (periodic t μ v)
    (flow (bond t) (grad (metricSq a k))) (field (atom k)) β u
  simp only [periodic,continuity_eq] at h
  simp only [field_atom] at h
  have hh := ((HasDerivAt.fun_sum fun k (_ : k ∈ univ) => h k).neg).div_const (2 * (L:ℝ)^2)
  simp only [sum_neg_distrib,neg_neg] at hh
  exact hh

theorem atom_product (F : I → ℝ) (i j : I) :
    (∑ k, grad (atom k) i j * F k) = F i - F j := by
  simp [grad,atom,sub_mul,sum_sub_distrib]

theorem initial_slope (ht : 0 < t) (μ β : ℝ) (a : Bool) (v : Torus L → ℝ) :
    slope t μ β a v 0 = -dia t μ β a v/2 := by
  let H := periodic t μ v
  have hs : Hᵀ = H := ham_symm _ _ (torus ht.le).symm
  have he : ∑ k, contact H β (bond t) (grad (metricSq a k)) (grad (atom k)) =
      -2 * contact H β (bond t) (direction a) (direction a) := by
    simp only [contact_sum]
    rw [sum_comm,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_assoc (bond _ _ _),← Finset.mul_sum]
    rw [atom_product (fun k => grad (metricSq a k) i j * oneBody H β i j)]
    simp only [grad,metricSq,dir_zero,dir_skew a j i]
    ring
  have h : 2 * ∑ k, paired H β 0 (flow (bond t) (grad (metricSq a k))) (hop k k) =
      2 * contact H β (bond t) (direction a) (direction a) := by
    rw [Finset.mul_sum]
    simp_rw [fun k => slope_zero hs (grad_skew t (metricSq a k)) β k]
    rw [sum_neg_distrib,he]; ring
  unfold slope dia
  unfold H at h
  rw [show (∑ k, paired H β 0 (flow (bond t) (grad (metricSq a k))) (hop k k)) =
    contact H β (bond t) (direction a) (direction a) by linarith]
  ring

end DirtyBH.Optics
