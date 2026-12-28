module

public import DirtyBH.Reached

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {a w : I → ℝ} {R z C D u : ℝ} {x y : I} {S : Finset I}

omit [DecidableEq I] in
theorem kin_limit (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hh : ∀ i, ∑ j, J j i ≤ 4*t) (w : I → ℝ) :
    (∑ i, ∑ j, J i j*w i*w j) ≤ 4*t*siteNorm w := by
  have ha (i : I) : (∑ j, J j i*(w i)^2) ≤ 4*t*(w i)^2 := by
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hh i) (sq_nonneg _)
  have h₀ : (∑ i, ∑ j, J i j*(w i)^2) ≤ 4*t*siteNorm w := by
    rw [siteNorm,mul_sum]
    exact sum_le_sum fun i _ => by simp_rw [hs i]; exact ha i
  have h₁ : (∑ i, ∑ j, J i j*(w j)^2) ≤ 4*t*siteNorm w := by
    rw [sum_comm,siteNorm,mul_sum]
    exact sum_le_sum fun i _ => ha i
  have h₂ : 2*(∑ i, ∑ j, J i j*w i*w j) ≤
      (∑ i, ∑ j, J i j*(w i)^2) + ∑ i, ∑ j, J i j*(w j)^2 := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (hJ i j) (sq_nonneg (w i-w j))]
  linarith only [h₀,h₁,h₂]

omit [DecidableEq I] in
theorem site_floor (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hh : ∀ i, ∑ j, J j i ≤ 4*t) (a w : I → ℝ) :
    (∑ i, (a i-4*t)*w i^2) ≤ siteForm a J w := by
  simp only [sub_mul,sum_sub_distrib,siteForm,← mul_sum]
  exact sub_le_sub_left (kin_limit hJ hs hh w) _

theorem core_mass {dist : I → I → ℕ} (g : Layout dist J t)
    (hb : ∀ i, -D ≤ a i) (hu : ∀ i, i ∉ S → 5*t ≤ a i) (w : I → ℝ) :
    t*siteNorm w ≤ siteForm a J w + (D+5*t)*(∑ i ∈ S, w i^2) := by
  have he : (∑ i ∈ S, w i^2) = ∑ i, if i ∈ S then w i^2 else 0 := by
    rw [← sum_filter]; simp
  rw [he]
  refine le_trans ?_ (add_le_add_left (site_floor g.nn g.symm g.weight _ w) _)
  rw [siteNorm,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · linarith only [mul_le_mul_of_nonneg_right (hb i) (sq_nonneg (w i))]
  · next h => linarith only [mul_le_mul_of_nonneg_right (hu i h) (sq_nonneg (w i))]

end DirtyBH.Res
