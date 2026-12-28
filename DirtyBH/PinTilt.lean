module

public import DirtyBH.Propagation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.FacePin

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res Mobility
variable {A X Y : Mat I} {v : I → ℝ} {d : I → I → ℕ}

theorem near_ratio {δ : ℝ} (hδ : 0 < δ) (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    {β η d : ℝ} (hb : 0 ≤ β) (ha : 1 ≤ β * η) (hd : d = 1 ∨ d = -1) (k : ℤ)
    (hk : d * (mean (ham v (μ+d*η) J) β - k) ≤ 1-δ/4) :
    Real.exp (-(β*(d*η))*k) * part (ham v (μ+d*η) J) β ≤ (4/δ) * part (ham v μ J) β := by
  let H := ham v μ J
  let K := ham v (μ+d*η) J
  let w := Real.exp (-(β*(d*η))*k)
  have hp : 0 < part K β := part_pos _ _ hJ hb
  have hw : 0 < w := Real.exp_pos _
  have hi (m : Conf I) :
      w * ((1 - d*(mass m-k)) * heat K β m m) ≤ heat H β m m := by
    have h := mul_le_mul_of_nonneg_right (unit_ineq ha (charge_step m k hd))
      (heat_nn v μ hJ hb m m)
    rw [one_mul] at h
    refine le_trans (le_of_eq ?_) h
    unfold K w
    rw [tilt_heat,fugacity,diagonal_mul,
      show β*η*(d*(mass m-k)) = -(β*(d*η))*k+β*(d*η)*mass m by ring,Real.exp_add]
    ring
  have hsum := sum_le_sum (s := univ) (fun m _ => hi m)
  rw [← Finset.mul_sum,shift_sum K β k d hp] at hsum
  change w * ((1 - d * (mean K β - k)) * part K β) ≤ part H β at hsum
  change w * part K β ≤ (4/δ) * part H β
  have he : δ / 4 ≤ 1 - d * (mean K β - k) := by unfold K; linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  linarith only [hsum,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hp.le) hw.le]

theorem near_mean {δ : ℝ} (hδ : 0 < δ) (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (ha : 1 ≤ β * η) {d : ℝ} (hd : d = 1 ∨ d = -1) (k : ℤ)
    (hk : d * (mean (ham v (μ+d*η) J) β - k) ≤ 1-δ/4) :
    β * η * (d * (mean (ham v μ J) β - k)) ≤ 4/δ := by
  let H := ham v μ J
  let K := ham v (μ+d*η) J
  have hp := part_pos v μ hJ hb
  have h (m : Conf I) : (β*η*d*(mass m - k) + 1) * heat H β m m ≤
      Real.exp (-(β*(d*η))*k) * heat K β m m := by
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (heat_nn v μ hJ hb m m)).trans_eq ?_
    unfold K
    rw [tilt_heat,fugacity,diagonal_mul,← mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hh := sum_le_sum (s := univ) fun m _ => h m
  simp only [add_mul,one_mul,sum_add_distrib,mul_assoc,← Finset.mul_sum] at hh
  have hj : β*η*d*((mean H β-k)*part H β) + part H β ≤ (4/δ) * part H β := by
    rw [← mean_center H hp,mul_assoc,mul_assoc β]
    exact hh.trans (near_ratio hδ v μ hJ hb ha hd k hk)
  apply le_of_mul_le_mul_right _ hp
  unfold H at hj
  linarith

theorem halve_swing {δ : ℝ} (hδ : 0 < δ) (v : I → ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 < β) (he : 0 < η) (ha : 2 ≤ β*η) (ha' : 32 ≤ δ*(β*η))
    (hm : mean (ham v (μ+η) J) β - mean (ham v (μ-η) J) β ≤ 1-δ/2) :
    mean (ham v (μ+η/2) J) β - mean (ham v (μ-η/2) J) β ≤ 1/2 := by
  let k := round ((mean (ham v (μ+η) J) β + mean (ham v (μ-η) J) β) / 2)
  have hr : |(mean (ham v (μ+η) J) β + mean (ham v (μ-η) J) β) / 2 - k| ≤ 1/2 :=
    abs_sub_round _
  have hc (w : ℝ) (hw : |w-μ| ≤ η/2) :
      |mean (ham v w J) β - k| ≤ 1 / 4 := by
    have h₀ := mean_mono v hJ hb.le
    have h (d : ℝ) (hd : d = 1 ∨ d = -1) :=
      near_mean hδ v w hJ hb.le (η := η/2) (by linarith) hd k
    rcases abs_le.mp hw with ⟨hw₁,hw₂⟩
    rcases abs_le.mp hr with ⟨hr₁,hr₂⟩
    have h₁ := h (-1) (.inr rfl) (by
      have hi := h₀ (show μ-η ≤ w + -1 * (η/2) by linarith)
      dsimp only at hi
      linarith)
    have h₂ := h 1 (.inl rfl) (by
      have hi := h₀ (show w + 1 * (η/2) ≤ μ+η by linarith)
      dsimp only at hi
      linarith)
    rw [le_div_iff₀ hδ] at h₁ h₂
    have hp := mul_pos hδ (mul_pos hb he)
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ hp
      linarith only [h₁,ha']
    · apply le_of_mul_le_mul_left _ hp
      linarith only [h₂,ha']
  have hp := hc (μ+η/2) (by rw [abs_le]; constructor <;> linarith)
  have hm' := hc (μ-η/2) (by rw [abs_le]; constructor <;> linarith)
  linarith only [(abs_le.mp hp).2,(abs_le.mp hm').1]

end DirtyBH.FacePin
