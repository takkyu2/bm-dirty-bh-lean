module

public import DirtyBH.PinRegular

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
open Optics
variable {n : ℕ} {p : ℝ} {i : I}

def interval (W : ℝ) (n : ℕ) := width W (n+1) * eps n

theorem interval_pos (hW : 0 < W) (n : ℕ) : 0 < interval W n :=
  mul_pos (width_pos hW _) (eps_pos n)

theorem eps_one (n : ℕ) : eps n ≤ 1 := by
  rw [eps,inv_eq_one_div,div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

theorem interval_le (hW : 0 < W) (n : ℕ) : interval W n ≤ W :=
  (mul_le_of_le_one_right (width_pos hW (n+1)).le (eps_one n)).trans (width_le hW _)

theorem interval_small (hW : 0 < W) (ht : 0 < t) {q : ℕ}
    (h : eps n ≤ slack W t q) : interval W n ≤ t * angle W t q := by
  have ha := angle_pos hW ht q
  have hu : W * angle W t q ≤ t := by
    rw [angle,fraction,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
    calc
      W*t ≤ t*1*(128*(4*W+5*t+1)) := by nlinarith
      _ ≤ _ := by gcongr; simp
  refine (mul_le_mul (width_le hW _) h (eps_pos n).le hW.le).trans ?_
  rw [slack,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu ha.le

theorem interval_cost (hW : 0 < W) (_ht : 0 < t) (ht' : t ≤ W/850) (hn : 4 ≤ n) :
    Scale.cost t (len (n+1)) * (Scale.rate n * (8 / (interval W n/2))) ≤ eps n := by
  have hp : 6 + (2+8*(n+1)) + T (n+1) + 2^n + 2^n ≤ A n := by
    unfold T P A
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => simp only [pow_succ] at *; omega
  have htw : t ≤ W := ht'.trans (div_le_self hW.le (by norm_num))
  refine le_trans (b :=
    Scale.cost W (len (n+1)) * (Scale.rate n * (8 / (interval W n/2)))) ?_ ?_
  · have := rate_pos n
    have := interval_pos hW n
    unfold Scale.cost
    gcongr
  · rw [Scale.cost,cap_len,Scale.rate,interval,width,eps]
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
    rw [pow_add,pow_add,pow_add,pow_add] at hh
    norm_num at hh
    field_simp
    linarith

theorem slack_late (hW : 0 < W) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ cap (len (n+1)) → eps n ≤ slack W t q := by
  have htend : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop 9,htend.eventually (ge_mem_nhds
    (sq_pos_of_pos (fraction_pos hW ht)))] with n hn he q hq
  have hp : 2*(3+8*(n+1))+n ≤ 2^n := by
    clear hq he
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have hq' : (q:ℝ)+1 ≤ 2^(3+8*(n+1)) := by
    have h := Nat.cast_le (α := ℝ) |>.mpr hq
    rw [cap_len] at h
    rw [show 3+8*(n+1) = 2+8*(n+1)+1 by omega,pow_succ]
    linarith [one_le_pow₀ (n := 2+8*(n+1)) (by norm_num : (1:ℝ) ≤ 2)]
  rw [slack,angle,div_pow,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (show ((2:ℝ)^n)⁻¹ ≤ fraction W t ^ 2 from he)
  rw [eps,inv_mul_eq_div,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq' 2)
    (by positivity)) ?_
  rw [← pow_mul,← pow_add,Nat.mul_comm _ 2]
  exact pow_le_pow_right₀ (by norm_num) hp

theorem gate_cost (hW : 0 < W) (ht : 0 < t) {q : ℕ}
    (h : eps n ≤ slack W t q) (hq : q ≤ cap (len (n+1))) :
    2/slack W t q * ((q:ℝ)^2 * (interval W n/W)) ≤ fail (n+1)/2 := by
  have := slack_pos hW ht q
  have := width_pos hW (n+1)
  refine le_trans ?_ (tail_cost hW (n+1))
  calc
    _ = 2*(q:ℝ)^2*(width W (n+1)/W)*(eps n/slack W t q) := by unfold interval; ring
    _ ≤ 2*(q:ℝ)^2*(width W (n+1)/W) :=
      mul_le_of_le_one_right (by positivity) ((div_le_one (slack_pos hW ht q)).mpr h)
    _ ≤ _ := by gcongr

end DirtyBH.FacePin
