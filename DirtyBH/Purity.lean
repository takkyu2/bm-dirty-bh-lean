module

public import DirtyBH.Reweight

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Charge

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {ε u a : ℝ}

theorem near_charge (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    {k : ℤ} (hk : 1 - ε ≤ share (ham v μ J) β k) (he : ε ≤ 1/2) :
    |mean (ham v μ J) β - k| ≤ (Fintype.card I:ℝ) * ε := by
  let H := ham v μ J
  let q := (Fintype.card I:ℝ)
  have hp : 0 < part H β := part_pos v μ hJ hb
  have hq : (k:ℝ) ∈ Set.Icc (0:ℝ) q := by
    by_contra h
    have hz : share (ham v μ J) β k = 0 := by
      refine sum_eq_zero fun m _ => ?_
      have hn : mass m ≠ k := fun he => h (he ▸ mass_range m)
      simp [hn]
    linarith
  have heq : mean H β - k = ∑ m, (mass m - k) * wt H β m := by
    change avg H β mass - k = _
    rw [avg_wt]
    simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,wt_sum hp,mul_one]
  rw [heq]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := q * (1-share H β k)) ?_
    (mul_le_mul_of_nonneg_left (by unfold H; linarith) (by unfold q; positivity)))
  rw [share_rem hp,Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  have hn : 0 ≤ wt H β m := wt_nn v μ hJ hb m
  split
  · next h => simp [h]
  · rw [abs_mul,abs_of_nonneg hn]
    refine mul_le_mul_of_nonneg_right ?_ hn
    rw [abs_le]
    unfold q at *
    constructor <;> linarith [(mass_range m).1,(mass_range m).2,hq.1,hq.2]

theorem rare_wt (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (ha : 1 ≤ β*η) (k : ℤ)
    (hk : ∀ d : ℝ, d = 1 ∨ d = -1 → d * (mean (ham v (μ+d*η) J) β - k) ≤ 3/4) :
    β*η*(1-share (ham v μ J) β k) ≤ 8 := by
  let H := ham v μ J
  let F := fun (d : ℝ) (m : Conf I) =>
    Real.exp (-(β*(d*η))*k) * heat (ham v (μ+d*η) J) β m m / part H β
  have hp : 0 < part H β := part_pos v μ hJ hb
  have hh (d : ℝ) (hd : d = 1 ∨ d = -1) : ∑ m, F d m ≤ 4 := by
    simp only [F,← sum_div,← Finset.mul_sum]
    exact (div_le_iff₀ hp).mpr (ratio_bound v μ hJ hb ha hd k (hk d hd))
  have he (d : ℝ) (m : Conf I) :
      F d m = Real.exp (β*η*(d*(mass m - k))) * wt H β m := by
    rw [show β*η*(d*(mass m-k)) = -(β*(d*η))*k+β*(d*η)*mass m by ring,Real.exp_add]
    unfold F wt
    rw [tilt_heat,fugacity,diagonal_mul,mul_div_assoc]
    simp only [mul_div_assoc,mul_assoc,H]
  have hn (d : ℝ) (m : Conf I) : 0 ≤ F d m := by
    rw [he]; exact mul_nonneg (Real.exp_pos _).le (wt_nn v μ hJ hb m)
  have hl (d : ℝ) (m : Conf I) (h : 1 ≤ d*(mass m-k)) : β*η*wt H β m ≤ F d m := by
    rw [he]
    refine mul_le_mul_of_nonneg_right ?_ (wt_nn v μ hJ hb m)
    have hc := le_mul_of_one_le_right (show 0 ≤ β*η by linarith) h
    linarith [Real.add_one_le_exp (β*η*(d*(mass m-k)))]
  refine le_trans (b := (∑ m, F 1 m) + ∑ m, F (-1) m) ?_
    (by linarith [hh 1 (.inl rfl),hh (-1) (.inr rfl)])
  rw [share_rem hp,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  split
  · rw [mul_zero]; exact add_nonneg (hn _ _) (hn _ _)
  · next h =>
    rcases charge_step m k (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1) with h₁|h₁
    · have h₂ : 1 ≤ -1*(mass m-k) := by
        rcases charge_step m k (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1) with hi|hi
        · exact (h (by linarith)).elim
        exact hi
      exact le_add_of_nonneg_of_le (hn _ _) (hl _ _ h₂)
    exact le_add_of_le_of_nonneg (hl _ _ h₁) (hn _ _)

theorem concentrated (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (ha : 1 ≤ β*η) (he : 8 ≤ ε * (β*η)) (hm : swing J μ β η v ≤ 1/2) :
    ∃ k, 1-ε ≤ share (ham v μ J) β k := by
  let k := round ((mean (ham v (μ+η) J) β + mean (ham v (μ-η) J) β) / 2)
  have hr : |(mean (ham v (μ+η) J) β + mean (ham v (μ-η) J) β) / 2 - k| ≤ 1/2 :=
    abs_sub_round _
  have hl : β*η*(1-share (ham v μ J) β k) ≤ 8 := by
    apply rare_wt v μ hJ hb ha
    intro d hd
    unfold swing at hm
    rcases hd with rfl|rfl
    · rw [one_mul,one_mul]; linarith [abs_le.mp hr]
    · rw [neg_one_mul,neg_one_mul,← sub_eq_add_neg]; linarith [abs_le.mp hr]
  refine ⟨k,?_⟩
  have h : 1-share (ham v μ J) β k ≤ ε := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < β*η)
    linarith
  linarith

end DirtyBH.Charge
