module

public import DirtyBH.TimeCost

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}

open Optics

theorem scale_choice (hu : 0 < u) (hl : 2^41 ≤ Real.log u) :
    ∃ n : ℕ, 41 ≤ n ∧ eps n ≤ 1/u^2 ∧ (2:ℝ)^n ≤ (4 / Real.log 2) * Real.log u := by
  classical
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hx : ∃ n : ℕ, 2 * Real.log u ≤ (2:ℝ)^n * Real.log 2 := by
    exact (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const h₂).eventually (eventually_ge_atTop _)).exists
  let n := Nat.find hx
  have hn : 2 * Real.log u ≤ (2:ℝ)^n * Real.log 2 := Nat.find_spec hx
  have hn' : 41 ≤ n := by
    by_contra! h
    have h' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.le
    nlinarith
  refine ⟨n,hn',?_,?_⟩
  · rw [eps,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    exact hn
  · have h : (2:ℝ)^(n-1) * Real.log 2 < 2 * Real.log u :=
      lt_of_not_ge (Nat.find_min hx (by change n-1 < n; omega))
    rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
    rw [show n = n - 1 + 1 by omega,pow_succ]
    linarith


def logPrice (W : ℝ) := price W * 2^50 * (4/Real.log 2)^40 * 2

theorem log_pos (hW : 0 < W) : 0 < logPrice W := by
  have := price_pos hW
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold logPrice
  positivity

theorem log_decay (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) (a : Bool) :
    ∀ᶠ u : ℝ in atTop, |coldP W t μ u a| ≤ logPrice W * (Real.log u)^41 / u^2 := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2^41)),
    eventually_ge_atTop (2 / W)] with u hl hw
  have hu : 0 < u := lt_of_lt_of_le (by positivity : 0 < 2 / W) hw
  have hl' : 0 < Real.log u := by linarith
  obtain ⟨n,hn,he,hc⟩ := scale_choice hu hl
  let r := 2 * Real.log u / u
  have hr : 0 < r := by unfold r; positivity
  have hb : r/u = 2*Real.log u / u^2 := by unfold r; rw [← div_mul_eq_div_div,sq]
  have hw' : r/u ≤ W := by
    rw [hb,div_le_iff₀ (by positivity)]
    have h₁ := (div_le_iff₀ hW).mp hw
    have h₂ := Real.log_le_sub_one_of_pos hu
    nlinarith [mul_le_mul_of_nonneg_right h₁ hu.le]
  have he' : 1/u^2 ≤ r/u := by
    rw [hb]; gcongr; linarith
  have hx : Real.exp (-(u*r)) ≤ r/u := by
    rw [Real.exp_neg,show u*r = Real.log (u^2) by
      rw [Real.log_pow]; unfold r; push_cast; field_simp,Real.exp_log (by positivity),inv_eq_one_div]
    exact he'
  refine (price_bound hW ht ht' μ hu hr hw' a le_rfl hx hn (he.trans he')).trans ?_
  rw [cap_len,hb,← pow_mul,show (2+8*(n+1))*5 = 50 + n*40 by omega,pow_add,pow_mul]
  have := price_pos hW
  calc
    _ ≤ price W * (2^50 * ((4/Real.log 2) * Real.log u)^40) * (2*Real.log u / u^2) := by gcongr
    _ = _ := by unfold logPrice; ring


theorem power_decay (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) (a : Bool)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, |coldP W t μ u a| ≤ logPrice W * u ^ (δ-2) := by
  have h₁ := (isLittleO_log_rpow_atTop (show 0 < δ/41 by positivity)).def one_pos
  filter_upwards [h₁,log_decay hW ht ht' μ a,eventually_gt_atTop 1] with u hx h hu
  have hu' := zero_lt_one.trans hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.log_pos hu),one_mul,
    abs_of_pos (Real.rpow_pos_of_pos hu' _)] at hx
  have hh : (Real.log u)^41 ≤ u^δ := by
    refine (pow_le_pow_left₀ (Real.log_pos hu).le hx 41).trans_eq ?_
    rw [← Real.rpow_mul_natCast hu'.le]
    norm_num
  have := log_pos hW
  rw [Real.rpow_sub hu',Real.rpow_two,← mul_div_assoc]
  exact h.trans (by gcongr)

theorem moment_decay (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) (a : Bool) :
    Tendsto (fun u => coldP W t μ u a) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/2)).const_mul (logPrice W)
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [power_decay hW ht ht' μ a (by norm_num : (0:ℝ) < 1/2)] with u hu
  rw [Real.norm_eq_abs,show -(3/2:ℝ) = 1/2-2 by norm_num]
  exact hu

theorem moment_integrable (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) (a : Bool)
    {f : ℝ → ℝ} (hm : StronglyMeasurable f) (he : ∀ u > 0, f u = coldP W t μ u a) :
    IntegrableOn f (Set.Ioi 0) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (power_decay hW ht ht' μ a (by norm_num : (0:ℝ) < 1/2)))
  have h₁ := (hb b le_rfl).1
  rw [← Set.Ioc_union_Ioi_eq_Ioi h₁.le,integrableOn_union]
  constructor
  · have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 b)) := ⟨by
      rw [Measure.restrict_apply_univ,Real.volume_Ioc]; finiteness⟩
    refine (integrable_const pCap).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs,he u hu.1]
    exact cold_bound hW ht ht' μ (le_of_lt hu.1) a
  · have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (1/2:ℝ)-2 < -1) h₁
    refine (Integrable.const_mul hi (logPrice W)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h := hb u (le_of_lt hu)
    rw [Real.norm_eq_abs,he u h.1]
    exact h.2

end DirtyBH.Neutral
