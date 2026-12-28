module

public import DirtyBH.OpticalMass

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}

open Spectral Neutral
variable {u E K ν : ℝ} {R : Measure ℝ} {a : Bool}


theorem squeeze_exponent {f : ℝ → ℝ} {p : ℝ}
    (hl : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ), r^(p+δ) ≤ f r)
    (hu : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ), f r ≤ r^(p-δ)) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < f r) ∧
    Tendsto (fun r => Real.log (f r) / Real.log r) (𝓝[>] 0) (𝓝 p) := by
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < f r := by
    filter_upwards [self_mem_nhdsWithin,hl 1 one_pos] with r hr h
    exact (Real.rpow_pos_of_pos hr _).trans_le h
  refine ⟨hp,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [self_mem_nhdsWithin,hp,hl _ (half_pos he),hu _ (half_pos he),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r hr hp' h₁ h₂ hr'
  change 0 < r at hr
  have hn := Real.log_neg hr hr'
  have hl' := Real.log_le_log (Real.rpow_pos_of_pos hr _) h₁
  have hu' := Real.log_le_log hp' h₂
  rw [Real.log_rpow hr] at hl' hu'
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [he,(div_le_iff_of_neg hn).mpr hl',(le_div_iff_of_neg hn).mpr hu']

theorem remove_width {f : ℝ → ℝ} {c p : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < f r)
    (hl : Tendsto (fun r => Real.log (f r) / Real.log r) (𝓝[>] 0) (𝓝 p)) :
    Tendsto (fun r => Real.log (f r / (c*r)) / Real.log r) (𝓝[>] 0) (𝓝 (p-1)) := by
  have h := (hl.sub ((tendsto_const_nhds (x := Real.log c)).div_atBot
    Real.tendsto_log_nhdsGT_zero)).sub_const 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hp,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with r h₁ hr h₂
  change 0 < r at hr
  have hn := (Real.log_neg hr h₂).ne
  rw [Real.log_div h₁.ne' (by positivity),Real.log_mul hc.ne' hr.ne']
  field_simp
  ring

theorem exponents_of_lower (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) {x y : ℝ} (hx : 0 < x) (hy : x < y)
    (hl : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ), r^(3+δ) ≤ band W x y R r) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < band W x y R r) ∧
    Tendsto (fun r => Real.log (band W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 3) ∧
    Tendsto (fun r => Real.log (conductivity W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 2) := by
  obtain ⟨hp,he⟩ := squeeze_exponent hl (fun _ hd => band_upper hW ht ht' h hx hy hd)
  refine ⟨hp,he,?_⟩
  have hc := remove_width (mul_pos (sub_pos.mpr hy) hW) hp he
  rw [show (3:ℝ)-1=2 by norm_num] at hc
  exact hc

end DirtyBH.Optics
