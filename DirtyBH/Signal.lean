module

public import DirtyBH.Scaled

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Band

open HC Wire Scale Pressure Optics Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}
variable {L k n : ℕ} {u r : ℝ} {R : Measure ℝ} {a : Bool}
variable {g : Packet k}

/-- Finite-volume task. The width of the interval in log frequency doubles at each step. -/
def signal (W t μ : ℝ) (a : Bool) : Prop :=
  ∀ s c d : ℝ, 0 < s → 0 < c → 0 < d →
  ∀ᶠ n in atTop, ∀ u, shell c u n → ∀ k, ∀ g : Packet k, windowed g →
    (∀ E, wave g E = bump (s / Real.exp (-u)) E ^ ((2^n:ℕ)+1)) →
    Real.exp (-u)^2 / Real.exp (d*u) ≤
      ∫ v, localDip g t μ a (n+3) v^2 ∂iid (Patch (n+3+1)) W

theorem flip_signal (hW : 0 < W) (ht : 0 < t) (h : signal W t (-μ) a) :
    signal W t μ a := by
  intro s c d hs hc hd
  filter_upwards [h s c d hs hc hd] with n h₀ u hu k g hg hw
  rw [Hole.dip_average g hW ht μ]
  exact h₀ u hu k g hg hw

set_option maxHeartbeats 600000 in
theorem signal_exponents (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {K x y : ℝ} (h : transport W t μ a K R) (hx : 0 < x) (hy : x < y)
    (hl : signal W t μ a) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < band W x y R r) ∧
    Tendsto (fun r => Real.log (band W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 3) ∧
    Tendsto (fun r => Real.log (conductivity W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 2) := by
  apply exponents_of_lower hW ht ht' h hx hy
  intro δ hδ
  let d := min 1 (δ/3)
  have hd : 0 < d := lt_min one_pos (by positivity)
  have hd' : d ≤ 1 := min_le_left _ _
  have hd'' : d ≤ δ/3 := min_le_right _ _
  obtain ⟨s,hs,h₁,h₂⟩ := inside_time hW hx hy
  obtain ⟨ζ,hz,hz',ho⟩ := bump_cut hs h₁ h₂
  obtain ⟨c,hc,he⟩ := suppress hz hz'
  apply cover hc
  filter_upwards [eventually_ge_atTop 41,hl s c d hs hc hd,budget_exp hc hd,
    get_X hc hd hd' (8*s*(1+|Real.pi*K/2|)/Real.pi)] with n hn hsig hb hX u hu
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  obtain ⟨ha,hb',hrx⟩ := hX u hu
  obtain ⟨hz₀,herr⟩ := he n (by omega) u hu
  let r := Real.exp (-u)
  have hr : 0 < r := Real.exp_pos _
  obtain ⟨k,g,hg,hsize,hw⟩ := bump_packet (div_pos hs hr) (2^n)
  have har := dipole_response hg hW ht ht' h (n := n+3) ⟨by omega,Or.inr (by omega)⟩
  have hupper := response_le hg hW ht ht' h hz.le (div_pos hs hr) hw (ho r hr)
  have hlow := hsig u hu k g hg hw
  refine le_trans ?_ (scaled hr ha hrx hs hb' (budget_pos _) (hb u hu)
    hlow herr (by positivity) hz₀ ?_)
  · unfold r
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_nat_mul,
      ← Real.exp_nat_mul,← Real.exp_sub,Real.exp_le_exp]
    push_cast
    nlinarith
  · refine le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) Real.pi_pos.le) hupper
    rwa [hsize,mul_assoc (65 * _)] at har

end DirtyBH.Band
