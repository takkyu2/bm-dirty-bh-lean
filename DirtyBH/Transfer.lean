module

public import DirtyBH.FilterBand
public import DirtyBH.Probe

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

set_option maxHeartbeats 800000 in
theorem probe_eq (hg : windowed g) (ht : 0 < t) (μ : ℝ) (a : Bool) (n : ℕ) :
    boxProbe g t μ a n = localDip g t μ a n := by
  funext v
  let H : Mat (Patch (n+1)) := ham v μ (localJ t (n+1))
  have hh : Hᵀ = H := ham_symm v μ (patch_g ht _).symm
  have he (u : ℝ) (i : Site) :
      (limUnder atTop fun β => paired H β u (hop (placeAt (n+1) i) (placeAt (n+1) i))
        (hop (root (n+1)) (root (n+1)))) =
        ground H (heat H (-u) * hop (placeAt (n+1) i) (placeAt (n+1) i) * heat H u * hop (root (n+1)) (root (n+1))) := by
    apply Tendsto.limUnder_eq
    refine (cooling hh _).congr ?_
    intro β
    rw [paired,sub_eq_add_neg,← heat_mul]
    simp only [mul_assoc]
  change (∑ i ∈ frame (len n), lin a i * ∑ j, (g j).1 *
    limUnder atTop (fun β => paired H β (g j).2 (hop (placeAt (n+1) i) (placeAt (n+1) i))
      (hop (placeAt (n+1) 0) (placeAt (n+1) 0)))) = _
  simp only [Neutral.place_zero,he,localDip,dip,localGram,gram_raw hg,tones]
  rfl

theorem filter_transfer (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {K x y : ℝ} (h : transport W t μ a K R) (hx : 0 < x) (hy : x < y) :
    ∃ s ζ : ℝ, 0 < s ∧ 0 < ζ ∧ ζ < 1 ∧
      ∀ r : ℝ, 0 < r → ∀ m : ℕ, ∃ k : ℕ, ∃ g : Fin k → ℝ × ℝ,
        (∀ i, 0 < (g i).2) ∧ (∑ i, |(g i).1|) = 8^(m+1) ∧
        (∀ E : ℝ, (∑ i, (g i).1 * Real.exp (-E*(g i).2)) =
          (4*Real.exp (-E*(s/r))*(1-Real.exp (-E*(s/r))))^(m+1)) ∧
        ∀ n : ℕ, 4 ≤ n ∧ (t ≤ W/2^64 ∨ 41 ≤ n) →
          Real.pi * ((∫ v, boxProbe g t μ a n v^2 ∂sample (ProbeBox (n+1)) W) / probeVolume n -
            65 * probeVolume n * 8^(m+1) * (2^(2^n:ℕ))⁻¹) ≤
            4*(s/r) * (band W x y R r + ζ^m * (Real.pi*K/2)) := by
  obtain ⟨s,hs,h₁,h₂⟩ := inside_time hW hx hy
  obtain ⟨ζ,hz,hz',ho⟩ := bump_cut hs h₁ h₂
  refine ⟨s,ζ,hs,hz,hz',?_⟩
  intro r hr m
  obtain ⟨k,g,hg,hb,hw⟩ := bump_packet (div_pos hs hr) m
  refine ⟨k,g,hg.1,hb,hw,?_⟩
  intro n hn
  rw [probe_eq hg ht μ a n,← hb]
  have hd := dipole_response hg hW ht ht' h hn
  refine le_trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
    (response_le hg hW ht ht' h hz.le (div_pos hs hr) hw (ho r hr))
  exact sub_le_iff_le_add.mpr hd

end DirtyBH.Band
