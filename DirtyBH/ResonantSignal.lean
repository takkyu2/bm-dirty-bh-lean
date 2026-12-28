module

public import DirtyBH.LaneShell

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Band Real
variable {τ c K B s v u z : ℝ} {k n m L : ℕ}

theorem signal_left (a : Bool) (hw : Interior W μ t τ) (ht : t ≤ W/850) :
    Band.signal W t μ a := by
  intro s c d hs hc hd
  obtain ⟨c₀,K,B,v,k,f⟩ := fixed_exists hw hs
  let θ := min (d/40) (1/1000)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hk : 1000*θ ≤ 1 := by linarith only [show θ ≤ 1/1000 from min_le_right _ _]
  have hl : 40*θ ≤ d := by linarith only [show θ ≤ d/40 from min_le_left _ _]
  filter_upwards [eventually_ge_atTop 328,f.eventually,fine_shell hc hθ hk,lane_shell hc hθ k]
    with n hn he hf hy u hu N g hg hwave
  have x := he u _ (hf u hu)
  exact x.signal (hy u hu) a ht (by omega)
    (by linarith only [mul_le_mul_of_nonneg_right hl x.toFine.upos.le]) hg hwave

theorem resonant_signal (a : Bool) (hW : 0 < W) (h : 0 < t) (ht : t ≤ W/850)
    (hl : -W-4*t < μ) (hr : μ < W+4*t) : Band.signal W t μ a := by
  have hs : t ≤ W/850 := ht
  rcases le_total μ 0 with hm|hm
  · obtain ⟨τ,hw⟩ := interior_exists h hs hm hl
    exact signal_left a hw ht
  apply Band.flip_signal hW h
  obtain ⟨τ,hw⟩ := interior_exists h hs (neg_nonpos.mpr hm) (by linarith only [hr])
  exact signal_left a hw ht

theorem resonant_contact {K : ℝ} {a : Bool} {R : Measure ℝ}
    (hW : 0 < W) (h : 0 < t) (ht : t ≤ W/850)
    (hl : -W-4*t < μ) (hr : μ < W+4*t) (htp : transport W t μ a K R) : 0 < K := by
  obtain ⟨hf,hk⟩ := Optics.optical_total hW h ht htp
  obtain ⟨r,hp⟩ := (Band.signal_exponents hW h ht htp one_pos (show (1:ℝ)<2 by norm_num)
    (resonant_signal a hW h ht hl hr)).1.exists
  have hh : 0 < (optical R).real Set.univ :=
    lt_of_lt_of_le hp (measureReal_mono (Set.subset_univ _))
  rw [hk] at hh
  by_contra! hn
  exact hh.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos pi_pos.le hn) (by norm_num))

end DirtyBH.Res
