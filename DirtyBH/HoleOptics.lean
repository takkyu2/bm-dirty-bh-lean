module

public import DirtyBH.HoleMean

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Hole

open HC Wire Scale Pressure Optics Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}
variable {L k n : ℕ} {u r : ℝ} {R : Measure ℝ} {a : Bool}

theorem moment (hW : 0 < W) (ht : 0 < t) (μ u : ℝ) (a : Bool) :
    coldP W t μ u a = coldP W t (-μ) u a := by
  have h (i : Site) : zeroObs W t μ u false i i 0 = zeroObs W t (-μ) u false i i 0 := by
    refine congrArg (limUnder atTop) (funext fun n => ?_)
    have G := patch_g ht (n+1)
    have e : placeAt (n+1) 0 = root (n+1) := by
      apply Subtype.ext
      exact placeAt_val (by simp [frame_mem,len_pos]) le_rfl
    unfold frozenObs
    rw [e]
    refine Eq.trans ?_ (reflect hW fun v =>
      frozen false (ham v (-μ) (localJ t (n+1))) u (placeAt _ i) (placeAt _ i) (root _) (root _))
    exact integral_congr_ae (Eventually.of_forall fun v =>
      frozen_density v μ G.nn G.symm (patch_loop _ _) u _ _)
  simp only [coldP,Optics.piece,h]

def tilt (R : Measure ℝ) := R.withDensity fun E => ENNReal.ofReal (1/E^2)

theorem untilt (hp : ∀ᵐ E ∂R, 0 < E) :
    (tilt R).withDensity (fun E => ENNReal.ofReal (E^2)) = R := by
  rw [tilt,← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine Eq.trans (withDensity_congr_ae ?_) withDensity_one
  filter_upwards [hp] with E he
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ (by positivity),
    ENNReal.ofReal_one,Pi.one_apply]

variable {K K' : ℝ} {R' : Measure ℝ}

theorem tilted (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) :
    IsFiniteMeasure (tilt R) ∧ Integrable (weight 1) (tilt R) ∧
      ∀ u > 0, lap (tilt R) u = coldP W t μ u a := by
  have hf : IsFiniteMeasure (tilt R) := by
    refine ⟨?_⟩
    rw [tilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (second_inverse hW ht ht' h)
        (Eventually.of_forall (fun E => div_nonneg zero_le_one (sq_nonneg E)))]
    exact ENNReal.ofReal_lt_top
  have hd : ∀ᵐ E ∂tilt R, 0 ≤ E := by
    rw [ae_iff]
    exact withDensity_absolutelyContinuous _ _ (ae_iff.mp h.2.1)
  refine ⟨hf,(integrable_const _).add ((integrable_const (1:ℝ)).mono'
    (ker_ct _).aestronglyMeasurable (hd.mono fun _ he => ker_le he zero_le_one)),?_⟩
  intro u hu
  rw [lap,tilt,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun E => ENNReal.ofReal_lt_top),← weight_integral hW ht ht' h hu]
  apply integral_congr_ae
  filter_upwards with E
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,decayWeight]
  ring

theorem transport_eq (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) (h' : transport W t (-μ) a K' R') :
    K = K' ∧ R = R' := by
  obtain ⟨_,hi,he⟩ := tilted hW ht ht' h
  obtain ⟨_,hi',he'⟩ := tilted hW ht ht' h'
  have e : tilt R = tilt R' := by
    refine unique_strip one_pos hi hi' fun n => ?_
    have hn := (half_pos one_pos).trans (times_mem one_pos n).1
    rw [he _ hn,he' _ hn,moment hW ht]
  have er : R = R' := by
    rw [← untilt (support_positive hW ht ht' h),e,untilt (support_positive hW ht ht' h')]
  refine ⟨?_,er⟩
  rw [(drude_sum hW ht ht' h).2,(drude_sum hW ht ht' h').2,er]

end DirtyBH.Hole
