module

public import DirtyBH.StripLimit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Spectral

open scoped NNReal

variable {A : Measure ℝ} {M : ℝ}

theorem lap_support [IsFiniteMeasure A] (hi : ∀ b, 0 < b → Integrable (weight b) A)
    (hm : ∀ b, 0 < b → lap A b ≤ M) : ∀ᵐ E ∂A, 0 ≤ E := by
  have h (d : ℝ) (hd : 0 < d) : ∀ᵐ E ∂A, -d < E := by
    let S := Set.Iic (-d)
    have he (u : ℝ) (hu : 0 < u) : A.real S * Real.exp (d*u) ≤ M := by
      change A.real S • Real.exp (d*u) ≤ M
      rw [← setIntegral_const]
      have hu' := exp_int (hi u hu) hu.le le_rfl
      refine (setIntegral_mono_on (integrable_const _) hu'.integrableOn measurableSet_Iic
        (fun E hE => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hu.le))).trans
        ((setIntegral_le_integral hu' (ae_of_all _ (fun _ => (Real.exp_pos _).le))).trans (hm u hu))
      exact le_neg.mpr hE
    have hz : A.real S = 0 := by
      by_contra hn
      have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
      have ht : Tendsto (fun u : ℝ => A.real S * Real.exp (d*u)) atTop atTop :=
        Tendsto.const_mul_atTop hp (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hd))
      obtain ⟨u,hu,hv⟩ := ((eventually_gt_atTop 0).and (ht.eventually (eventually_gt_atTop M))).exists
      exact (he u hu).not_gt hv
    rw [ae_iff]
    simp only [not_lt]
    exact (measureReal_eq_zero_iff (measure_ne_top A S)).mp hz
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h (1 / ((n:ℝ)+1)) (by positivity))] with E hE
  by_contra! ha
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (neg_pos.mpr ha)
  linarith [hE n]

end DirtyBH.Spectral
