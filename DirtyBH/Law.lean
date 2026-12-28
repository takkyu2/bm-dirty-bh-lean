module

public import DirtyBH.Statement

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.HC


variable {I : Type} [Fintype I] {W η : ℝ}

def flat (W : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2*W))⁻¹ • volume.restrict (Set.Icc (-W) W)

def iid (I : Type) [Fintype I] (W : ℝ) : Measure (I → ℝ) :=
  Measure.pi (fun _ => flat W)

def box (I : Type) (a b : ℝ) := Set.Icc (fun _ : I => a) (fun _ => b)

theorem flat_prob (hW : 0 < W) : IsProbabilityMeasure (flat W) := by
  refine ⟨?_⟩
  rw [flat,_root_.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    Real.volume_Icc,show W - -W = 2*W by ring]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

theorem iid_prob (hW : 0 < W) : IsProbabilityMeasure (iid I W) := by
  let _ := flat_prob hW
  unfold iid
  infer_instance

theorem iid_eq (I : Type) [Fintype I] (hW : 0 < W) :
    iid I W = ((ENNReal.ofReal (2*W))⁻¹ ^ Fintype.card I) •
      volume.restrict (box I (-W) W) := by
  let _ := flat_prob hW
  rw [iid,box,← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
  refine Measure.pi_eq (fun s _ => ?_)
  rw [_root_.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [flat,_root_.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,prod_const,card_univ]

theorem iid_integral (hW : 0 < W) (f : (I → ℝ) → ℝ) :
    (∫ v, f v ∂iid I W) = (∫ v in box I (-W) W, f v) / ((2*W)^Fintype.card I) := by
  rw [iid_eq I hW,integral_smul_measure,ENNReal.toReal_pow,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,inv_pow,div_eq_mul_inv,mul_comm]

theorem iid_int {f : (I → ℝ) → ℝ} (hW : 0 < W) (hf : Continuous f) :
    Integrable f (iid I W) := by
  rw [iid_eq I hW]
  exact hf.integrableOn_Icc.integrable.smul_measure (by finiteness)

theorem vol_box (I : Type) [Fintype I] {a b : ℝ} (h : a ≤ b) :
    volume.real (box I a b) = (b-a)^Fintype.card I := by
  rw [measureReal_def,box,Real.volume_Icc_pi,ENNReal.toReal_prod]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

theorem diff_pow (hW : 0 < W) (_he : 0 ≤ η) (hw : η ≤ W) (n : ℕ) :
    (2*W)^n - (2*W-2*η)^n ≤ n * (η/W) * (2*W)^n := by
  have hk : η/W ≤ 1 := (div_le_one hW).mpr hw
  have h := mul_le_mul_of_nonneg_right (one_add_mul_le_pow (show -2 ≤ - (η/W) by linarith)
    n) (show 0 ≤ (2*W)^n by positivity)
  rw [← mul_pow,show (1+ -(η/W))*(2*W) = 2*W-2*η by field_simp; ring] at h
  linarith

theorem shell (hW : 0 < W) (he : 0 ≤ η) (hw : η ≤ W)
    {C : ℝ} (hC : 0 ≤ C) (f : (I → ℝ) → ℝ)
    (hf : Continuous f) (hr : ∀ v, f v ∈ Set.Icc (0:ℝ) C) :
    (∫ v, f v - f (v + fun _ => 2*η) ∂iid I W) ≤ C * (Fintype.card I * (η/W)) := by
  let s := box I (-W) W
  let t := box I (-W+2*η) W
  let a : I → ℝ := fun _ => 2*η
  have ht : t ⊆ s :=
    Set.Icc_subset_Icc (fun _ => show -W ≤ -W + 2*η by linarith) le_rfl
  have hi : t ⊆ (fun v => v + a) '' s := by
    unfold s box
    rw [Set.image_add_const_Icc]
    exact Set.Icc_subset_Icc le_rfl (fun _ => show W ≤ W + 2*η by linarith)
  have h₁ : (∫ v in t, C - f v) ≤ ∫ v in s, C - f v :=
    integral_mono_measure (Measure.restrict_mono ht le_rfl)
      (ae_of_all _ fun v => sub_nonneg.mpr (hr v).2)
      (continuous_const.sub hf).integrableOn_Icc
  unfold t s box at h₁
  rw [integral_sub (continuous_const.integrableOn_Icc) hf.integrableOn_Icc,
    integral_sub (continuous_const.integrableOn_Icc) hf.integrableOn_Icc,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at h₁
  change volume.real t * C - (∫ v in t, f v) ≤ volume.real s * C - ∫ v in s, f v at h₁
  have h₂ : (∫ v in t, f v) ≤ ∫ v in s, f (v+a) := by
    rw [← (measurePreserving_add_right volume a).setIntegral_image_emb
      (MeasurableEquiv.addRight a).measurableEmbedding]
    apply integral_mono_measure (Measure.restrict_mono hi le_rfl) (ae_of_all _ fun v => (hr v).1)
    unfold s box
    rw [Set.image_add_const_Icc]
    exact hf.integrableOn_Icc
  have h₃ : volume.real s - volume.real t ≤ Fintype.card I * (η/W) * (2*W)^Fintype.card I := by
    unfold s t
    rw [vol_box _ (by linarith : -W ≤ W),vol_box _ (by linarith : -W + 2*η ≤ W),
      show W - -W = 2*W by ring,show W - (-W+2*η) = 2*W-2*η by ring]
    exact diff_pow hW he hw _
  rw [iid_integral hW,div_le_iff₀ (by positivity)]
  have hct : Continuous (fun v => f (v + a)) := hf.comp (continuous_id.add continuous_const)
  change (∫ v in s, f v - f (v+a)) ≤ _
  rw [integral_sub (show IntegrableOn f s volume from hf.integrableOn_Icc)
    (show IntegrableOn _ s volume from hct.integrableOn_Icc)]
  linarith [mul_le_mul_of_nonneg_left h₃ hC]

end DirtyBH.HC
