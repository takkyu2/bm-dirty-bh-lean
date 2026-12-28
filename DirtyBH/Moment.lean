module

public import DirtyBH.Statement

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Spectral

open scoped NNReal

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {V : Type} [AddCommGroup V] [Module ℝ V]

set_option maxHeartbeats 800000 in
theorem represent (L : V →ₗ[ℝ] C(X,ℝ)) (S : V →ₗ[ℝ] ℝ)
    (e : V) (he : L e = 1) (h : ∀ v, 0 ≤ L v → 0 ≤ S v) :
    ∃ A : Measure X, IsFiniteMeasure A ∧ ∀ v, S v = ∫ x, L v x ∂A := by
  have hc : 0 ≤ S e := h e (by rw [he]; exact fun _ => zero_le_one)
  have hb (v : V) : ‖S v‖ ≤ S e * ‖L v‖ := by
    have hi (x : X) : -‖L v‖ ≤ L v x ∧ L v x ≤ ‖L v‖ :=
      abs_le.mp ((Real.norm_eq_abs _).symm.le.trans ((L v).norm_coe_le_norm x))
    have h₁ := h (‖L v‖ • e - v) (by
      rw [map_sub,map_smul,he]
      apply sub_nonneg.mpr
      intro x
      simpa using (hi x).2)
    have h₂ := h (‖L v‖ • e + v) (by
      rw [map_add,map_smul,he]
      intro x
      change 0 ≤ ‖L v‖ • (1:ℝ) + L v x
      simpa [add_comm] using neg_le_iff_add_nonneg.mp (hi x).1)
    rw [map_sub,map_smul,smul_eq_mul] at h₁
    rw [map_add,map_smul,smul_eq_mul] at h₂
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  obtain ⟨r,hr⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have hr' (x : L.range) : L (r x) = (x : C(X,ℝ)) :=
    congrArg Subtype.val (LinearMap.congr_fun hr x)
  let f := S.comp r
  have hf (x : L.range) : ‖f x‖ ≤ S e * ‖x‖ := by
    have hx := hb (r x)
    rw [hr'] at hx
    exact hx
  obtain ⟨g,hg,hn⟩ := exists_extension_norm_eq L.range (f.mkContinuous (S e) hf)
  have hg' (v : V) : g (L v) = S v := by
    let x := L.rangeRestrict v
    have hv := hb (r x - v)
    rw [map_sub,map_sub,hr',show (x:C(X,ℝ)) = L v from rfl,sub_self,norm_zero,mul_zero] at hv
    exact (hg x).trans (sub_eq_zero.mp (norm_le_zero_iff.mp hv))
  have hp (a : C(X,ℝ)) (ha : 0 ≤ a) : 0 ≤ g a := by
    have hd : ‖‖a‖ • (1:C(X,ℝ)) - a‖ ≤ ‖a‖ := by
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
      change ‖‖a‖ • (1:ℝ) - a x‖ ≤ ‖a‖
      rw [smul_eq_mul,mul_one,Real.norm_eq_abs,abs_le]
      have hx : 0 ≤ a x := ha x
      have hy := a.norm_coe_le_norm x
      rw [Real.norm_eq_abs,abs_of_nonneg hx] at hy
      constructor <;> linarith [norm_nonneg a]
    have hh₁ : ‖g‖ ≤ S e := by
      rw [hn]
      exact ContinuousLinearMap.opNorm_le_bound _ hc hf
    have hh := (g.le_opNorm (‖a‖ • (1:C(X,ℝ)) - a)).trans
      (mul_le_mul hh₁ hd (norm_nonneg _) hc)
    rw [map_sub,map_smul,smul_eq_mul,← he,hg',Real.norm_eq_abs] at hh
    linarith [(abs_le.mp hh).2]
  let F : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    { toFun a := g a.toContinuousMap
      map_add' a b := map_add g a.toContinuousMap b.toContinuousMap
      map_smul' c a := map_smul g c a.toContinuousMap
      monotone' := by
        intro a b hab
        have hh := hp (b.toContinuousMap - a.toContinuousMap) (sub_nonneg.mpr hab)
        rw [map_sub] at hh
        exact sub_nonneg.mp hh }
  refine ⟨RealRMK.rieszMeasure F, inferInstance,fun v => ?_⟩
  let a : CompactlySupportedContinuousMap X ℝ := ⟨L v,HasCompactSupport.of_compactSpace _⟩
  exact (hg' v).symm.trans (RealRMK.integral_rieszMeasure F a).symm

end DirtyBH.Spectral
