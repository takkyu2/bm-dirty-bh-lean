module

public import DirtyBH.Primitive

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



theorem second_order {P n : ℝ → ℝ} {κ s : ℝ} (hP : ∀ x, HasDerivAt P (n x) x)
    (hn : HasDerivAt n κ μ) (hs : s = 1 ∨ s = -1) :
    Tendsto (curvature P μ (n μ) s) (𝓝[>] 0) (𝓝 κ) := by
  let F := fun h => P (μ + s*h) - P μ - s*n μ*h
  let G := fun h : ℝ => h^2/2
  let F' := fun h => n (μ+s*h)*s - s*n μ
  have hu (h : ℝ) : HasDerivAt (fun z : ℝ => μ + s*z) s h := by
    simpa only [mul_one] using ((hasDerivAt_id' h).const_mul s).const_add μ
  have hf (h : ℝ) : HasDerivAt F (F' h) h := by
    have hd := (((hP _).comp h (hu h)).sub_const (P μ)).sub
      ((hasDerivAt_id' h).const_mul (s*n μ))
    rw [mul_one] at hd
    exact hd
  have hg (h : ℝ) : HasDerivAt G h h := by
    have hd := ((hasDerivAt_id' h).pow 2).div_const 2
    convert hd using 1
    norm_num
  have h₀ : F' 0 = 0 := by simp [F',mul_comm]
  have h₁ : HasDerivAt F' κ 0 := by
    have hv : HasDerivAt n κ (μ+s*0) := by simpa using hn
    have hh := ((hv.comp 0 (hu 0)).mul_const s).sub_const (s*n μ)
    rw [show κ * s * s = κ by rcases hs with rfl|rfl <;> ring] at hh
    exact hh
  have hh : Tendsto (fun h => F' h / h) (𝓝[>] 0) (𝓝 κ) := by
    refine (h₁.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).congr fun h => ?_
    rw [slope_def_field,h₀,sub_zero,sub_zero]
  have h : Tendsto (fun h => F h / G h) (𝓝[>] 0) (𝓝 κ) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (g' := fun h => h) (f' := F')
      (Eventually.of_forall hf) (Eventually.of_forall hg) ?_ ?_ ?_ hh
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact ne_of_gt hh
    · have ht := (hf 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [F] using ht
    · have ht := (hg 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [G] using ht
  refine h.congr fun h => ?_
  unfold F G curvature
  ring

theorem curvature_limit (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hm : |μ| < W/2) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (curvature (bulkP W t) μ (filling W t μ) s) (𝓝[>] 0) (𝓝 (kappa W t μ)) :=
  second_order (bulkP_deriv hW ht (wider hW ht')) (filling_deriv hW ht ht' hm) hs

end DirtyBH.Pressure
