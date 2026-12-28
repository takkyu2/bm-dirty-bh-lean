module

public import DirtyBH.SumRule

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


open Spectral
variable {u E K ν : ℝ} {R : Measure ℝ} {a : Bool}

def dropWeight (u E : ℝ) := (1 - kernel u E) / E^2

theorem drop_int (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) (hu : 0 < u) :
    Integrable (dropWeight u) R ∧ ∫ E, dropWeight u E ∂R =
      coldP W t μ 0 a - coldP W t μ u a := by
  have := h.1
  obtain ⟨hi,hk⟩ := drude_sum hW ht ht' h
  obtain ⟨ha,he⟩ := ramp_formula h.2.1 hu.le
  have hh : dropWeight u =ᵐ[R] fun E => u * E⁻¹ - arch u E := by
    filter_upwards [support_positive hW ht ht' h] with E hE
    rw [dropWeight,arch_eq hE]
    ring
  refine ⟨((hi.const_mul u).sub ha).congr hh.symm,?_⟩
  rw [integral_congr_ae hh,integral_sub (hi.const_mul u) ha,integral_const_mul,← he]
  linarith [transport_ward hW ht ht' h hu,congrArg (u * ·) hk]

theorem drop_nn (hu : 0 ≤ u) (he : 0 ≤ E) : 0 ≤ dropWeight u E := by
  have h := ker_le he hu
  rw [Real.norm_eq_abs] at h
  exact div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans h)) (sq_nonneg _)

theorem second_inverse (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) : Integrable (fun E => 1/E^2) R := by
  refine finite_lim (f := dropWeight) (M := pCap+pCap) (by apply Measurable.aestronglyMeasurable; fun_prop)
    (fun _ hu => (drop_int hW ht ht' h hu).1)
    (fun _ hu => h.2.1.mono fun _ he => drop_nn hu.le he) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with u hu
    rw [(drop_int hW ht ht' h hu).2]
    exact (le_abs_self _).trans ((abs_sub _ _).trans
      (add_le_add (cold_bound hW ht ht' μ le_rfl a) (cold_bound hW ht ht' μ hu.le a)))
  · filter_upwards [support_positive hW ht ht' h] with E he
    have hh := ((exp_decay he).const_sub 1).div_const (E^2)
    rw [sub_zero] at hh
    exact hh

def absorb (ν E : ℝ) := ν^2 / (E * (E^2 + ν^2))

theorem absorb_nonneg (ν : ℝ) (h : 0 < E) : 0 ≤ absorb ν E := by unfold absorb; positivity

theorem absorb_le (ν : ℝ) (h : 0 < E) : absorb ν E ≤ E⁻¹ := by
  rw [absorb,← one_div,div_le_div_iff₀ (by positivity) h]
  nlinarith [pow_pos h 3]

theorem matsubara_eq (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) (ν : ℝ) :
    Integrable (absorb ν) R ∧ matsubara K R ν = 2 * ∫ E, absorb ν E ∂R := by
  obtain ⟨hi,hk⟩ := drude_sum hW ht ht' h
  have hp := support_positive hW ht ht' h
  have ha : Integrable (absorb ν) R := hi.mono' (by unfold absorb; apply Measurable.aestronglyMeasurable; fun_prop)
    (hp.mono fun E he => by
      rw [Real.norm_eq_abs,abs_of_nonneg (absorb_nonneg ν he)]
      exact absorb_le ν he)
  refine ⟨ha,?_⟩
  have he : kernelJ ν =ᵐ[R] fun E => E⁻¹ - absorb ν E := by
    filter_upwards [hp] with E hE
    unfold kernelJ absorb
    have : 0 < E^2 + ν^2 := by positivity
    field_simp
    ring
  rw [matsubara,integral_congr_ae he,integral_sub hi ha,hk]
  ring


theorem no_metal (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) :
    Tendsto (matsubara K R) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ν => matsubara K R ν / ν) (𝓝[>] 0) (𝓝 0) := by
  have hp := support_positive hW ht ht' h
  have hi := second_inverse hW ht ht' h
  have hm (ν : ℝ) := matsubara_eq hW ht ht' h ν
  have hd : Tendsto (fun ν => ∫ E, absorb ν E / ν ∂R) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0:ℝ) ∂R)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · exact Eventually.of_forall fun ν => ((hm ν).1.div_const ν).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ν hν
      change 0 < ν at hν
      filter_upwards [hp] with E hE
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (absorb_nonneg _ hE) hν.le),absorb]
      field_simp
      nlinarith [sq_nonneg (E-ν)]
    · filter_upwards [hp] with E hE
      have hc : ContinuousAt (fun ν : ℝ => ν / (E * (E^2 + ν^2))) 0 := by
        fun_prop (disch := positivity)
      have hh := hc.continuousWithinAt (s := Set.Ioi 0)
      rw [ContinuousWithinAt,zero_div] at hh
      refine hh.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ν hν
      change 0 < ν at hν
      unfold absorb
      field_simp
  rw [integral_zero] at hd
  have hh := hd.const_mul 2
  rw [mul_zero] at hh
  have hs : Tendsto (fun ν => matsubara K R ν / ν) (𝓝[>] 0) (𝓝 0) := by
    apply hh.congr
    intro ν
    rw [(hm ν).2,integral_div,mul_div_assoc]
  refine ⟨?_,hs⟩
  have he := hs.mul (show Tendsto (fun ν : ℝ => ν) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  rw [mul_zero] at he
  exact he.congr' (eventually_mem_nhdsWithin.mono fun ν hν =>
    div_mul_cancel₀ _ (ne_of_gt hν))

end DirtyBH.Optics
