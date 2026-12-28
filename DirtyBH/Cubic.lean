module

public import DirtyBH.Inverse
public import DirtyBH.LogDecay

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

def decayWeight (u E : ℝ) := kernel u E / E^2

theorem weight_meas : StronglyMeasurable (Function.uncurry decayWeight) := by
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry decayWeight kernel
  fun_prop

theorem weight_int (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) (hu : 0 ≤ u) : Integrable (decayWeight u) R := by
  refine (second_inverse hW ht ht' h).mono' (by
    apply Measurable.aestronglyMeasurable
    unfold decayWeight kernel
    fun_prop) ?_
  filter_upwards [h.2.1] with E he
  rw [decayWeight,norm_div,Real.norm_eq_abs (E^2),abs_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_right (ker_le he hu) (sq_nonneg _)

theorem weight_integral (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) (hu : 0 < u) :
    ∫ E, decayWeight u E ∂R = coldP W t μ u a := by
  have hi := second_inverse hW ht ht' h
  have hm : Tendsto (fun s => ∫ E, dropWeight s E ∂R) atTop (𝓝 (∫ E, 1/E^2 ∂R)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · filter_upwards [eventually_gt_atTop 0] with s hs
      exact (drop_int hW ht ht' h hs).1.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with s hs
      filter_upwards [h.2.1] with E he
      rw [Real.norm_eq_abs,abs_of_nonneg (drop_nn hs.le he),dropWeight]
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) (sq_nonneg _)
    · filter_upwards [support_positive hW ht ht' h] with E he
      have hh := ((exp_decay he).const_sub 1).div_const (E^2)
      rw [sub_zero] at hh
      exact hh
  have h0 : (∫ E, 1/E^2 ∂R) = coldP W t μ 0 a := by
    have ht₀ := (moment_decay hW ht ht' μ a).const_sub (coldP W t μ 0 a)
    rw [sub_zero] at ht₀
    apply tendsto_nhds_unique hm
    refine ht₀.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact (drop_int hW ht ht' h hs).2.symm
  have hf : decayWeight u = fun E => 1/E^2 - dropWeight u E := by
    ext E
    simp only [decayWeight,dropWeight]; ring
  rw [hf,integral_sub hi (drop_int hW ht ht' h hu).1,h0,(drop_int hW ht ht' h hu).2,sub_sub_cancel]

theorem third_inverse (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) : Integrable (fun E => 1/E^3) R := by
  have := h.1
  let A := volume.restrict (Set.Ioi (0:ℝ))
  have hi : Integrable (Function.uncurry decayWeight) (A.prod R) := by
    rw [integrable_prod_iff weight_meas.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact weight_int hW ht ht' h (le_of_lt hs)
    · have hi := moment_integrable hW ht ht' μ a (weight_meas.integral_prod_right (ν := R))
        (fun s hs => weight_integral hW ht ht' h hs)
      refine Integrable.congr hi ?_
      filter_upwards with s
      refine integral_congr_ae (Eventually.of_forall fun E => ?_)
      change decayWeight s E = ‖decayWeight s E‖
      rw [Real.norm_eq_abs,abs_of_nonneg
        (show 0 ≤ decayWeight s E from div_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  refine hi.integral_prod_right.congr ?_
  filter_upwards [support_positive hW ht ht' h] with E he
  simp only [Function.uncurry_apply_pair,A,decayWeight,kernel]
  rw [integral_div,integral_exp_mul_Ioi (neg_lt_zero.mpr he),mul_zero,Real.exp_zero]
  field_simp


theorem quadratic_response (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) :
    Tendsto (fun ν => matsubara K R ν / ν^2) (𝓝[>] 0) (𝓝 (2 * ∫ E, 1/E^3 ∂R)) := by
  have hp := support_positive hW ht ht' h
  have hi := third_inverse hW ht ht' h
  have hm (ν : ℝ) := matsubara_eq hW ht ht' h ν
  have hd : Tendsto (fun ν => ∫ E, absorb ν E / ν^2 ∂R) (𝓝[>] 0) (𝓝 (∫ E, 1/E^3 ∂R)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · exact Eventually.of_forall fun ν => ((hm ν).1.div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ν hν
      change 0 < ν at hν
      filter_upwards [hp] with E hE
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (absorb_nonneg _ hE) (sq_nonneg _)),absorb]
      field_simp
      nlinarith [sq_nonneg ν]
    · filter_upwards [hp] with E hE
      have hc : ContinuousAt (fun ν : ℝ => 1 / (E * (E^2 + ν^2))) 0 := by
        fun_prop (disch := positivity)
      have hh := hc.continuousWithinAt (s := Set.Ioi 0)
      rw [ContinuousWithinAt,show 1/(E*(E^2+(0:ℝ)^2)) = 1/E^3 by ring] at hh
      refine hh.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ν hν
      change 0 < ν at hν
      unfold absorb
      field_simp
  apply (hd.const_mul 2).congr
  intro ν
  rw [(hm ν).2,integral_div,mul_div_assoc]

theorem coefficient_pos (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) (hk : 0 < K) :
    0 < 2 * ∫ E, 1/E^3 ∂R := by
  have hp := support_positive hW ht ht' h
  have hi := third_inverse hW ht ht' h
  apply mul_pos (by norm_num)
  have hn : 0 ≤ᵐ[R] fun E : ℝ => 1/E^3 := hp.mono fun _ he => by dsimp; positivity
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  have hz' : (fun E : ℝ => E⁻¹) =ᵐ[R] 0 := by
    filter_upwards [hp,hz] with E hE h'
    change 1/E^3 = 0 at h'
    exact False.elim ((ne_of_gt (by positivity : 0 < 1/E^3)) h')
  rw [(drude_sum hW ht ht' h).2,integral_congr_ae hz',Pi.zero_def,integral_zero,mul_zero] at hk
  exact lt_irrefl _ hk

end DirtyBH.Optics
