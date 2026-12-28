module

public import DirtyBH.CurrentLimit
public import DirtyBH.StripLimit
public import DirtyBH.Lehmann

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


open Charge Spectral

variable {u : ℝ} {a : Bool} {v : Torus L → ℝ} {A : Measure ℝ}

theorem skew_flow {D : I → I → ℝ} (h : ∀ i j, J i j * D i j = -(J j i * D j i)) :
    (flow J D)ᵀ = -flow J D := by
  simp only [flow,Matrix.transpose_sum,transpose_smul,hop,transpose_mul,transpose_transpose,
    ← sum_neg_distrib]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h j i,neg_smul]

theorem general_lines {U : (Mat I)ˣ} {e : Conf I → ℝ}
    (h : H = ↑U * diagonal e * ↑U⁻¹) (hu : ↑U⁻¹ = (U.val)ᵀ)
    (β u : ℝ) (X : Mat I) :
    paired H β u X Xᵀ = (∑ i, Real.exp (-β*e i) *
      ∑ j, (rotate U X i j)^2 * kernel u (e j - e i)) / part H β := by
  rw [paired,sub_eq_add_neg,← heat_mul]
  have hh := trace_form h β (heat H (-u) * X * heat H u * Xᵀ)
  conv_lhs at hh => simp only [← mul_assoc]
  simp only [hh,kernel,← entry_form h hu]
  rfl

theorem lines_exist (ht : 0 < t) (μ β : ℝ) (a : Bool) (v : Torus L → ℝ) :
    ∃ A, currentLines t μ β a v A := by
  have hs : (periodic t μ v)ᵀ = periodic t μ v := ham_symm _ _ (torus ht.le).symm
  obtain ⟨U,e,hU,he⟩ := decompose hs
  exact ⟨_,U,e,he,hU,rfl⟩

theorem lines_int (h : currentLines t μ β a v A) (f : ℝ → ℝ) : Integrable f A := by
  obtain ⟨U,e,_,_,hA⟩ := h
  simp only [withDensity_const] at hA
  rw [hA]
  exact integrable_finsetSum_measure.mpr fun i _ => integrable_finsetSum_measure.mpr fun j _ =>
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem lines_lap (ht : 0 < t) (hb : 0 ≤ β) (h : currentLines t μ β a v A) (u : ℝ) :
    lap A u = current t μ β u a v := by
  let H := periodic t μ v
  let X := flow (bond (L := L) t) (direction a)
  have hp : 0 < part H β := part_pos v μ (torus ht.le).nn hb
  have hn : Xᵀ = -X := skew_flow (direction_skew ht a)
  have hex : -paired H β u X X = paired H β u X Xᵀ := by
    rw [hn,paired,paired,mul_neg,trace_neg,neg_div]
  obtain ⟨U,e,he,hu,hA⟩ := h
  simp only [withDensity_const] at hA
  change lap A u = -paired H β u X X / (L:ℝ)^2
  rw [hex,general_lines he hu,lap,hA,integral_finsetSum_measure]
  · simp only [Finset.mul_sum,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum_measure]
    · refine sum_congr rfl fun j _ => ?_
      have hw : 0 ≤ Real.exp (-β*e i) * (rotate U X i j)^2 / part H β / (L:ℝ)^2 := by positivity
      unfold rotate X H at hw
      rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hw,smul_eq_mul]
      unfold rotate X
      ring
    · exact fun j _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  · exact fun i _ => integrable_finsetSum_measure.mpr fun j _ =>
      (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top


theorem kernel_admit (b : ℝ) {ν : ℝ} (hν : 0 < ν) : admissible b (kernelJ ν) := by
  refine ⟨by unfold kernelJ; exact continuous_id.div (by fun_prop) fun _ => by positivity,?_⟩
  have hl : Tendsto (fun E : ℝ => |E⁻¹|) (cocompact ℝ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    simpa only [abs_zero] using (tendsto_inv₀_cobounded (α := ℝ)).abs
  apply squeeze_zero_norm _ hl
  intro E
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (weight_pos _ _)]
  refine (div_le_self (abs_nonneg _) (weight_ge _ _)).trans ?_
  rcases eq_or_ne E 0 with rfl|h
  · simp [kernelJ]
  unfold kernelJ
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ E^2 + ν^2),abs_inv,← one_div,
    div_le_div_iff₀ (by positivity) (abs_pos.mpr h),one_mul,← sq,sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem current_bound (ht : 0 < t) (hu : 0 ≤ u) (hb : u ≤ β)
    (hv : v ∉ many t μ β L) (a : Bool) (hl : 0 < L) : |current t μ β u a v| ≤ coef t := by
  rw [current_eq ht,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (L:ℝ)),
    div_le_iff₀ (by positivity)]
  have he := contraction_bound ht hu hb hv a (fun _ => direction a) zero_le_one (fun k i j h =>
    (dir_edge _ _ _ h).trans (by rw [one_mul]; exact one_le_pow₀ (by simp)))
  exact he.trans_eq (by unfold coef; ring)

theorem mass_lines (ht : 0 < t) (hb : 0 ≤ β) (h : currentLines t μ β a v A)
    (hv : v ∉ many t μ β L) (hl : 0 < L) : (∫ E, weight β E ∂A) ≤ 2 * coef t := by
  have he (E : ℝ) : weight β E = kernel 0 E + kernel β E := by simp [weight,kernel]
  simp_rw [he]
  rw [integral_add (lines_int h _) (lines_int h _),two_mul]
  change lap A 0 + lap A β ≤ _
  rw [lines_lap ht hb h,lines_lap ht hb h]
  exact add_le_add (le_trans (le_abs_self _) (current_bound ht le_rfl hb hv a hl))
    (le_trans (le_abs_self _) (current_bound ht hb le_rfl hv a hl))

end DirtyBH.Optics
