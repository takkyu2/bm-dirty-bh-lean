module

public import DirtyBH.Bump
public import DirtyBH.DipoleMean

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

variable {x y s E K : ℝ}

/-- Outside the open band, the filter decays geometrically even at either endpoint. -/
theorem bump_cut (hs : 0 < s)
    (hlo : 1/2 < kernel s (x*W)) (hhi : kernel s (y*W) < 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ ∀ r : ℝ, 0 < r → ∀ E : ℝ,
      E ∉ Set.Ioo (x*W*r) (y*W*r) → bump (s/r) E ≤ ζ := by
  let ζ := max (bump s (x*W)) (bump s (y*W))
  have h₁ : 0 < kernel s (y*W) := Real.exp_pos _
  have h₂ : 0 < bump s (y*W) := mul_pos (mul_pos (by norm_num) h₁) (by linarith)
  refine ⟨ζ,lt_of_lt_of_le h₂ (le_max_right _ _),max_lt ?_ ?_,?_⟩
  · unfold bump
    nlinarith only [sq_pos_of_pos (sub_pos.mpr hlo)]
  · unfold bump
    nlinarith only [sq_pos_of_pos (sub_pos.mpr hhi)]
  intro r hr E he
  have h (z : ℝ) : kernel (s/r) (z*r) = kernel s z := by
    unfold kernel; congr 1; field_simp
  rcases le_or_gt E (x*W*r) with h₃|h₃
  · have h₄ : kernel s (x*W) ≤ kernel (s/r) E := by
      rw [← h,kernel,kernel,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (neg_le_neg h₃) (by positivity)
    refine le_trans ?_ (le_max_left _ _)
    unfold bump
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₄)
      (show 0 ≤ kernel (s/r) E + kernel s (x*W) - 1 by linarith)]
  · have h₄ : kernel (s/r) E ≤ kernel s (y*W) := by
      rw [← h,kernel,kernel,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (le_of_not_gt fun h' => he ⟨h₃,h'⟩)) (by positivity)
    refine le_trans ?_ (le_max_right _ _)
    unfold bump
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₄)
      (show 0 ≤ 1 - kernel (s/r) E - kernel s (y*W) by linarith)]

theorem inside_time (hW : 0 < W) (hx : 0 < x) (hy : x < y) :
    ∃ s : ℝ, 0 < s ∧ 1/2 < kernel s (x*W) ∧ kernel s (y*W) < 1/2 := by
  let s := Real.log 2 / (((x+y)/2)*W)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < s := by unfold s; have := hx.trans hy; positivity
  have he : kernel s (((x+y)/2)*W) = 1/2 := by
    unfold kernel
    have h : 0 < (x+y)/2*W := by have := hx.trans hy; positivity
    rw [neg_mul,show (x+y)/2*W*s = Real.log 2 by unfold s; exact mul_div_cancel₀ _ h.ne',
      Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]
  refine ⟨s,hp,?_,?_⟩ <;> rw [← he,kernel,kernel,Real.exp_lt_exp] <;>
    exact mul_lt_mul_of_pos_right (neg_lt_neg
      (mul_lt_mul_of_pos_right (by linarith) hW)) hp

theorem response_le (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) {m : ℕ} {ζ : ℝ} (hz : 0 ≤ ζ) (hu : 0 < u)
    (hw : ∀ E, wave g E = bump u E ^ (m+1))
    (ho : ∀ E, E ∉ Set.Ioo (x*W*r) (y*W*r) → bump u E ≤ ζ) :
    Real.pi * response g R ≤
      4*u * (band W x y R r + ζ^m * (Real.pi*K/2)) := by
  let S := Set.Ioo (x*W*r) (y*W*r)
  have hp := support_positive hW ht ht' h
  have hi := optical_int hW ht ht' h
  have he : Real.pi*K/2 = ∫ E, Real.pi/E ∂R := by
    rw [← (optical_total hW ht ht' h).2,optical_eq hp MeasurableSet.univ,setIntegral_univ]
  have hs : MeasurableSet S := measurableSet_Ioo
  have hh : band W x y R r = ∫ E, S.indicator (fun x => Real.pi/x) E ∂R := by
    rw [integral_indicator hs]
    exact optical_eq hp hs
  rw [hh,he,← integral_const_mul,← integral_add (hi.indicator hs) (hi.const_mul _),
    ← integral_const_mul,response,← integral_const_mul]
  apply integral_mono_ae ((response_eq hW ht ht' h hg).1.const_mul _)
    (((hi.indicator hs).add (hi.const_mul _)).const_mul _)
  filter_upwards [hp] with E hE
  rw [hw,pow_succ,Pi.add_apply]
  have hd {B : ℝ} (hb : bump u E ≤ B) :
      Real.pi * (bump u E ^ m * bump u E / E ^2) ≤ 4*u * (B^m * (Real.pi/E)) := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (bump_range hu hE.le).1 hb m)
        (bump_lin hu hE.le) (bump_range hu hE.le).1
        (pow_nonneg ((bump_range hu hE.le).1.trans hb) _)) (sq_nonneg E)) Real.pi_pos.le).trans_eq ?_
    field_simp
  by_cases hS : E ∈ S
  · rw [Set.indicator_of_mem hS]
    have h' := hd (bump_range hu hE.le).2
    rw [one_pow,one_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  · rw [Set.indicator_of_notMem hS,zero_add]
    exact hd (ho E hS)

end DirtyBH.Band
