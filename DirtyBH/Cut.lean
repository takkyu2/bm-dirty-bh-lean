module

public import DirtyBH.ArcsHeat
public import DirtyBH.Positive

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}

theorem raw_cut (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (D : Finset I) (x y : I) (hx : x ∈ D) {β u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    |rawG H β u x y * part K β - (if y ∈ D then part H β * rawG K β u x y else 0)| ≤
      ∑ i, ∑ j, if i ∉ D ∧ j ∈ D then J i j * rawConv H K β u x y i j else 0 := by
  dsimp only
  rw [← mark_expand]
  by_cases hy : y ∈ D
  · have h := double_source hx hy (thermal v μ J hJ hu) (thermal v μ J hJ (sub_nonneg.mpr hb))
    rw [expand_first,expand_other,heat_mul,heat_mul,sub_add_cancel] at h
    simpa only [hy,↓reduceIte,part] using h
  · have h := single_source hx hy (thermal v μ J hJ hu) (thermal v μ J hJ (sub_nonneg.mpr hb))
    rw [expand_first,heat_mul,sub_add_cancel] at h
    simpa only [hy,↓reduceIte,part,sub_zero] using h

def convolution (β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :=
  (∫ s in (0:ℝ)..u, f s * g (u-s)) +
  (∫ s in (0:ℝ)..β-u, f (s+u) * g (β-s))

theorem conv_raw (H K : Mat I) (β u : ℝ) (x y i j : I) :
    convolution β (fun s => green K β s x j) (fun s => green H β s i y) u =
    rawConv H K β u x y i j / (part H β * part K β) := by
  unfold convolution rawConv green
  simp_rw [div_mul_div_comm,intervalIntegral.integral_div,← add_div]
  rw [mul_comm (part K β)]

theorem divide_cut {a b u v r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (P : Prop) [Decidable P] (h : |u*b - (if P then a*v else 0)| ≤ r) :
    |u/a - (if P then v/b else 0)| ≤ r / (a*b) := by
  have hd := div_le_div_of_nonneg_right h (mul_pos ha hb).le
  rw [show |u*b - (if P then a*v else 0)| / (a*b) =
    |(u*b - (if P then a*v else 0))/(a*b)| by rw [abs_div, abs_of_pos (mul_pos ha hb)]] at hd
  refine le_trans (le_of_eq (congrArg abs ?_)) hd
  split <;> field_simp; ring

theorem normalized_cut (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (D : Finset I) (x y : I) (hx : x ∈ D) {β u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    |green H β u x y - (if y ∈ D then green K β u x y else 0)| ≤
      ∑ i, ∑ j, if i ∉ D ∧ j ∈ D then J i j *
        convolution β (fun s => green K β s x j) (fun s => green H β s i y) u else 0 := by
  have h := divide_cut (part_pos v μ hJ (hu.trans hb))
    (part_pos v μ (nonneg_restrict D hJ) (hu.trans hb)) (y ∈ D)
      (raw_cut v μ hJ D x y hx hu hb)
  dsimp only
  refine h.trans_eq ?_
  simp only [sum_div,conv_raw]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp [mul_div_assoc]

end DirtyBH.Wire
