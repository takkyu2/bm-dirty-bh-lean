module

public import DirtyBH.GramCut

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Band

open HC Wire Scale Pressure Optics Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L k n : ℕ} {u r : ℝ} {R : Measure ℝ} {a : Bool}

def freq (L : ℕ) : ℝ := (2*Real.pi)/L
def arg (a : Bool) (x : Torus L) := freq L * (axis a x).val

theorem freq_pos (hL : 0 < L) : 0 < freq L := by unfold freq; positivity

theorem freq_lim : Tendsto freq atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem phase (a : Bool) (x y : Torus L) :
    Real.sin (freq L * direction a y x) = Real.sin (arg a y - arg a x) ∧
    Real.cos (freq L * direction a y x) = Real.cos (arg a y - arg a x) := by
  have hL : L ≠ 0 := ne_of_gt (Nat.zero_lt_of_lt x.1.isLt)
  have he : freq L * (L:ℝ) = 2 * Real.pi := by
    unfold freq; field_simp
  rw [dir_val]
  unfold offset arg
  dsimp only
  split_ifs <;> push_cast <;> simp only [mul_sub,mul_add,he,Real.sin_sub_two_pi,
    Real.cos_sub_two_pi,Real.sin_add_two_pi,Real.cos_add_two_pi,and_self]

def first (q d : ℝ) := d * Real.sinc (q*d)
def second (q d : ℝ) := d^2/2 * Real.sinc (q*d/2)^2

theorem first_eq {q : ℝ} (hq : 0 < q) (d : ℝ) : first q d = Real.sin (q*d) / q := by
  by_cases hd : d = 0
  · simp [first,hd]
  rw [first,Real.sinc_of_ne_zero (mul_ne_zero hq.ne' hd)]
  field_simp

theorem second_eq {q : ℝ} (hq : 0 < q) (d : ℝ) :
    second q d = (1 - Real.cos (q*d)) / q^2 := by
  by_cases hd : d = 0
  · simp [second,hd]
  have he := Real.cos_two_mul (q*d/2)
  rw [show 2*(q*d/2) = q*d by ring] at he
  rw [second,Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero hq.ne' hd) two_ne_zero),he]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (d*q/2)]

theorem first_le (q d : ℝ) : |first q d| ≤ |d| := by
  rw [first,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

theorem second_le (q d : ℝ) : |second q d| ≤ d^2/2 := by
  rw [second,abs_mul,abs_of_nonneg (by positivity : 0 ≤ d^2/2),abs_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))

theorem first_lim (d : ℝ) : Tendsto (fun L => first (freq L) d) atTop (𝓝 d) := by
  have h : Continuous (fun q => first q d) := by unfold first; fun_prop
  simpa [Function.comp_def,first] using! (h.tendsto 0).comp freq_lim

theorem second_lim (d : ℝ) : Tendsto (fun L => second (freq L) d) atTop (𝓝 (d^2/2)) := by
  have h : Continuous (fun q => second q d) := by unfold second; fun_prop
  simpa [Function.comp_def,second] using! (h.tendsto 0).comp freq_lim

end DirtyBH.Band
