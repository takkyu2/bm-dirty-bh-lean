module

public import DirtyBH.Midpoint

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {B : Basis H} {i j : Conf I} {u d r : ℝ}

theorem Initial.mid (h : Initial B i j d) (hu : 0 ≤ u) (x y : I) :
    |totalWeight B u (B.e i) * green H (2*u) u x y -
      Real.exp (-u*(B.e j-B.e i)) * (source B y i j * source B x i j)| ≤
      (Fintype.card (Conf I):ℝ)^2 * Real.exp (-u*d) := by
  let A := middle B u (B.e i) x y
  let Z := fun p q => if p = i ∧ q = j then A p q else 0
  have hz : (∑ p, ∑ q, Z p q) = Real.exp (-u*(B.e j-B.e i)) *
      (source B y i j * source B x i j) := by
    have he : (∑ p, ∑ q, Z p q) = A i j := by simp [Z,ite_and]
    rw [he]
    unfold A middle
    rw [show B.e i+B.e j-2*B.e i = B.e j-B.e i by ring]
  rw [mid_formula,← hz,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ _ : Conf I, ∑ _ : Conf I, Real.exp (-u*d)) ?_ ?_)
  · refine sum_le_sum fun p _ => ?_
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
    by_cases hp : p = i ∧ q = j
    · simpa [Z,hp,A] using (Real.exp_pos (-u*d)).le
    · simpa only [Z,ite_eq_right hp,sub_zero] using h.err hu x y p q hp
  · simp [sq,mul_assoc]

theorem conf_size (I : Type) [Fintype I] [DecidableEq I] :
    (Fintype.card (Conf I):ℝ) = 2^(Fintype.card I) := by
  simp [Conf]

theorem Initial.far {v : I → ℝ} {B : Basis (ham v μ J)} (h : Initial B i j d)
    (hJ : ∀ a b, 0 ≤ J a b) (hs : ∀ a b, J a b = J b a) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (he : u*(B.e j-B.e i) ≤ 1) {x y : I}
    (hw : (2:ℝ)^(Fintype.card I) * Real.exp (-u*d) ≤ 1)
    (ht : ((2:ℝ)^(Fintype.card I))^2 * Real.exp (-u*d) ≤ r)
    (hg : green (ham v μ J) (2*u) u x y ≤ r) :
    |source B x i j| * |source B y i j| ≤ Real.exp 1 * (4*r) := by
  have hh := h.mid hu x y
  rw [conf_size] at hh
  have hw' := h.weight hu hd
  rw [conf_size] at hw'
  have hp := (green_range v μ hJ hs hu (show u ≤ 2*u by linarith) x y).1
  have hn : 0 ≤ totalWeight B u (B.e i) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hb := mul_le_mul (show totalWeight B u (B.e i) ≤ 3 by linarith) hg hp
    (by norm_num : (0:ℝ) ≤ 3)
  have h₀ := abs_sub_abs_le_abs_sub
    (Real.exp (-u*(B.e j-B.e i)) * (source B y i j * source B x i j))
    (totalWeight B u (B.e i) * green (ham v μ J) (2*u) u x y)
  rw [abs_sub_comm,abs_of_nonneg (mul_nonneg hn hp),abs_mul,abs_of_pos (Real.exp_pos _),
    abs_mul,mul_comm |source B y i j|] at h₀
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-1))
  rw [← mul_assoc _ (Real.exp 1),← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show -1 ≤ -u*(B.e j-B.e i)
    by linarith)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      (by linarith only [h₀,hh,hb,ht])

end DirtyBH.Res
