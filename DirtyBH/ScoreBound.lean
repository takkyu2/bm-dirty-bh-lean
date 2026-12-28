module

public import DirtyBH.TestWave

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

theorem cap_one (n : ℕ) : 1 ≤ (cap (len n):ℝ) := by
  have : 0 < cap (len n) := by have := len_pos n; unfold cap; positivity
  exact_mod_cast this

theorem score_osc {z d B : ℝ} (hz : |z| ≤ 1) (hb : 1 ≤ B) (hd : d^2 ≤ B)
    (q c e : ℝ) : |score q d z c - score q d z e| ≤ (4*B)*|c-e| := by
  have h₁ : |d| ≤ B := by nlinarith [sq_abs d]
  have h₂ : z^2 ≤ 1 := by nlinarith [sq_abs z,abs_nonneg z]
  have h₃ : |second q d + 2*z*first q d| ≤ 3*B := by
    refine (abs_add_le _ _).trans ((add_le_add (second_le _ _) ?_).trans
      (show d^2/2 + 2*B ≤ 3*B by linarith))
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) hz)
      ((first_le _ _).trans h₁) (abs_nonneg _) (by norm_num)
  unfold score
  rw [sub_sub_sub_comm,← sub_mul,← sub_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg z)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _))
    (mul_le_mul (abs_abs_sub_abs_le c e) (h₂.trans hb) (sq_nonneg _) (abs_nonneg _))).trans_eq
      (by ring)

theorem score_abs {z d B : ℝ} (hz : |z| ≤ 1) (hb : 1 ≤ B) (hd : d^2 ≤ B)
    (q c : ℝ) : |score q d z c| ≤ (4*B)*|c| := by
  simpa only [score,zero_mul,abs_zero,sub_zero] using score_osc hz hb hd q c 0

theorem score_average {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {z c : Ω → ℝ} (hz : Measurable z) (hz' : ∀ v, |z v| ≤ 1) (hc : Integrable c P)
    (q d : ℝ) : Integrable (fun v => score q d (z v) (c v)) P := by
  refine (hc.abs.const_mul (4*(1+d^2))).mono' ?_ (Eventually.of_forall fun v => ?_)
  · have := hc.aemeasurable
    unfold score
    exact ((this.mul (aemeasurable_const.add ((aemeasurable_const.mul
      hz.aemeasurable).mul aemeasurable_const))).sub
        (this.abs.mul (hz.pow_const 2).aemeasurable)).aestronglyMeasurable
  rw [Real.norm_eq_abs]
  exact score_abs (hz' v) (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_left zero_le_one) q _

def rowEntry (g : Packet k) (W t μ : ℝ) (a : Bool)
    (z : (Torus L → ℝ) → ℝ) (x y : Torus L) :=
  ∫ v, score (freq L) (direction a y x) (z v) (gram g (periodic t μ v) x y)
    ∂iid (Torus L) W

theorem sum_row (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (μ : ℝ) (a : Bool)
    {z : Torus L → (Torus L → ℝ) → ℝ}
    (hz : ∀ x, Measurable (z x)) (hz' : ∀ x v, |z x v| ≤ 1) :
    (∑ x, ∑ y, rowEntry g W t μ a (z x) x y) ≤ 0 := by
  let _ := iid_prob (I := Torus L) hW
  let G := torus (L := L) ht.le
  let F (x y : Torus L) v :=
    score (freq L) (direction a y x) (z x v) (gram g (periodic t μ v) x y)
  have hi (x y) : Integrable (F x y) (iid (Torus L) W) :=
    score_average (hz x) (hz' x) (gram_int hg hW μ G.nn G.symm _ _) _ _
  have hh (v) : (∑ x, ∑ y, F x y v) ≤ 0 :=
    score_sum (gram_symm hg (ham_symm v μ G.symm)) (gram_zero hg v μ G.symm)
      (gram_pos hg (ham_symm v μ G.symm)) a (fun x => z x v)
  have he := integral_nonpos (μ := iid (Torus L) W) hh
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))] at he
  exact le_trans (le_of_eq (sum_congr rfl fun x _ =>
    (integral_finsetSum univ (fun y _ => hi x y)).symm)) he

theorem row_outer (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) {z : (Torus L → ℝ) → ℝ} (hz' : ∀ v, |z v| ≤ 1)
    (hn : Enough W t n) (x y : Torus L) (h₁ : len n ≤ radius x y) (h₂ : radius x y < len (n+1)) :
    |rowEntry g W t μ a z x y| ≤ 4 * (cap (len (n+1)):ℝ) * (size g * (rate n + fail n)) := by
  have G := torus (L := L) ht.le
  have hd : direction a y x ^ 2 ≤ (cap (len (n+1)):ℝ) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) ((dir_le a y x).trans (Nat.cast_le.mpr h₂.le)) 2).trans ?_
    simp only [cap,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    nlinarith [sq_nonneg (len (n+1):ℝ)]
  let c := fun v => gram g (periodic t μ v) x y
  let B := 4 * (cap (len (n+1)):ℝ)
  have hi : Integrable c (iid (Torus L) W) := gram_int hg hW μ G.nn G.symm _ _
  have hb (v) := score_abs (hz' v) (cap_one _) hd (freq L) (c v)
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (hi.abs.const_mul B)
    (Eventually.of_forall hb)).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (gram_out hg hW ht ht' G μ hn x y h₁) (by unfold B; positivity)

end DirtyBH.Band
