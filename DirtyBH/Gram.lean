module

public import DirtyBH.Packet

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Band

open HC Wire Scale Pressure Optics Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L k n : ℕ} {u r : ℝ} {R : Measure ℝ} {a : Bool}


variable {g : Packet k} {U : (Mat I)ˣ} {e w : Conf I → ℝ}

def amplitude (U : (Mat I)ˣ) (i j : Conf I) (x : I) := rotate U (hop x x) i j

theorem gram_entry (he : H = ↑U * diagonal e * ↑U⁻¹) (hu : ↑U⁻¹ = (U.val)ᵀ)
    (i : Conf I) (x y : I) (u : ℝ) :
    rotate U (heat H (-u) * hop y y * heat H u * hop x x) i i =
      ∑ j, (amplitude U i j x * amplitude U i j y) * kernel u (e j - e i) := by
  have heq : rotate U (hop x x) = (rotate U (hop x x))ᵀ :=
    (by rw [← rotate_trans hu]; simp [hop])
  simp only [rotate_mul,rotate_heat he]
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,diagonal_mul,heq,transpose_apply]
  unfold amplitude kernel
  rw [show -(e j-e i)*u = - -u * e i + -u * e j by ring, Real.exp_add]
  ring

theorem gram_formula (hg : windowed g) (he : H = ↑U * diagonal e * ↑U⁻¹)
    (hu : ↑U⁻¹ = (U.val)ᵀ) (hw : ∀ A, ground H A = ∑ i, w i * rotate U A i i)
    (x y : I) :
    gram g H x y = ∑ i, w i * ∑ j,
      (amplitude U i j x * amplitude U i j y) * wave g (e j - e i) := by
  simp only [gram_raw hg,hw,gram_entry he hu,tone_sum,tone_left,wave]

theorem gram_symm (hg : windowed g) (hh : Hᵀ = H) (x y : I) :
    gram g H x y = gram g H y x := by
  obtain ⟨U,e,hu,he⟩ := decompose hh
  obtain ⟨w,_,_,hw⟩ := ground_eq he
  rw [gram_formula hg he hu hw,gram_formula hg he hu hw]
  exact sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun j _ => by rw [mul_comm
    (amplitude U i j x)])

theorem gram_pos (hg : windowed g) (hh : Hᵀ = H) (p : I → ℝ) :
    0 ≤ ∑ x, ∑ y, gram g H x y * (p x * p y) := by
  obtain ⟨U,e,hu,he⟩ := decompose hh
  obtain ⟨w,hn,hm,hw⟩ := ground_eq he
  simp only [gram_formula hg he hu hw,Finset.sum_mul,Finset.mul_sum]
  have hs (f : I → Conf I → ℝ) : (∑ x, ∑ i, f x i) = ∑ i, ∑ x, f x i := sum_comm
  simp_rw [hs]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  by_cases h : 0 < w i
  · have hc := (hg.2.2 _ (sub_nonneg.mpr (hm i h j))).1
    refine (mul_nonneg (mul_nonneg h.le hc)
      (sq_nonneg (∑ x, amplitude U i j x * p x))).trans_eq ?_
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  · simp [le_antisymm (not_lt.mp h) (hn i)]

theorem ground_sum (hh : Hᵀ = H) (X : I → Mat I) :
    (∑ i, ground H (X i)) = ground H (∑ i, X i) := by
  obtain ⟨U,e,_,he⟩ := decompose hh
  obtain ⟨w,_,_,hw⟩ := ground_eq he
  simp only [hw,rotate,Finset.mul_sum,Finset.sum_mul,Matrix.sum_apply]
  exact sum_comm

theorem gram_zero (hg : windowed g) (v : I → ℝ) (μ : ℝ) (hs : ∀ i j, J i j = J j i)
    (x : I) : ∑ y, gram g (ham v μ J) x y = 0 := by
  let H := ham v μ J
  have h (u : ℝ) :
      (∑ y, ground H (heat H (-u) * hop y y * heat H u * hop x x)) = ground H (total I * hop x x) := by
    unfold H
    rw [ground_sum (ham_symm v μ hs),← sum_mul,← sum_mul,← Finset.mul_sum,← total_eq,
      mul_assoc _ (total I) (heat _ u),charge_heat,← mul_assoc,heat_mul,neg_add_cancel,heat_zero,one_mul]
  unfold H at h
  simp only [gram_raw hg,← tone_sum,h,tone_const hg]


theorem ground_diag (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (x : I) : ground (ham v μ J) (hop x x) ≤ 1 := by
  apply le_of_tendsto (cooling (ham_symm v μ hs) (hop x x))
  filter_upwards [eventually_ge_atTop 0] with β hb
  change oneBody (ham v μ J) β x x ≤ 1
  rw [equal_time]
  exact (green_range _ _ hJ hs hb le_rfl _ _).2

theorem diag_modes (he : H = ↑U * diagonal e * ↑U⁻¹) (hu : ↑U⁻¹ = (U.val)ᵀ)
    (hw : ∀ A, ground H A = ∑ i, w i * rotate U A i i)
    (x : I) :
    ground H (hop x x) = ∑ i, w i * ∑ j, amplitude U i j x ^2 := by
  have hx : hop x x * hop x x = hop x x := by
    rw [hop,occupied,diagonal_mul_diagonal]
    congr 1; funext m; unfold pop; split <;> simp
  rw [hw]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  simpa only [kernel,neg_zero,heat_zero,one_mul,mul_one,hx,mul_zero,Real.exp_zero,sq]
    using gram_entry he hu i x x 0

theorem gram_bound (hg : windowed g) (v : I → ℝ) (μ : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i) (x y : I) :
    |gram g (ham v μ J) x y| ≤ 1 := by
  obtain ⟨U,e,hu,he⟩ := decompose (ham_symm v μ hs)
  obtain ⟨w,hn,hm,hw⟩ := ground_eq he
  have hd (z) : (∑ i, w i * ∑ j, amplitude U i j z ^2) ≤ 1 :=
    (diag_modes he hu hw z).symm.le.trans (ground_diag v μ hJ hs z)
  refine le_trans ?_ (show ((∑ i, w i * ∑ j, amplitude U i j x ^2) +
    (∑ i, w i * ∑ j, amplitude U i j y ^2))/2 ≤ 1 by linarith [hd x,hd y])
  rw [gram_formula hg he hu hw,← sum_add_distrib,Finset.sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rcases (hn i).eq_or_lt with hi|hi
  · simp [← hi]
  rw [abs_mul,abs_of_pos hi,← mul_add,mul_div_assoc,← sum_add_distrib,Finset.sum_div]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => ?_)) hi.le
  have hc := hg.2.2 _ (sub_nonneg.mpr (hm i hi j))
  rw [abs_mul,abs_of_nonneg hc.1]
  refine (mul_le_of_le_one_right (abs_nonneg _) hc.2).trans ?_
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (amplitude U i j x + amplitude U i j y),
    sq_nonneg (amplitude U i j x - amplitude U i j y)]

end DirtyBH.Band
