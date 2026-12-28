module

public import DirtyBH.HopSlope

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Mobility

open HC Wire Scale Pressure Optics Neutral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u s : ℝ} {d : I → I → ℕ} {v : I → ℝ}


def movement (H : Mat I) (β : ℝ) (J : I → I → ℝ) (x : I) (Y : Mat I) (u : ℝ) :=
  paired H β u (flow J (grad (Optics.atom x))) Y

theorem slope_error (g : Layout d J t) (hv : ∀ i, |v i| ≤ W) (μ : ℝ)
    (hu : 0 < u) (hb : u ≤ β) (x : I) {Y : Mat I} (hy : Step Y) :
    let M := movement (ham v μ J) β J x Y
    |M u - M 0| ≤ 8*t*lip W t * u := by
  have hd (k l : I) := hop_diff g hv μ hu hb k l hy
  dsimp only [movement]
  rw [flow_at _ _ _ g.symm,flow_at _ _ _ g.symm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun i =>
    J i x * (lip W t * u + lip W t * u)) ?_).trans ?_)
  · intro i _
    rw [← mul_sub,sub_sub_sub_comm,abs_mul,abs_of_nonneg (g.nn i x)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (hd x i) (hd i x))) (g.nn i x)
  · have hn := (abs_nonneg _).trans (hd x x)
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (g.weight x) (add_nonneg hn hn)).trans_eq (by ring)

theorem adjacent_cost (g : Layout d J t) (hv : ∀ i, |v i| ≤ W) (μ : ℝ)
    (hu : 0 < u) (hb : u ≤ β) (x : I) {Y : Mat I} (hy : Step Y) :
    let H := ham v μ J
    movement H β J x Y 0 ≤ trace (heat H β * Y) / part H β / u + 8*t*lip W t * u := by
  let H := ham v μ J
  let X := hop x x
  let f s := paired H β s X Y
  let M := movement H β J x Y
  have hd (s : ℝ) : HasDerivAt f (M s) s := by
    have h := paired_deriv H (field (Optics.atom x)) Y β s
    rw [show H*field (Optics.atom x) - field (Optics.atom x)*H =
      flow J (grad (Optics.atom x)) from continuity_eq _ _ _ _,field_atom] at h
    exact h
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f M hu
    (paired_ct H X Y β).continuousOn (fun s _ => hd s)
  rw [sub_zero] at he
  have hp := part_pos v μ g.nn (hu.le.trans hb)
  have h₀ : 0 ≤ f 0 := pair_nn (heat_nn v μ g.nn (by linarith : 0 ≤ β-0))
    (heat_nn v μ g.nn le_rfl) hp (nn_hop x x) hy.1
  have h₁ : f u ≤ trace (heat H β * Y) / part H β := by
    have h₀ : NN (1 - X) := (step_lower x).2.2
    have hi := pair_nn (heat_nn v μ g.nn (sub_nonneg.mpr hb))
      (heat_nn v μ g.nn hu.le) hp h₀ hy.1
    rw [paired,Matrix.mul_sub,mul_one,Matrix.sub_mul,Matrix.sub_mul,heat_mul,sub_add_cancel,
      trace_sub,sub_div,sub_nonneg] at hi
    exact hi
  have h₂ : M r ≤ trace (heat H β * Y) / part H β / u := by
    rw [he]
    exact div_le_div_of_nonneg_right ((sub_le_self _ h₀).trans h₁) hu.le
  have h₃ : |M r - M 0| ≤ 8*t*lip W t * r := slope_error g hv μ hr.1 (hr.2.le.trans hb) x hy
  have hn := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h₃) hr.1
  change M 0 ≤ trace (heat H β * Y) / part H β / u + _
  linarith only [(abs_le.mp h₃).1,h₂,mul_le_mul_of_nonneg_left hr.2.le hn]

theorem movement_zero (g : Layout d J t) (v : I → ℝ) (μ : ℝ) (hb : 0 ≤ β)
    {i j : I} (h : i ≠ j) :
    let H := ham v μ J
    J j i * paired H β 0 (hop i j) (hop j i) ≤ movement H β J i (hop j i) 0 := by
  let H := ham v μ J
  have hz (k : I) : paired H β 0 (hop k i) (hop j i) = 0 := by
    rw [paired,heat_zero,mul_one,mul_assoc,same_from k h.symm,mul_zero,trace_zero,zero_div]
  change _ ≤ paired H _ _ _ _
  rw [flow_at _ _ _ g.symm]
  simp only [hz,sub_zero]
  refine single_le_sum (f := fun k => J k i * paired H β 0 (hop i k) (hop j i)) ?_ (mem_univ j)
  exact fun k _ => mul_nonneg (g.nn k i)
    (pair_nn (heat_nn v μ g.nn (by simpa using hb : 0 ≤ β-0))
      (heat_nn v μ g.nn le_rfl) (part_pos v μ g.nn hb) (nn_hop i k) (nn_hop j i))

theorem exchange_pair (H : Mat I) (β : ℝ) {i j : I} (h : i ≠ j) :
    paired H β 0 (hop i j) (hop j i) =
    oneBody H β i i - paired H β 0 (hop i i) (hop j j) := by
  simp only [paired,sub_zero,heat_zero,mul_one,oneBody,mul_assoc,hop_pair h,
    Matrix.mul_sub,trace_sub,sub_div]

end DirtyBH.Mobility
