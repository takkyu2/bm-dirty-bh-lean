module

public import DirtyBH.AxisTilt
public import DirtyBH.AtomBase

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {D E : Finset I} {x y : I} {u w f b c : I → ℝ} {n : ℕ}

open Pressure
variable {d : I → I → ℕ} {v : I → ℝ} {M : ℝ}

theorem one_step (g : Layout d J t) (hw : Sparse J) (hb : 0 ≤ β) (hne : x ≠ y) :
    let H := ham v μ J
    |v x - μ| * susc H β x y ≤ ∑ j, J x j * susc H β j y := by
  intro H
  let Z := ham v μ 0
  have h := integrated_cut v μ g.nn {x} x y (mem_singleton_self x) hb
  dsimp only at h
  rw [single_J (hw.self x),ite_eq_right (show y ∉ ({x} : Finset I) by simp [hne.symm]),
    sub_zero] at h
  have hz := atom_susc v μ hb x
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (abs_nonneg _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j = x
  · subst j; simp [hw.self]
  simp only [mem_singleton,hj,not_false_eq_true,true_and]
  rw [sum_ite_eq',ite_eq_left (mem_univ x),g.symm j x]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left
    (mul_nonneg (g.nn _ _) (susc_nonneg v μ g.nn hb j y)) hz)
  unfold H
  ring

theorem normalized_step (g : Layout d J t) (hw : Sparse J) (hb : 0 ≤ β)
    (hW : 0 < W) (ht : t ≤ W/850) (hJ : ∀ i j, J i j ≤ t)
    (hM : 0 < M) (hne : x ≠ y) :
    let f := fun j => susc (ham v μ J) β j y / M
    energy W μ v x * f x ≤ ∑ j, edgeScale J x j * f j := by
  intro f
  have h := div_le_div_of_nonneg_right
    (one_step (v := v) (μ := μ) g hw hb hne) (show 0 ≤ W*M by positivity)
  rw [sum_div] at h
  unfold energy level f
  rw [div_mul_div_comm]
  refine h.trans (sum_le_sum fun j _ => ?_)
  rw [← div_mul_div_comm]
  have hx : J x j/W ≤ edgeScale J x j := by
    rw [div_le_iff₀ hW,edgeScale]
    split
    · linarith only [hJ x j,ht]
    · next hh => simp [not_ne_iff.mp hh]
  exact mul_le_mul_of_nonneg_right hx (div_nonneg (susc_nonneg v μ g.nn hb j y) hM.le)

theorem shield_value (g : Layout d J t) (hw : Sparse J) (hb : 0 ≤ β)
    (hW : 0 < W) (ht : t ≤ W/850) (hJ : ∀ i j, J i j ≤ t)
    (hM : 0 < M) (hm : ∀ i j, susc (ham v μ J) β i j ≤ M)
    (hx : x ∈ D) (hy : y ∉ D) (hs : ∀ i ∈ D, ¬obstacle J (energy W μ v) i)
    (hh : ¬high J D x (energy W μ v)) :
    susc (ham v μ J) β x y ≤ (2^140:ℝ)⁻¹*M := by
  let f := fun j => susc (ham v μ J) β j y / M
  apply (div_le_iff₀ hM).mp
  refine le_trans (comparison (f := f) (b := drain J D) hw hs hx ?_) (le_of_not_gt hh)
  intro i hi
  have he : i ≠ y := by rintro rfl; contradiction
  refine (normalized_step (v := v) (μ := μ) g hw hb hW ht hJ hM he).trans ?_
  change (∑ j, edgeScale J i j*f j) ≤ drain J D i + ∑ j ∈ D, edgeScale J i j*f j
  have hd : (∑ j ∈ D, edgeScale J i j*f j) =
      ∑ j, if j ∈ D then edgeScale J i j*f j else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hd,drain,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  split
  · rw [zero_add]
  · rw [add_zero]
    exact mul_le_of_le_one_right (edgeScale_nn ..) ((div_le_one hM).mpr (hm _ _))

end DirtyBH.Barrier
