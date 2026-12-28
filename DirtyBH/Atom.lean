module

public import DirtyBH.Face
public import DirtyBH.AtomBase

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}


theorem point_approx {d : I → I → ℕ} (g : Layout d J t) (v : I → ℝ)
    (μ : ℝ) (hb : 0 ≤ β) {i : I} (hi : J i i = 0) :
    let H := ham v μ J
    |v i - μ| * |green H β β i i - atom v μ β i β| ≤ 4*t := by
  intro H
  have h := edge_cut v μ g.nn g.symm {i} (mem_singleton_self i) hb le_rfl i
  dsimp only at h
  rw [single_J hi,ite_eq_left (mem_singleton_self _)] at h
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (le_trans ?_ (g.weight i))
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j = i
  · subst j
    simp [hi]
  · simp only [mem_singleton,hj,not_false_eq_true,true_and]
    rw [sum_ite_eq',ite_eq_left (mem_univ i),mul_left_comm]
    exact mul_le_of_le_one_right (g.nn _ _) (atom_susc v μ hb i)

variable {d : I → I → ℕ}

theorem exp_cost {u : ℝ} (hb : 0 < β) (hc : 32 ≤ β * W) (hu : W/4 ≤ u) :
    Real.exp (-u*β) ≤ 1/8 := by
  rw [neg_mul,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans
    (by nlinarith [mul_le_mul_of_nonneg_left hu hb.le]) (Real.add_one_le_exp _))

theorem far_site (g : Layout d J t) (v : I → ℝ) (μ : ℝ)
    (hW : 0 < W) (ht : t ≤ W/2^64) (hb : 0 < β)
    {i : I} (hi : J i i = 0) (hd : W/4 ≤ |v i - μ|) :
    |green (ham v μ J) β β i i - atom v μ β i β| ≤ 1/8 := by
  have hh := point_approx g v μ hb.le hi
  have ht' : 4*t ≤ W/4*(1/8) := by linarith
  exact le_of_mul_le_mul_left (hh.trans (ht'.trans
    (mul_le_mul_of_nonneg_right hd (by norm_num)))) (lt_of_lt_of_le (by positivity) hd)

theorem high_energy (g : Layout d J t) (v : I → ℝ) (μ : ℝ)
    (hW : 0 < W) (ht : t ≤ W/2^64) (hb : 0 < β) (hc : 32 ≤ β * W)
    {i : I} (hi : J i i = 0) (hd : W/4 ≤ v i - μ) :
    green (ham v μ J) β β i i ≤ 1/4 := by
  have hk := abs_le.mp (far_site g v μ hW ht hb hi (hd.trans (le_abs_self _)))
  have ha : atom v μ β i β ≤ 1/8 := by
    rw [atomic_formula,← neg_sub (v i)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le
      (atom_range v μ i le_rfl hb.le).2).trans (exp_cost hb hc hd)
  linarith [hk.2]

theorem low_energy (g : Layout d J t) (v : I → ℝ) (μ : ℝ)
    (hW : 0 < W) (ht : t ≤ W/2^64) (hb : 0 < β) (hc : 32 ≤ β * W)
    {i : I} (hi : J i i = 0) (hd : W/4 ≤ μ - v i) :
    3/4 ≤ green (ham v μ J) β β i i := by
  have he : W/4 ≤ |v i - μ| := by rw [abs_sub_comm]; exact hd.trans (le_abs_self _)
  have hk := abs_le.mp (far_site g v μ hW ht hb hi he)
  have ha : atom v μ β i 0 ≤ 1/8 := by
    rw [atom_reverse,sub_zero,← neg_sub μ]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le
      (atom_range v μ i hb.le le_rfl).2).trans (exp_cost hb hc hd)
  linarith [hk.1,atom_ends v μ hb.le i]

theorem pin_control (g : Layout d J t) (hW : 0 < W)
    (ht : t ≤ W/2^64) (hb : 0 < β) (hc : 32 ≤ β * W)
    (hm : |μ| ≤ W/2) (he : 0 < η) (hw : η ≤ W/4)
    {i : I} (hi : J i i = 0) {p : ℝ} (hp : p = W ∨ p = -W)
    (v : I → ℝ) (hv : gate i p J μ β η v ≤ 1/4) (x y : I) :
    susc (ham (lock i p v) μ J) β x y ≤ 8/η := by
  refine response_control _ _ g.nn g.symm hb.le he ?_ x y
  unfold gate at hv
  rw [avg_others,avg_others] at hv
  have h (u : ℝ) := green_range (lock i p v) u g.nn g.symm hb.le le_rfl i i
  have hlock : lock i p v i = p := by simp [lock]
  rcases hp with h₁|h₁
  · have h₂ := high_energy g (lock i p v) (μ+η) hW ht hb hc hi
      (by linarith [(abs_le.mp hm).2])
    linarith [(h (μ-η)).1]
  · have h₂ := low_energy g (lock i p v) (μ-η) hW ht hb hc hi
      (by linarith [(abs_le.mp hm).1])
    linarith [(h (μ+η)).2]

theorem pin_tail (g : Layout d J t) (hW : 0 < W)
    (ht : t ≤ W/2^64) (hb : 0 < β) (hc : 32 ≤ β * W)
    (hm : |μ| ≤ W/2) (he : 0 < η) (hw : η ≤ W/4)
    {i : I} (hi : J i i = 0) {p : ℝ} (hp : p = W ∨ p = -W) :
    (iid I W).real {v | ∃ x y, 8/η < susc (ham (lock i p v) μ J) β x y} ≤
      4 * (Fintype.card I:ℝ)^2 * (η/W) := by
  let _ := iid_prob (I := I) hW
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (gate_nn i p μ g.nn hb.le he.le))
    (iid_int hW (gate_ct i p μ η g.nn hb.le)) (1/4)
  have hsub : {v | ∃ x y, 8/η < susc (ham (lock i p v) μ J) β x y} ⊆
      {v | 1/4 ≤ gate i p J μ β η v} := by
    rintro v ⟨x,y,hxy⟩
    exact le_of_not_gt fun h => hxy.not_ge (pin_control g hW ht hb hc hm he hw hi hp v h.le x y)
  refine (measureReal_mono hsub).trans ?_
  linarith [gate_expect i p μ g.nn g.symm hW hb he]

end DirtyBH.Pressure
