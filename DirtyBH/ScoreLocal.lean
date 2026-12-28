module

public import DirtyBH.ScoreCut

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

def surplus (g : Packet k) (W t μ : ℝ) (a : Bool)
    (z : (Patch (n+1) → ℝ) → ℝ) (q : ℝ) :=
  ∑ i ∈ frame (len n), localEntry g W t μ a z q i

theorem surplus_finite (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) {z : (Patch (n+1) → ℝ) → ℝ} (hz : Measurable z) (hz' : ∀ v, |z v| ≤ 1)
    (hn : 4 ≤ n ∧ Enough W t n) (hl : 4*len (n+1) < L) :
    surplus g W t μ a z (freq L) ≤ 56 * (cap (len n):ℝ)^2 * size g * eps n := by
  let F (x : Torus L) := rowEntry g W t μ a (z ∘ observeBox x n) x
  have hs : (∑ x, ∑ y, F x y) ≤ 0 :=
    sum_row hg hW ht μ a (fun x => hz.comp (observe_ct x n).measurable) (fun _ _ => hz' _)
  have hL : 0 < L := by omega
  have hX : Nonempty (Torus L) := ⟨⟨⟨0,hL⟩,⟨0,hL⟩⟩⟩
  obtain ⟨x,hx⟩ : ∃ x, (∑ y, F x y) ≤ 0 := by
    by_contra! h
    exact (not_lt.mpr hs) (sum_pos (fun i _ => h i) univ_nonempty)
  have hM : n < len (n+1) := Nat.lt_trans (Nat.lt_succ_self _)
    (Nat.lt_pow_self (by decide : 1 < 16))
  have h₀ : 2*len n < L := by rw [len_succ] at hl; omega
  have he : (∑ y ∈ ball radius x (len n), F x y) =
      ∑ i ∈ frame (len n), F x (shift x i) := by
    rw [← sum_frame x h₀,← sum_filter]
    rfl
  have h₁ : (∑ i ∈ frame (len n), F x (shift x i)) ≤ 8 * size g * eps n := by
    rw [← he]
    have hh := (abs_le.mp (row_tail hg hW ht ht' μ a
      (z := z ∘ observeBox x n) (fun v => hz' _) x ⟨by have := hn.1; omega,hn.2⟩ (by omega))).1
    unfold F at *
    linarith only [hh,hx]
  have h₃ : (∑ i ∈ frame (len n), (localEntry g W t μ a z (freq L) i - F x (shift x i))) ≤
      48 * (cap (len n):ℝ)^2 * size g * eps n := by
    have h4 := size_nn g
    have h5 := eps_pos n
    refine (sum_le_sum (g := fun _ => 4 * (cap (len n):ℝ) * (size g * (12*eps n)))
      (fun i hi => ?_)).trans ?_
    · exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans
        (row_shift hg hW ht ht' μ a hz hz' x hn hl i hi))
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (frame_bound (len n)))
      (by positivity)).trans_eq (by ring)
  rw [sum_sub_distrib] at h₃
  have h₂ : 8 * size g * eps n ≤ 8 * (cap (len n):ℝ)^2 * size g * eps n := by
    have h4 := size_nn g
    have h5 := eps_pos n
    simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_le_pow₀ (cap_one n) (n := 2)) (by norm_num : (0:ℝ) ≤ 8))
      h4) h5.le
  unfold surplus
  linarith only [h₁,h₂,h₃]

theorem surplus_limit (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (μ : ℝ) (a : Bool)
    {z : (Patch (n+1) → ℝ) → ℝ} (hz : Measurable z) (hz' : ∀ v, |z v| ≤ 1) :
    Tendsto (fun L => surplus g W t μ a z (freq L)) atTop (𝓝 (surplus g W t μ a z 0)) := by
  let _ := iid_prob (I := Patch (n+1)) hW
  let G := patch_g ht (n+1)
  refine tendsto_finsetSum _ fun i hi => ?_
  let c v := localGram g t μ n v i
  have hc : Integrable c (iid (Patch (n+1)) W) := gram_int hg hW μ G.nn G.symm _ _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v => 4 * (cap (len n):ℝ) * |c v|)
    (Eventually.of_forall fun L => (score_average hz hz' hc (freq L) (lin a i)).aestronglyMeasurable)
    (Eventually.of_forall fun L => Eventually.of_forall fun v => ?_)
    (hc.abs.const_mul _) (Eventually.of_forall fun v => ?_)
  · rw [Real.norm_eq_abs]
    exact score_abs (hz' v) (cap_one n) (Neutral.lin_cap hi a) _ _
  · have h : Continuous (fun q => score q (lin a i) (z v) (c v)) := by
      unfold score first second
      fun_prop
    exact (h.tendsto 0).comp freq_lim

theorem surplus_le (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) {z : (Patch (n+1) → ℝ) → ℝ} (hz : Measurable z) (hz' : ∀ v, |z v| ≤ 1)
    (hn : 4 ≤ n ∧ Enough W t n) :
    surplus g W t μ a z 0 ≤ 56 * (cap (len n):ℝ)^2 * size g * eps n := by
  apply le_of_tendsto (surplus_limit hg hW ht μ a hz hz')
  filter_upwards [eventually_gt_atTop (4*len (n+1))] with L hl
  exact surplus_finite hg hW ht ht' μ a hz hz' hn hl

end DirtyBH.Band
