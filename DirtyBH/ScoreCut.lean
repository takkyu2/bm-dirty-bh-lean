module

public import DirtyBH.ScoreBound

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

theorem annulus {x : Torus L} {f : Torus L → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i, len n ≤ radius x i → radius x i < len (n+1) → |f i| ≤ B) :
    |(∑ i ∈ ball radius x (len (n+1)), f i) - ∑ i ∈ ball radius x (len n), f i| ≤
      (cap (len (n+1)):ℝ) * B := by
  have hs : ball radius x (len n) ⊆ ball radius x (len (n+1)) :=
    fun i hi => mem_ball.mpr ((mem_ball.mp hi).trans_le (by rw [len_succ]; omega))
  rw [← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => B) ?_).trans ?_)
  · intro i hi
    exact h i (le_of_not_gt fun ha => (mem_sdiff.mp hi).2 (mem_ball.mpr ha))
      (mem_ball.mp (mem_sdiff.mp hi).1)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card sdiff_subset).trans
    ((torus (t := 0) le_rfl).size x _ (len_pos _)))) hb

theorem row_tail (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) {z : (Torus L → ℝ) → ℝ} (hz' : ∀ v, |z v| ≤ 1)
    (x : Torus L) (hn : 2 ≤ n ∧ Enough W t n) (hl : n ≤ L) :
    |(∑ y, rowEntry g W t μ a z x y) -
      ∑ y ∈ ball radius x (len n), rowEntry g W t μ a z x y| ≤ 8 * size g * eps n := by
  let F m := ∑ y ∈ ball radius x (len m), rowEntry g W t μ a z x y
  have h0 := size_nn g
  have step (m : ℕ) (hm : n ≤ m) : |F (m+1) - F m| ≤ 4 * size g * eps m := by
    have hr := rate_pos m
    have hf := fail_pos m
    refine (annulus (by positivity) (row_outer hg hW ht ht' μ a hz' (hn.2.mono hm) x (n := m))).trans ?_
    calc
      _ = 4 * size g * ((cap (len (m+1)):ℝ)^2 * (rate m + fail m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Neutral.tail_price (hn.1.trans hm)) (by positivity)
  have h (m : ℕ) (hm : n ≤ m) : |F m - F n| ≤ 8 * size g * (eps n - eps m) := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      refine (abs_sub_le _ (F m) _).trans ((add_le_add (step m hm) ih).trans ?_)
      linarith only [mul_le_mul_of_nonneg_left (Neutral.eps_half m) h0]
  have hz : ball radius x (len L) = univ := by
    apply eq_univ_iff_forall.mpr
    intro j
    rw [mem_ball]
    have hl' : L < len L := Nat.lt_pow_self (by decide : 1 < 16)
    dsimp only [radius,circ]
    omega
  have ha := (h L hl).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (eps_pos L).le)
    (by positivity))
  unfold F at ha
  rwa [hz] at ha

def localEntry (g : Packet k) (W t μ : ℝ) (a : Bool)
    (z : (Patch (n+1) → ℝ) → ℝ) (q : ℝ) (i : Site) :=
  ∫ v, score q (lin a i) (z v) (localGram g t μ n v i) ∂iid (Patch (n+1)) W

theorem row_shift (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) {z : (Patch (n+1) → ℝ) → ℝ} (hz : Measurable z) (hz' : ∀ v, |z v| ≤ 1)
    (x : Torus L) (hn : 4 ≤ n ∧ Enough W t n) (hl : 4*len (n+1) < L)
    (i : Site) (hi : i ∈ frame (len n)) :
    |rowEntry g W t μ a (z ∘ observeBox x n) x (shift x i) -
      localEntry g W t μ a z (freq L) i| ≤
      4 * (cap (len n):ℝ) * (size g * (12*eps n)) := by
  let _ := iid_prob (I := Torus L) hW
  let _ := iid_prob (I := Patch (n+1)) hW
  let H := patch_g ht (n+1)
  let G := torus (L := L) ht.le
  have hp : MeasurePreserving (observeBox x n) (iid (Torus L) W) (iid (Patch (n+1)) W) :=
    restrict_law (patch_at (t := 0) x hl).1 hW
  have hl' : 2*len n < L := by rw [len_succ] at hl; omega
  have hd : lin a i = direction a (shift x i) x :=
    (congrArg (lin a) (disp_shift x hi hl')).symm.trans (lin_disp a _ _)
  let c v := gram g (periodic t μ v) x (shift x i)
  let e v := localGram g t μ n v i
  have hc : Integrable c (iid (Torus L) W) := gram_int hg hW μ G.nn G.symm _ _
  have he : Integrable e (iid (Patch (n+1)) W) := gram_int hg hW μ H.nn H.symm _ _
  let F v := score (freq L) (lin a i) (z v) (e v)
  have hF : Integrable F (iid (Patch (n+1)) W) := score_average hz hz' he _ _
  have hf : localEntry g W t μ a z (freq L) i =
      ∫ v, F (observeBox x n v) ∂iid (Torus L) W := by
    have hh := integral_map hp.measurable.aemeasurable
      (show AEStronglyMeasurable F ((iid (Torus L) W).map (observeBox x n)) from
        by rw [hp.map_eq]; exact hF.aestronglyMeasurable)
    rw [hp.map_eq] at hh
    exact hh
  rw [rowEntry,← hd,hf]
  erw [← integral_sub (score_average (hz.comp hp.measurable)
    (fun v => hz' _) hc (freq L) (lin a i)) (hp.integrable_comp_of_integrable hF)]
  have hd' := (hc.sub (hp.integrable_comp_of_integrable he)).abs.const_mul (4 * (cap (len n):ℝ))
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hd' (Eventually.of_forall ?_)).trans ?_)
  · exact fun v => score_osc (hz' _) (cap_one n) (Neutral.lin_cap hi a) _ _ _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (gram_diff hg hW ht ht' μ hn hi hl x) (by positivity)

end DirtyBH.Band
