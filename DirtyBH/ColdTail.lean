module

public import DirtyBH.NeutralPair
public import DirtyBH.Polarization

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}

open Optics

theorem away_box {d : I → I → ℕ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hu : 0 ≤ u) (g : Layout d J t) {n : ℕ} (hn : Enough W t n) (i j : I) (hd : len n ≤ d j i) :
    |∫ v, frozen false (ham v μ J) u i i j j ∂iid I W| ≤ rate n + fail n := by
  apply le_of_tendsto (frozen_avg hW μ g.nn g.symm hu false i i j j).abs
  filter_upwards [eventually_ge_atTop u] with β hb
  have hi := (iid_int hW (sensor_ct μ u g.nn (hu.trans hb) false i i j j)).abs
  have hg := iid_int hW (green_ct μ u g.nn (hu.trans hb) j i)
  exact abs_integral_le_integral_abs.trans ((integral_mono hi hg
    (fun v => link_green v μ g.nn g.symm hu hb i i j j)).trans
    (enough_green hW ht ht' hu hb μ hn g j i hd))

theorem away (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hu : 0 ≤ u) {n : ℕ} (hn : Enough W t n) {i : Site} (hi : i ∉ frame (len n)) :
    |zeroObs W t μ u false i i 0| ≤ rate n + fail n := by
  have h : Tendsto (fun m => 15*eps m + (rate n + fail n)) atTop (𝓝 (rate n + fail n)) := by
    simpa using (eps_lim' 15).add_const (rate n + fail n)
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 41,large_frame i,large_frame 0] with m hm hmi hmz
  have ha := obs_est hW ht ht' μ hu false ⟨by omega,Or.inr hm⟩ hmi hmi hmz
  have hd : len n ≤ localD (m+1) (root _) (placeAt _ i) := by
    simp only [localD,Scale.sub,placeAt_val hmi (Nat.le_succ m)]
    simp [gridDist,root]; rw [frame_mem] at hi; omega
  have hc := abs_sub_le (zeroObs W t μ u false i i 0) (frozenObs W t μ u false i i 0 m) 0
  simp only [sub_zero] at hc
  refine hc.trans (add_le_add ha ?_)
  rw [frozenObs,place_zero]
  exact away_box hW ht ht' μ hu (patch_g ht _) hn _ _ hd

theorem tail_price {n : ℕ} (hn : 2 ≤ n) :
    (cap (len (n+1)):ℝ)^2 * (rate n + fail n) ≤ eps n := by
  have ha : P n ≤ A n := by
    unfold P A
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ,pow_succ]; omega
  have hr : rate n ≤ fail n :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  refine (mul_le_mul_of_nonneg_left (add_le_add_left hr (fail n)) (sq_nonneg _)).trans ?_
  rw [← two_mul,cap_len,fail,eps,← pow_mul,← mul_assoc,← pow_succ,← div_eq_mul_inv,inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold P; omega)

theorem lin_cap {m : ℕ} {i : Site} (h : i ∈ frame m) (a : Bool) :
    lin a i ^ 2 ≤ (cap m:ℝ) := by
  have hi := (frame_mem i).mp h
  have he : |lin a i| ≤ (m:ℝ) := by
    unfold lin
    split
    · exact_mod_cast (show |i.2| ≤ (m:ℤ) by rw [abs_le]; omega)
    · exact_mod_cast (show |i.1| ≤ (m:ℤ) by rw [abs_le]; omega)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) he _).trans ?_
  simp only [cap,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  nlinarith [sq_nonneg (m:ℝ)]

theorem sum_cap (a : Bool) (f : Site → ℝ) {s : Finset Site} {m : ℕ} (hs : s ⊆ frame m)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ i ∈ s, |f i| ≤ B) :
    |∑ i ∈ s, lin a i ^ 2 * f i| ≤ (cap m:ℝ)^2 * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (cap m:ℝ) * B) ?_).trans ?_)
  · intro i hi
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (lin_cap (hs hi) a) (hf i hi) (abs_nonneg _) (by positivity)
  · rw [sum_const,nsmul_eq_mul,← mul_assoc,sq (cap m:ℝ)]
    have h : (s.card:ℝ) ≤ (cap m:ℝ) := by exact_mod_cast (card_le_card hs).trans (frame_bound m)
    gcongr


theorem piece_step (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hu : 0 ≤ u) {n : ℕ} (hn : 2 ≤ n ∧ Enough W t n) (a : Bool) :
    |piece a (len (n+1)) (zeroObs W t μ u) - piece a (len n) (zeroObs W t μ u)| ≤
      eps n / 2 := by
  let f i := zeroObs W t μ u false i i 0
  have hs : frame (len n) ⊆ frame (len (n+1)) := by
    intro i hi
    rw [frame_mem,len_succ]
    rw [frame_mem] at hi
    omega
  have he := sum_sdiff (f := fun i => lin a i ^ 2 * f i) hs
  have hh := sum_cap a f (sdiff_subset (s := frame (len (n+1))) (t := frame (len n)))
    (add_nonneg (rate_pos n).le (fail_pos n).le)
    (fun i hi => away hW ht ht' μ hu hn.2 (mem_sdiff.mp hi).2)
  unfold Optics.piece
  dsimp only [f] at he hh
  rw [← he,← sub_div,← neg_sub',add_sub_cancel_right,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (hh.trans (tail_price hn.1)) (by norm_num)

theorem eps_half (n : ℕ) : eps (n+1) ≤ eps n / 2 := by
  rw [eps,eps,inv_eq_one_div,inv_eq_one_div,← div_mul_eq_div_div]
  exact one_div_le_one_div_of_le (by positivity) (by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by rw [pow_succ]; have : 0 < (2:ℕ)^n := Nat.two_pow_pos _; omega))

theorem cold_tail (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hu : 0 ≤ u) {n : ℕ} (hn : 2 ≤ n ∧ Enough W t n) (a : Bool) :
    |coldP W t μ u a - piece a (len n) (zeroObs W t μ u)| ≤ eps n := by
  let F m := piece a (len m) (zeroObs W t μ u)
  have h (m : ℕ) (hm : n ≤ m) : |F m - F n| ≤ eps n - eps m := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      refine (abs_sub_le _ (F m) _).trans
        ((add_le_add (piece_step hW ht ht' μ hu ⟨hn.1.trans hm,hn.2.mono hm⟩ a) ih).trans ?_)
      linarith [eps_half m]
  apply le_of_tendsto (((moment_cool hW ht ht' μ hu a).1).sub_const (F n)).abs
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (h m hm).trans (sub_le_self _ (eps_pos m).le)

end DirtyBH.Neutral
