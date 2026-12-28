module

public import DirtyBH.Ramp

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


variable {v : Torus L → ℝ} {u : ℝ} {n : ℕ}

def piece (a : Bool) (m : ℕ) (f : Bool → Site → Site → Site → ℝ) :=
  -(∑ i ∈ frame m, lin a i ^ 2 * f false i i 0) / 2

def truncateP (t μ β u : ℝ) (a : Bool) (v : Torus L → ℝ) (m : ℕ) :=
  -(∑ k, ∑ i ∈ ball radius k m,
    metricSq a k i * link (periodic t μ v) β u i i k k) / (2 * (L:ℝ)^2)

theorem trunc_piece (t μ β u : ℝ) (a : Bool) (v : Torus L → ℝ) {m : ℕ} (h : 2*m < L) :
    truncateP t μ β u a v m = piece a m fun b i j l =>
      spatial (globalObs t μ β u b i j l v) := by
  simp only [piece,globalObs,sensor,Bool.false_eq_true,↓reduceIte,spatial,shift_self,
    ← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [sum_comm,truncateP,neg_div,neg_div,div_div, mul_comm (2:ℝ)]

  congr 2
  refine sum_congr rfl fun k _ => ?_
  have he (F : Torus L → ℝ) : (∑ i ∈ ball radius k m, F i) =
      ∑ z ∈ frame m, F (shift k z) := by
    rw [← sum_frame k h,← sum_filter]
    rfl
  rw [he]
  refine sum_congr rfl fun z hz => ?_
  have hl : lin a z = direction a (shift k z) k :=
    (congrArg (lin a) (disp_shift k hz h)).symm.trans (lin_disp a _ _)
  rw [hl,metricSq]

def errP (n : ℕ) := shellCap * (1/2:ℝ)^n

theorem truncate_step (ht : 0 < t) (hu : 0 ≤ u) (hb : u ≤ β) (hv : v ∉ many t μ β L)
    (a : Bool) (hn : n < L) :
    |truncateP t μ β u a v (len (n+1)) - truncateP t μ β u a v (len n)| ≤ errP n / 2 := by
  let H := periodic t μ v
  let F (k i : Torus L) := metricSq a k i * link H β u i i k k
  have hs (k : Torus L) : ball radius k (len n) ⊆ ball radius k (len (n+1)) :=
    fun i hi => mem_ball.mpr ((mem_ball.mp hi).trans_le (by rw [len_succ]; omega))
  have he (k : Torus L) := sum_sdiff (f := F k) (hs k)
  have hd (k i : Torus L) : |F k i| ≤ weighted H β u k i := by
    have g := torus (L := L) ht.le
    unfold F
    rw [abs_mul,metricSq,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
      ((dir_le a i k).trans (le_add_of_nonneg_right zero_le_one)) _)
      (link_green v μ g.nn g.symm hu hb _ _ _ _) (abs_nonneg _) (by positivity)
  have hl : 0 < L := by omega
  change |-(∑ k, ∑ i ∈ ball radius k (len (n+1)), F k i) / _ -
    -(∑ k, ∑ i ∈ ball radius k (len n), F k i) / _| ≤ _
  simp_rw [← he,sum_add_distrib]
  rw [← sub_div,← neg_sub',add_sub_cancel_right,abs_div,abs_neg,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * (L:ℝ)^2),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hd k i)).trans ?_)
  exact (shell_weight ht hu hb hv n hn).trans_eq (by unfold errP; ring)


theorem truncate_tail (ht : 0 < t) (hu : 0 ≤ u) (hb : u ≤ β) (hv : v ∉ many t μ β L)
    (a : Bool) (hn : n ≤ L) :
    |moment t μ β a v u - truncateP t μ β u a v (len n)| ≤ errP n := by
  let F m := truncateP t μ β u a v (len m)
  have h (m : ℕ) (hm : n ≤ m) (hm' : m ≤ L) : |F m - F n| ≤ errP n - errP m := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      exact (abs_sub_le _ (F m) _).trans
        ((add_le_add (truncate_step ht hu hb hv a hm') (ih (by omega))).trans_eq
          (by unfold errP; rw [pow_succ]; ring))
  have hz (k : Torus L) : ball radius k (len L) = univ := by
    apply eq_univ_iff_forall.mpr
    intro j
    rw [mem_ball]
    have hl : L < len L := Nat.lt_pow_self (by decide : 1 < 16)
    dsimp only [radius,circ]
    omega
  have he : F L = moment t μ β a v u := by simp only [F,truncateP,moment,localDensity,hz]
  rw [← he]
  exact (h L hn le_rfl).trans (sub_le_self _ (by unfold errP; have := shellCap_pos; positivity))

theorem errP_lim (r : ℝ) : Tendsto (fun n => r * errP n) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul shellCap
  rw [mul_zero] at h
  simpa only [errP,mul_zero] using h.const_mul r

end DirtyBH.Optics
