module

public import DirtyBH.Slice

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Charge

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {u ε : ℝ}

def high (b : Bool) (k : ℤ) (r : ℝ) := decide (0 < sign b * (r-k))
def low (b : Bool) (k : ℤ) (r : ℝ) := !(high b k r)

def piece (H : Mat I) (β u : ℝ) (b : Bool) (x : I) (p : ℝ → Bool) :=
  corr H (restrictOp p (bit x b)) β u / part H β

theorem share_rem (hp : 0 < part H β) (k : ℤ) :
    1 - share H β k = ∑ m, if mass m = k then 0 else wt H β m := by
  rw [← wt_sum hp,share,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  split <;> simp

theorem on_edges (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 ≤ β) (k : ℤ) (b : Bool) (x : I) {p : ℝ → Bool} (hf : p k = false) :
    piece (ham v μ J) β 0 b x p ≤ 1 - share (ham v μ J) β k := by
  rw [share_rem (part_pos v μ hJ hb),piece,slice_zero,sum_div]
  refine sum_le_sum fun m _ => ?_
  by_cases h : mass m = k
  · simp [h,hf]
  · rw [ite_eq_right h]
    split
    · exact le_rfl
    · rw [zero_div]
      exact wt_nn v μ hJ hb m

theorem high_small (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hb : 0 ≤ β) (k : ℤ) (b : Bool) (x : I) :
    piece (ham v μ J) β (β/2) b x (high b k) ≤ 1 - share (ham v μ J) β k := by
  let H := ham v μ J
  let p := high b k
  have h₀ := on_edges v μ hJ hb k b x (p := p) (by simp [p,high])
  have h₁ := on_edges v μ hJ hb k (!b) x (p := fun r => p (r-sign b))
    (by cases b <;> simp [p,high,sign])
  rw [piece,← slice_transpose,corr_rev,sub_zero] at h₁
  have hh := mid_corr (ham_symm v μ hs) (restrictOp p (bit x b)) β 0 1
  rw [sub_zero,one_pow,mul_one,one_mul] at hh
  have hc := div_le_div_of_nonneg_right hh (part_pos v μ hJ hb).le
  rw [add_div,mul_div_assoc] at hc
  unfold piece at *
  unfold p at *
  linarith

theorem pieces (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (β u : ℝ) (k : ℤ) (b : Bool) (x : I) :
    let H := ham v μ J
    piece H β u b x (low b k) + piece H β u b x (high b k) = obs H β u b x := by
  dsimp only [piece,obs]
  rw [← add_div,slice_eq,slice_eq,← sum_add_distrib]
  unfold corr trace
  congr 1
  refine sum_congr rfl fun m _ => ?_
  cases h : high b k (mass m) <;> simp [low,h]

theorem peak (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hb : 0 ≤ β) {k : ℤ} (he : 0 < ε)
    (he' : ε ≤ 1/2) (heq : (Fintype.card I:ℝ)^2 * ε ≤ 1/16)
    (hk : share (ham v μ J) β k = 1 - ε) (b : Bool) :
    ∃ x, ε ≤ piece (ham v μ J) β (β/2) b x (low b k) := by
  by_contra! h
  have hh (x) : green (ham v μ J) β (β/2) x x ≤ 2*ε := by
    rw [← obs_mid _ _ b,← pieces _ _ _ _ _ k]
    linarith [high_small v μ hJ hs hb k b x,h x]
  have hv := (share_lower v μ hJ hb k).trans (variance_bound v μ hJ hs hb hh)
  rw [hk] at hv
  nlinarith [mul_le_mul_of_nonneg_right heq he.le]

theorem peak_time (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hb : u ≤ β) {k : ℤ} (he : 0 < ε)
    (he' : ε ≤ 1/2) (heq : (Fintype.card I:ℝ)^2 * ε ≤ 1/16)
    (hk : share (ham v μ J) β k = 1 - ε) (b : Bool) :
    ∃ x, ε^2 ≤ piece (ham v μ J) β u b x (low b k) := by
  obtain ⟨x,hx⟩ := peak v μ hJ hs (hu.trans hb) he he' heq hk b
  let H := ham v μ J
  have hz : 0 ≤ piece H β (β-u) b x (high b k) :=
    div_nonneg (corr_nn v μ hJ (sub_nonneg.mpr hb) (by linarith)
      (restrict_nn _ (bit_nn _ _))) (part_pos v μ hJ (hu.trans hb)).le
  have hy : piece H β (β-u) b x (low b k) ≤ 1 := by
    have hm := (obs_range v μ hJ hs (sub_nonneg.mpr hb) (by linarith : β-u ≤ β) b x).2
    rw [← pieces _ _ _ _ _ k] at hm
    exact le_trans (le_add_of_nonneg_right hz) hm
  have hh := mid_corr (ham_symm v μ hs) (restrictOp (low b k) (bit x b)) β u ε
  have hc := div_le_div_of_nonneg_right hh (part_pos v μ hJ (hu.trans hb)).le
  rw [add_div,mul_div_assoc,mul_div_assoc (ε^2)] at hc
  refine ⟨x,?_⟩
  unfold H at hy
  unfold piece at *
  nlinarith only [hc,mul_le_mul_of_nonneg_left hy (sq_nonneg ε),mul_le_mul_of_nonneg_left hx he.le]

end DirtyBH.Charge
