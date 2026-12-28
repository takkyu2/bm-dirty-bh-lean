module

public import DirtyBH.ScoreLocal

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

def budget (n : ℕ) := (cap (len n):ℝ)^2

theorem budget_one (n : ℕ) : 1 ≤ budget n := one_le_pow₀ (cap_one n)

theorem budget_pos (n : ℕ) : 0 < budget n := zero_lt_one.trans_le (budget_one n)

def dip (a : Bool) (n : ℕ) (c : Site → ℝ) :=
  ∑ i ∈ frame (len n), lin a i * c i

theorem dip_le (a : Bool) (n : ℕ) {c : Site → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    |dip a n c| ≤ budget n := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => (cap (len n):ℝ)) ?_).trans ?_)
  · intro i hi
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hc i)).trans ?_
    nlinarith [Neutral.lin_cap hi a,sq_abs (lin a i),cap_one n]
  rw [sum_const,nsmul_eq_mul,budget,sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (frame_bound _)) (by positivity)

def baseCost (a : Bool) (n : ℕ) (c : Site → ℝ) :=
  (∑ i ∈ frame (len n), lin a i^2 * c i)/2

theorem dip_gain (a : Bool) (n : ℕ) {c : Site → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    dip a n c ^ 2 / budget n + baseCost a n c ≤
      ∑ i ∈ frame (len n), score 0 (lin a i) (dip a n c / budget n) (c i) := by
  let z := dip a n c / budget n
  have hb : (∑ i ∈ frame (len n), |c i|) ≤ budget n := by
    refine (sum_le_sum (fun i _ => hc i)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one,budget]
    exact (Nat.cast_le.mpr (frame_bound _)).trans (by nlinarith [cap_one n])
  have h : (∑ i ∈ frame (len n), score 0 (lin a i) z (c i)) =
      baseCost a n c + 2*z*dip a n c - (∑ i ∈ frame (len n), |c i|)*z^2 := by
    simp only [baseCost,dip,Finset.mul_sum,Finset.sum_div,Finset.sum_mul,← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp [score,first,second]
    ring
  rw [h]
  have he : budget n * z^2 = dip a n c^2 / budget n := by
    have := budget_pos n
    unfold z
    field_simp
  have he' : 2*z*dip a n c = 2*(dip a n c^2 / budget n) := by unfold z; ring
  linarith only [he,he',mul_le_mul_of_nonneg_right hb (sq_nonneg z)]

def localDip (g : Packet k) (t μ : ℝ) (a : Bool) (n : ℕ) (v : Patch (n+1) → ℝ) :=
  dip a n (localGram g t μ n v)

theorem dip_meas (g : Packet k) (ht : 0 < t) (μ : ℝ) (a : Bool) (n : ℕ) :
    Measurable (localDip g t μ a n) := by
  let G := patch_g ht (n+1)
  exact Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.mul (gram_meas g μ G.nn G.symm _ _)

theorem local_bound (hg : windowed g) (ht : 0 < t) (μ : ℝ) (a : Bool) (n : ℕ)
    (v : Patch (n+1) → ℝ) : |localDip g t μ a n v| ≤ budget n := by
  let G := patch_g ht (n+1)
  exact dip_le a n (fun _ => gram_bound hg v μ G.nn G.symm _ _)

theorem dip_integrable (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (μ : ℝ) (a : Bool) (n : ℕ) :
    Integrable (fun v => localDip g t μ a n v ^ 2) (iid (Patch (n+1)) W) := by
  let _ := iid_prob (I := Patch (n+1)) hW
  refine (integrable_const (budget n^2)).mono'
    ((dip_meas g ht μ a n).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (local_bound hg ht μ a n v) _

end DirtyBH.Band
