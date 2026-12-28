module

public import DirtyBH.Variance

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Charge

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {u r s a : ℝ}

/-- True counts vacancies, false counts particles for the direction of the source. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

def corr (H A : Mat I) (β u : ℝ) :=
  trace (heat H (β-u) * A * heat H u * Aᵀ)

def obs (H : Mat I) (β u : ℝ) (b : Bool) (x : I) := corr H (bit x b) β u / part H β

theorem bit_nn (x : I) (b : Bool) : NN (bit x b) := by
  intro m n
  unfold bit
  split <;> norm_num

theorem corr_nn (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ u)
    (hb : u ≤ β) {A : Mat I} (ha : NN A) : 0 ≤ corr (ham v μ J) A β u :=
  ((((heat_nn v μ hJ (sub_nonneg.mpr hb)).mul ha).mul
    (heat_nn v μ hJ hu)).mul (fun i j => ha j i)).tr

theorem corr_rev (H A : Mat I) (β u : ℝ) : corr H Aᵀ β u = corr H A β (β-u) := by
  rw [corr,corr,sub_sub_cancel,transpose_transpose,mul_assoc _ (heat H u) A,
    mul_assoc _ (heat H (β-u)) Aᵀ,trace_mul_comm]

theorem obs_green (H : Mat I) (β u : ℝ) (b : Bool) (x : I) :
    obs H β u b x = green H β (if b then β-u else u) x x := by
  cases b
  · rfl
  · rw [obs,← upper_eq,corr_rev]; rfl

theorem obs_mid (H : Mat I) (β : ℝ) (b : Bool) (x : I) :
    obs H β (β/2) b x = green H β (β/2) x x := by
  rw [obs_green,sub_half,ite_self]

theorem obs_range (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hb : u ≤ β) (b : Bool) (x : I) :
    obs (ham v μ J) β u b x ∈ Set.Icc (0:ℝ) 1 := by
  rw [obs_green]
  exact green_range v μ hJ hs (by split <;> linarith) (by split <;> linarith) x x

theorem cs_trace (A B : Mat I) (a : ℝ) :
    2*a*trace (A * Bᵀ) ≤ trace (A * Aᵀ) + a^2 * trace (B * Bᵀ) := by
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,← sum_add_distrib,Finset.mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    by nlinarith [sq_nonneg (A i j - a * B i j)]

def strand (H A : Mat I) (β r : ℝ) := heat H ((β-r)/2) * A * heat H (r/2)

theorem split_corr (h : Hᵀ = H) (A : Mat I) (β r s : ℝ) :
    trace (strand H A β r * (strand H A β s)ᵀ) = corr H A β ((r+s)/2) := by
  unfold strand corr
  rw [transpose_mul,transpose_mul,heat_symm h,heat_symm h]
  simp only [← mul_assoc]
  rw [trace_mul_comm _ (heat H ((β-s)/2))]
  simp only [← mul_assoc,heat_mul,show (β-s)/2+(β-r)/2 = β-(r+s)/2 by ring]
  rw [mul_assoc _ (heat _ (r/2)),heat_mul,add_div]

theorem mid_corr (h : Hᵀ = H) (A : Mat I) (β u a : ℝ) :
    2*a*corr H A β (β/2) ≤ corr H A β u + a^2 * corr H A β (β-u) := by
  have hc := cs_trace (strand H A β u) (strand H A β (β-u)) a
  simpa only [split_corr h,add_sub_cancel,add_self_div_two] using hc


def restrictOp (p : ℝ → Bool) (A : Mat I) :=
  diagonal (fun m => if p (mass m) then (1:ℝ) else 0) * A

theorem restrictOp_apply (p : ℝ → Bool) (A : Mat I) (m n) :
    restrictOp p A m n = if p (mass m) then A m n else 0 := by
  simp [restrictOp,diagonal_mul]

theorem restrict_nn (p : ℝ → Bool) {A : Mat I} (ha : NN A) : NN (restrictOp p A) := by
  intro m n
  rw [restrictOp_apply]
  split; exact ha m n; exact le_rfl

theorem heat_charge {v : I → ℝ} {μ u : ℝ} {m n : Conf I}
    (h : heat (ham v μ J) u m n ≠ 0) : mass m = mass n := by
  have hh := congrArg (fun A : Mat I => A m n) (charge_heat v μ J u)
  simp only [total,diagonal_mul,mul_diagonal] at hh
  exact mul_right_cancel₀ h (hh.trans (mul_comm _ _))

theorem mask_comm (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (u : ℝ)
    (p : ℝ → Bool) (A : Mat I) :
    heat (ham v μ J) u * restrictOp p A = restrictOp p (heat (ham v μ J) u * A) := by
  unfold restrictOp
  rw [← mul_assoc,← mul_assoc]
  congr 1
  ext m n
  rw [diagonal_mul,mul_diagonal]
  by_cases h : heat (ham v μ J) u m n = 0
  · simp [h]
  · rw [heat_charge h,mul_comm]

theorem slice_eq (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (β u : ℝ)
    (p : ℝ → Bool) (A : Mat I) :
    let H := ham v μ J
    corr H (restrictOp p A) β u =
      ∑ m, if p (mass m) then (heat H (β-u) * A * heat H u * Aᵀ) m m else 0 := by
  dsimp only [corr]
  rw [mask_comm]
  simp only [trace,diag_apply,restrictOp,transpose_mul,diagonal_transpose,← mul_assoc]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_diagonal,mul_assoc,mul_assoc,mul_assoc,diagonal_mul]
  split <;> simp_all [mul_assoc]

theorem bit_charge {x : I} {b : Bool} {m n : Conf I} (h : bit x b m n ≠ 0) :
    mass n = mass m + sign b := by
  cases b with
  | false => exact mass_lower h
  | true =>
    rw [← upper_eq,transpose_apply] at h
    have he := mass_lower h
    rw [he]; simp [sign]

theorem slice_transpose (p : ℝ → Bool) (x : I) (b : Bool) :
    (restrictOp p (bit x b))ᵀ = restrictOp (fun r => p (r-sign b)) (bit x (!b)) := by
  ext m n
  rw [transpose_apply,restrictOp_apply,restrictOp_apply,← bit_transpose x b,transpose_apply]
  by_cases h : bit x b n m = 0
  · simp [h]
  · rw [bit_charge h,add_sub_cancel_right]

theorem slice_zero (H : Mat I) (β : ℝ) (p : ℝ → Bool) (x : I) (b : Bool) :
    corr H (restrictOp p (bit x b)) β 0 =
      ∑ m, if p (mass m) ∧ m x = b then heat H β m m else 0 := by
  unfold corr restrictOp
  rw [sub_zero,heat_zero,mul_one,transpose_mul,diagonal_transpose,
    ← mul_assoc,← mul_assoc (heat H β),mul_assoc _ (bit x b),bit_pair]
  simp only [trace,diag_apply,mul_diagonal]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> simp_all

end DirtyBH.Charge
