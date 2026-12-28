module

public import DirtyBH.HoleOptics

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

variable {c d ζ p : ℝ}

/-- Logarithmic frequency and dyadic shell. -/
def shell (c u : ℝ) (n : ℕ) := c*(2:ℝ)^n ≤ u ∧ u ≤ 2*c*2^n

theorem cover {P : ℝ → Prop} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, ∀ u, shell c u n → P (Real.exp (-u))) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), P r := by
  classical
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 h
  filter_upwards [self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-(2*c*2^n₀)))] with r hr hl
  change Real.log r ≤ _ at hl
  have hx : ∃ n : ℕ, -Real.log r < 2*c*2^n :=
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop
      (show 0 < 2*c by positivity)).eventually (eventually_gt_atTop _)).exists
  let n := Nat.find hx
  have hn : -Real.log r < 2*c*2^n := Nat.find_spec hx
  have hn' : n₀ < n := by
    by_contra! h'
    have ho := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h'
    linarith [mul_le_mul_of_nonneg_left ho (show 0 ≤ 2*c by positivity)]
  have h' : 2*c*2^(n-1) ≤ -Real.log r :=
    le_of_not_gt (Nat.find_min hx (by change n-1<n; omega))
  have hb : c*2^n ≤ -Real.log r := by
    rw [show n=n-1+1 by omega,pow_succ]
    linarith
  simpa only [neg_neg,Real.exp_log (show 0 < r from hr)] using h₀ n hn'.le _ ⟨hb,hn.le⟩

theorem poly_exp (hc : 0 < c) (hd : 0 < d) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ u, shell c u n → C * ((n:ℝ)+1) ≤ d*u := by
  have hbig : ∀ n : ℕ, 4 ≤ n → (n:ℝ)^2 ≤ 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      push_cast
      rw [pow_succ (2:ℝ) n]
      have hh : (4:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  obtain ⟨m,hm⟩ := exists_nat_gt (2*|C|/(d*c))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 4] with n h h' u hu
  have hm' := (div_lt_iff₀ (mul_pos hd hc)).mp
    (hm.trans_le (show (m:ℝ) ≤ n by exact_mod_cast h))
  have hh : (4:ℝ) ≤ n := by exact_mod_cast h'
  calc
    _ ≤ |C| * ((n:ℝ)+1) := by gcongr; exact le_abs_self _
    _ ≤ 2*|C| * n := by nlinarith [abs_nonneg C]
    _ ≤ n*(d*c)*n := by gcongr
    _ = d*(c*n^2) := by ring
    _ ≤ d*(c*2^n) := by gcongr; exact hbig n h'
    _ ≤ _ := mul_le_mul_of_nonneg_left hu.1 hd.le

theorem budget_exp (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ u, shell c u n → budget (n+3) ≤ Real.exp (d*u) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [poly_exp hc hd (52*Real.log 2)] with n h u hu
  rw [budget,cap_len,← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
    Real.log_pow,Real.log_pow]
  push_cast
  nlinarith [h u hu]

theorem suppress (hz : 0 < ζ) (hz' : ζ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ u, shell c u n →
      ζ^(2^n:ℕ) ≤ Real.exp (-u)^8 ∧
      8^((2^n:ℕ)+1)*eps (n+3) ≤ Real.exp (-u)^8 := by
  let c := min (-Real.log ζ / 16) (Real.log 2 / 16)
  have hn := Real.log_neg hz hz'
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c,lt_min (div_pos (neg_pos.mpr hn) (by norm_num)) (by positivity),?_⟩
  intro n _ u hu
  have hle : c * 2^n ≤ -Real.log ζ / 16 * 2^n :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have hle' : c * 2^n ≤ Real.log 2 / 16 * 2^n :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  constructor
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp]
    push_cast
    linarith only [hu.2,hle]
  · rw [eps,← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_inv,Real.log_pow,Real.log_pow,
      Real.log_pow,Real.log_exp,show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    push_cast
    rw [pow_add (2:ℝ) n]
    have h := one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n := n)
    linarith only [hu.2,hle',hp,mul_le_mul_of_nonneg_right h hp.le]

end DirtyBH.Band
