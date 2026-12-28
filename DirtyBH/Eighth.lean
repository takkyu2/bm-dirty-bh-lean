module

public import DirtyBH.SweepPrice

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Band Real
variable {τ c K B s v u z : ℝ} {k n m L : ℕ}

theorem eighth {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^5 ≤ (2:ℝ)^(n/8) := by
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt 5
    (by norm_num : (1:ℝ) < 2)).eventually
      (gt_mem_nhds (show 0 < 1/(C*16^5) by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (8*(N+1))] with n hn
  have hx : ((n/8:ℕ):ℝ)^5 / 2^(n/8) < 1/(C*16^5) := hN (n/8) (by omega)
  have hy := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hx
  have he : (n:ℝ) ≤ 16*((n/8:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 16*(n/8))
  calc
    _ ≤ C*(16*((n/8:ℕ):ℝ))^5 := by gcongr
    _ ≤ _ := by linarith only [hy]

theorem len_pow (m : ℕ) : len m = 2^(4*m) := by
  rw [pow_mul]
  rfl

theorem laneFit (hk : k < n^2) (hm : 5*m ≤ n) (ha : n^2 ≤ 2^m) :
    Fit (n+3) (len m) (2^(n-m)) (n^2) k := by
  have h₀ : n^2 ≤ len m := by
    rw [len_pow]
    exact ha.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h₁ : len m ≤ 2^n := by
    rw [len_pow]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₂ : 2^(n-m) ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₃ : 2^n ≤ 16^n := Nat.pow_le_pow_left (by norm_num) _
  have h₄ : 2^n*2^n ≤ 16^n := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) _
  refine ⟨hk,h₀,by positivity,?_⟩
  calc
    _ ≤ 2^n * (8*2^n) + 2*16^n := by
      gcongr ?_ * (8*?_) + 2*?_
      exact h₀.trans (h₁.trans h₃)
    _ < len (n+3) := by
      rw [len,pow_add]
      linarith only [h₄,show 0 < (16:ℕ)^n by positivity]

theorem fine_shell {θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hs : 1000*θ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ u, shell c u n → Fine n u (θ*u) := by
  have hev (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)
  filter_upwards [hev 10000,hev (2*c),poly_exp hc hθ 10000] with n h h' hg u hu
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  refine ⟨h,by linarith only [hg u hu],by linarith only [mul_le_mul_of_nonneg_right hs hp.le],?_⟩
  refine hu.2.trans ?_
  rw [two_mul (n:ℝ),exp_add]
  have ht : 2*c ≤ exp n := by linarith only [h',add_one_le_exp (n:ℝ)]
  exact mul_le_mul ht (powBound n) (by positivity) (exp_pos _).le

end DirtyBH.Res
