module

public import DirtyBH.CompareSource

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Charge

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



def side (n : ℕ) := 8*len n

def tol (n : ℕ) : ℝ := (2^(16+16*n))⁻¹

theorem side_lt (n : ℕ) : 4*len n < side n := by
  unfold side; have := len_pos n; omega

theorem side_pow (n : ℕ) : (side n:ℝ)^2 = 2^(6+8*n) := by
  rw [side,len,Nat.cast_mul,Nat.cast_pow,mul_pow,← pow_mul,Nat.mul_comm n, pow_mul,
    pow_add,pow_mul]
  norm_num

theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity

theorem tol_le (n : ℕ) : tol n ≤ 1/2 := by
  rw [tol,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_self_pow₀ (by norm_num) (by omega)

theorem tol_mul (n : ℕ) : ((side n:ℝ)^2)^2 * tol n ≤ 1/16 := by
  rw [side_pow,← pow_mul,tol,← div_eq_mul_inv,div_le_div_iff₀ (by norm_num) (by positivity),
    one_mul,show (16:ℝ)=2^4 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem tol_ratio (n : ℕ) : (side n:ℝ)^2/(tol n)^2 = 2^38 * (2^40:ℝ)^n := by
  rw [side_pow,tol,inv_pow,div_inv_eq_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  congr 1
  omega

theorem tol_lim : Tendsto tol atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht : Tendsto (fun n : ℕ => 16+16*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 16+16*n by omega) tendsto_id
  exact (h.comp ht).inv_tendsto_atTop

theorem small_exp (n : ℕ) (hn : 41 ≤ n) :
    (2^81:ℝ)^n * err n ≤ 2 * (1/2:ℝ)^n := by
  have ha : 82*n ≤ A n := by
    unfold A
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have hp : 82*n ≤ P n := by
    clear ha
    unfold P
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have h (j : ℕ) (hj : 82*n ≤ j) : (2^81:ℝ)^n * (2^j)⁻¹ ≤ (1/2:ℝ)^n := by
    rw [← pow_mul,← div_eq_mul_inv,div_pow,one_pow,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [err,pp,ite_eq_left hn,mul_add,two_mul]
  cases n with
  | zero => omega
  | succ n => exact add_le_add (h _ ha) (h _ hp)

theorem err_exp : Tendsto (fun n => (2^81:ℝ)^n * err n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => mul_nonneg (by positivity) (err_pos n).le) ?_
  filter_upwards [eventually_ge_atTop 41] with n hn
  exact small_exp n hn

theorem err_lim : Tendsto err atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds loss_lim
    (fun n => (err_pos n).le) error_loss

theorem increments {f : ℝ → ℝ} {d c : ℝ} (hd : 0 < d) (h : HasDerivAt f c μ)
    (hc : 0 < c) (b : Bool) :
    ∃ h : ℝ, 0 < h ∧ 2*h ≤ d ∧ f (μ + sign b*h) ≠ f μ := by
  have hg : HasDerivAt (fun x => f (μ + sign b*x)) (c*sign b) 0 := by
    have h₁ : HasDerivAt f c (μ+sign b*0) := by simpa using h
    have h₂ := ((hasDerivAt_id' (0:ℝ)).const_mul (sign b)).const_add μ
    rw [mul_one] at h₂
    exact h₁.comp 0 h₂
  have hz : c * sign b ≠ 0 := mul_ne_zero hc.ne' (by cases b <;> norm_num [sign])
  have hgt : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0, x < d/2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  obtain ⟨x,hx,hy,hs⟩ := (hgt.and (hlt.and
    ((hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually (eventually_ne_nhds hz)))).exists
  refine ⟨x,hx,by linarith,fun he => hs ?_⟩
  simp [slope_def_field,he]

theorem no_exponential (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {κ : ℝ} (hm : HasDerivAt (filling W t) κ μ) (hk : 0 < κ) (b : Bool) {d : ℝ} (hd : 0 < d) (C : ℝ) :
    ¬∀ u, 0 ≤ u → source W t μ b u ≤ C * Real.exp (-d*u) := by
  intro h
  obtain ⟨a,ha,ha',he⟩ := increments hd hm hk b
  let B := (2^41:ℝ)
  have hB : 1 < B := by norm_num [B]
  let u := fun n : ℕ => n * Real.log B / a
  have hu (n) : 0 ≤ u n := by
    have := Real.log_pos hB
    unfold u
    positivity
  have hp (n) : Real.exp (u n*a) = B^n := by
    rw [show u n * a = n * Real.log B by unfold u; field_simp,Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans hB)]
  have hx (n) : Real.exp (-d*u n) ≤ (B^n)⁻¹ * (B^n)⁻¹ := by
    rw [← hp,← Real.exp_neg,← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right ha' (hu n)]
  have hb (n) : |filling W t (μ+sign b*a) - filling W t μ| ≤
      4*err n + 4*tol n +
        2^38 * (|C| * (1/2:ℝ)^n + 2*((2^81:ℝ)^n * err n)) := by
    have hh := cold_compare hW μ ht ht' (hu n) ha.le (tol_pos n) (tol_le n) b (side_lt n) (tol_mul n)
    rw [tol_ratio,hp] at hh
    refine hh.trans (add_le_add le_rfl ?_)
    have hh' := (h (u n) (hu n)).trans
      (mul_le_mul (le_abs_self C) (hx n) (Real.exp_pos _).le (abs_nonneg C))
    refine (mul_le_mul_of_nonneg_left (add_le_add hh' le_rfl)
      (by unfold B; positivity : 0 ≤ 2^38*(2^40:ℝ)^n * B^n)).trans_eq ?_
    have h₁ : (2^40:ℝ)^n * (B^n)⁻¹ = (1/2:ℝ)^n := by
      rw [← div_eq_mul_inv,← div_pow]
      norm_num [B]
    have h₂ : (2^40:ℝ)^n * B^n = (2^81:ℝ)^n := by
      rw [← mul_pow]; norm_num [B]
    rw [← h₁,← h₂]
    have h₃ : B^n ≠ 0 := by
      have : 0 < B := by linarith
      positivity
    field_simp
  have hl := ((err_lim.const_mul 4).add (tol_lim.const_mul 4)).add
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul |C|).add (err_exp.const_mul 2)).const_mul (2^38))
  have hz := ge_of_tendsto hl (Eventually.of_forall hb)
  simp only [mul_zero,add_zero] at hz
  exact (abs_pos.mpr (sub_ne_zero.mpr he)).not_ge hz

end DirtyBH.Charge
