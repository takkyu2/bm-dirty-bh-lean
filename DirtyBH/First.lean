module

public import DirtyBH.Uniform

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {d : I → I → ℕ} {p : ℝ}

def aa : ℕ → ℝ
  | 0 => (2^24)⁻¹
  | n+1 => rate (n+1)

def fineP : ℕ → ℝ
  | 0 => (2^24)⁻¹
  | n+1 => fail (n+1)

def tiny (n : ℕ) := aa n + fineP n

theorem aa_pos (n : ℕ) : 0 < aa n := by
  cases n with
  | zero => norm_num [aa]
  | succ n => exact rate_pos _

theorem fineP_pos (n : ℕ) : 0 < fineP n := by
  cases n with
  | zero => norm_num [fineP]
  | succ n => exact fail_pos _

theorem tiny_pos (n : ℕ) : 0 < tiny n := add_pos (aa_pos n) (fineP_pos n)

theorem first_case (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hi : Fintype.card I ≤ cap (len 0)) (F : (I → ℝ) → I → ℝ)
    (h : (iid I W).real (F ⁻¹' {v | ∃ x y, 8/(W/2^32) < susc (ham v μ J) β x y}) ≤
      4 * (Fintype.card I:ℝ)^2 * (W/2^32/W)) :
    (iid I W).real (F ⁻¹' miss d J t μ β (len 0) (aa 0)) ≤ fineP 0 := by
  let _ := iid_prob (I := I) hW
  have hq : (Fintype.card I:ℝ) ≤ 4 := by
    norm_num [len,cap] at hi; exact_mod_cast hi
  refine le_trans ?_ (le_trans h ?_)
  · refine measureReal_mono ?_
    intro v hv
    by_contra hx
    apply hv
    intro x y _
    have hb : susc (ham (F v) μ J) β x y ≤ 8/(W/2^32) :=
      le_of_not_gt fun hxy => hx ⟨x,y,hxy⟩
    refine (mul_le_mul_of_nonneg_left hb (cost_pos ht (len_pos 0)).le).trans ?_
    norm_num [Scale.cost,cap,len,aa]
    field_simp
    linarith
  · rw [show W/2^32/W = (2^32)⁻¹ by field_simp]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hq 2) (by norm_num : (0:ℝ) ≤ 4)) (by positivity)).trans ?_
    norm_num [fineP]

theorem pass (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) (g : Layout d J t)
    (hz : Fintype.card I ≤ cap (len n)) :
    (iid I W).real (miss d J t μ β (len n) (aa n)) ≤ fineP n := by
  cases n with
  | zero =>
    refine first_case (d := d) (J := J) (μ := μ) (β := β) hW ht ht' hz id ?_
    have h := control_prob μ g.nn g.symm hb hW (by positivity : 0 < W/2^32) (by linarith)
    exact h.trans (by gcongr; norm_num)
  | succ n => exact success hW ht ht' hb μ _ g hz

theorem pass_lock (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64) (hb : 0 < β)
    (hc : 32 ≤ β * W) (hm : |μ| ≤ W/2) (hp : p = W ∨ p = -W)
    (n : ℕ) (g : Layout d J t) (hz : Fintype.card I ≤ cap (len n))
    {i : I} (hi : J i i = 0) :
    (iid I W).real (lock i p ⁻¹' miss d J t μ β (len n) (aa n)) ≤ fineP n := by
  cases n with
  | zero =>
    exact first_case hW ht ht' hz (lock i p)
      (pin_tail g hW ht' hb hc hm (by positivity) (by linarith) hi hp)
  | succ n => exact pin_success hW ht ht' hb hc hm hp _ g hz hi

theorem near_lock (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64) (hb : 0 < β)
    (hc : 32 ≤ β * W) (hm : |μ| ≤ W/2) (hp : p = W ∨ p = -W)
    (n : ℕ) (g : Layout d J t) {i : I} (hi : J i i = 0) (x : I) :
    (iid I W).real {v | ¬near d J t μ β (len n) (aa n) (lock i p v) x} ≤ fineP n := by
  let D := ball d x (len n)
  let _ := iid_prob (I := I) hW
  let M := miss (sub d D) (sub J D) t μ β (len n) (aa n)
  by_cases hx : i ∈ D
  · refine le_trans (measureReal_mono ?_) ((pre_prob D (lock ⟨i,hx⟩ p ⁻¹' M) hW).trans
      (pass_lock hW ht ht' hb hc hm hp n (g.subgraph D) (size g (len_pos n) x) hi))
    intro v hv
    change lock _ _ (draw D v) ∈ M
    rw [← lock_in hx]
    exact hv
  · refine le_trans (measureReal_mono ?_) ((pre_prob D M hW).trans
      (pass hW ht ht' hb.le μ n (g.subgraph D) (size g (len_pos n) x)))
    intro v hv
    change draw D v ∈ M
    rw [← lock_out hx p]
    exact hv

def fineLoss (n : ℕ) : ℝ := (2^(12+n))⁻¹

theorem fineLoss_pos (n : ℕ) : 0 < fineLoss n := by unfold fineLoss; positivity

theorem fineLoss_succ (n : ℕ) : fineLoss (n+1) = fineLoss n / 2 := by
  rw [fineLoss,fineLoss,← Nat.add_assoc,pow_succ,_root_.mul_inv_rev,div_eq_mul_inv,mul_comm]

theorem fineLoss_lim : Tendsto fineLoss atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht : Tendsto (fun n : ℕ => 12+n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id
  exact (h.comp ht).inv_tendsto_atTop

theorem cap_tiny (n : ℕ) : (cap (len (n+1)):ℝ) * tiny n ≤ fineLoss n := by
  rw [cap_len,tiny,mul_add]
  cases n with
  | zero => norm_num [aa,fineP,fineLoss]
  | succ n =>
    have h (k : ℕ) (hk : 2+8*(n+1+1) + (12+(n+1)+1) ≤ k) :
        (2:ℝ)^(2+8*(n+1+1)) * (2^k)⁻¹ ≤ fineLoss (n+1) / 2 := by
      rw [fineLoss,← div_eq_mul_inv,inv_eq_one_div,← div_mul_eq_div_div,← pow_succ,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    have ha : 2+8*(n+1+1) + (12+(n+1)+1) ≤ A (n+1) := by
      clear h
      unfold A
      induction n with
      | zero => norm_num
      | succ n ih => rw [pow_succ _ (n+1)]; omega
    exact (add_le_add (h (A (n+1)) ha) (h (P (n+1)) (by unfold P; refine Nat.le_add_right_of_le ?_; omega))).trans_eq
      (add_halves _)


theorem wider (hW : 0 < W) (ht : t ≤ W/2^64) : t ≤ W/850 :=
  ht.trans (div_le_div_of_nonneg_left hW.le (by norm_num) (by norm_num))

def pp (n : ℕ) : ℝ := if 41 ≤ n then fineP n else 1
def err (n : ℕ) : ℝ := aa n + pp n

theorem pp_pos (n : ℕ) : 0 < pp n := by
  unfold pp; split; exact fineP_pos _; exact zero_lt_one

theorem err_pos (n : ℕ) : 0 < err n := add_pos (aa_pos n) (pp_pos n)

theorem near_free (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) (g : Layout d J t) (x : I) :
    (iid I W).real {v | ¬near d J t μ β (len n) (aa n) v x} ≤ pp n := by
  let _ := iid_prob (I := I) hW
  unfold pp
  split
  · next hn =>
    cases n with
    | zero => omega
    | succ n => exact near_wide hW ht ht' hb μ _ hn g x
  · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

def scaleUp : ℝ := 2^400
def loss (n : ℕ) : ℝ := scaleUp * fineLoss n

theorem scaleUp_pos : 0 < scaleUp := by unfold scaleUp; positivity

theorem loss_pos (n : ℕ) : 0 < loss n := mul_pos scaleUp_pos (fineLoss_pos n)

theorem loss_succ (n : ℕ) : loss (n+1) = loss n / 2 := by
  rw [loss,loss,fineLoss_succ,mul_div_assoc]

theorem loss_lim : Tendsto loss atTop (𝓝 0) := by
  unfold loss
  simpa only [mul_zero] using fineLoss_lim.const_mul scaleUp

theorem cap_error (n : ℕ) : (cap (len (n+1)):ℝ) * err n ≤ loss n := by
  by_cases h : 41 ≤ n
  · rw [err,pp,ite_eq_left h]
    exact (cap_tiny n).trans (le_mul_of_one_le_left (fineLoss_pos n).le
      (by unfold scaleUp; exact one_le_pow₀ (by norm_num)))
  have ha : aa n ≤ 1 := by
    cases n with
    | zero => norm_num [aa]
    | succ n => exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [err,pp,ite_eq_right h,cap_len]
  refine (mul_le_mul_of_nonneg_left (show aa n+1 ≤ 2 by linarith) (by positivity)).trans ?_
  rw [loss,fineLoss,scaleUp,← pow_succ,← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem error_loss (n : ℕ) : err n ≤ loss n := by
  refine (le_mul_of_one_le_left (err_pos n).le ?_).trans (cap_error n)
  rw [cap_len]
  exact one_le_pow₀ (by norm_num)

end DirtyBH.Pressure
