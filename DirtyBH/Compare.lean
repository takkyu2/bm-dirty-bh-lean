module

public import DirtyBH.Flux

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}


omit [DecidableEq I] in
theorem plus_mono (i : I) {m n : Conf I} (h : mass m < mass n) :
    mass m + pop m i ≤ mass n + pop n i := by
  obtain ⟨j,hj⟩ := mass_int m
  obtain ⟨k,hk⟩ := mass_int n
  have hl : j < k := by exact_mod_cast (hj ▸ hk ▸ h : (j:ℝ) < k)
  have he : mass m + 1 ≤ mass n := by rw [hj,hk]; exact_mod_cast (by omega : j+1 ≤ k)
  unfold pop
  split_ifs <;> linarith

theorem avg_plus (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 ≤ β) (he : 0 ≤ η) (i : I) :
    avg (ham v μ J) β (fun m => mass m + pop m i) ≤
      avg (ham v (μ+η) J) β (fun m => mass m + pop m i) := by
  let w := fun m => heat (ham v μ J) β m m
  let z := fun m : Conf I => Real.exp (β*η * mass m)
  let f := fun m : Conf I => mass m + pop m i
  have hm : ∀ m n, (f m - f n) * (z m - z n) ≥ 0 := by
    intro m n
    have hp := mul_nonneg hb he
    rcases lt_trichotomy (mass m) (mass n) with h|h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (plus_mono i h))
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hp)))
    · simp [z,h]
    · exact mul_nonneg (sub_nonneg.mpr (plus_mono i h))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hp)))
  refine (div_le_div_iff₀ (part_pos v μ hJ hb) (part_pos v (μ+η) hJ hb)).mpr ?_
  simp only [part,trace,diag_apply,tilt_heat,fugacity,diagonal_mul]
  exact weighted_order w z f (fun m => heat_nn _ _ hJ hb m m) hm

theorem rho_change (v : I → ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 ≤ β) {a b : ℝ} (hab : a ≤ b) (i : I) :
    |rho J β i b v - rho J β i a v| ≤ mean (ham v b J) β - mean (ham v a J) β := by
  have hp := avg_plus v a hJ hb (sub_nonneg.mpr hab) i
  have he (H : Mat I) : avg H β (fun m => mass m + pop m i) =
      mean H β + green H β β i i := by
    rw [← local_avg]
    simp only [avg,mean,add_mul,sum_add_distrib,add_div]
  rw [add_sub_cancel,he,he] at hp
  have hm := others_mono v hJ hb i hab
  simp only [avg_others] at hm
  unfold rho
  rw [abs_le]; constructor <;> linarith

theorem tilt_mean (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (ha : 1 ≤ β * η) {d : ℝ} (hd : d = 1 ∨ d = -1) (k : ℤ)
    (hk : d * (mean (ham v (μ+d*η) J) β - k) ≤ 3 / 4) :
    β * η * (d * (mean (ham v μ J) β - k)) ≤ 3 := by
  let H := ham v μ J
  let K := ham v (μ+d*η) J
  have hp := part_pos v μ hJ hb
  have h (m : Conf I) : (β*η*d*(mass m - k) + 1) * heat H β m m ≤
      Real.exp (-(β*(d*η))*k) * heat K β m m := by
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (heat_nn v μ hJ hb m m)).trans_eq ?_
    unfold K
    rw [tilt_heat,fugacity,diagonal_mul,← mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hh := sum_le_sum (s := univ) fun m _ => h m
  simp only [add_mul,one_mul,sum_add_distrib,mul_assoc,← Finset.mul_sum] at hh
  have hj : β*η*d*((mean H β-k)*part H β) + part H β ≤ 4 * part H β := by
    rw [← mean_center H hp,mul_assoc,mul_assoc β]
    exact hh.trans (ratio_bound v μ hJ hb ha hd k hk)
  apply le_of_mul_le_mul_right _ hp
  unfold H at hj
  linarith

theorem small_swing (v : I → ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 < β) (he : 0 < η) (ha : 2 ≤ β*η)
    (hm : mean (ham v (μ+η) J) β - mean (ham v (μ-η) J) β ≤ 1/2)
    {ν : ℝ} (hu : |ν-μ| ≤ η/2) (x : I) :
    |rho J β x ν v - rho J β x μ v| ≤ 12 / (β * η) := by
  let k := round ((mean (ham v (μ+η) J) β + mean (ham v (μ-η) J) β) / 2)
  have hr : |(mean (ham v (μ+η) J) β + mean (ham v (μ-η) J) β) / 2 - k| ≤ 1/2 :=
    abs_sub_round _
  have hc (w : ℝ) (hw : |w-μ| ≤ η/2) :
      |mean (ham v w J) β - k| ≤ 6 / (β * η) := by
    have h₀ := mean_mono v hJ hb.le
    have h (d : ℝ) (hd : d = 1 ∨ d = -1) :=
      tilt_mean v w hJ hb.le (η := η/2) (by linarith) hd k
    rcases abs_le.mp hw with ⟨hw₁,hw₂⟩
    rcases abs_le.mp hr with ⟨hr₁,hr₂⟩
    have h₁ := h (-1) (.inr rfl) (by
      have hi := h₀ (show μ-η ≤ w + -1 * (η/2) by linarith)
      dsimp only at hi
      linarith)
    have h₂ := h 1 (.inl rfl) (by
      have hi := h₀ (show w + 1 * (η/2) ≤ μ+η by linarith)
      dsimp only at hi
      linarith)
    rw [abs_le,← neg_div]
    constructor
    · rw [div_le_iff₀ (by positivity)]; linarith
    · rw [le_div_iff₀ (by positivity)]; linarith
  have hw := abs_le.mp (hc ν hu)
  have hw' := abs_le.mp (hc μ (by rw [sub_self,abs_zero]; positivity))
  rw [show (12:ℝ)/(β*η) = 6/(β*η)+6/(β*η) by ring]
  rcases le_total μ ν with h|h
  · exact (rho_change v hJ hb.le h x).trans (by linarith)
  · rw [abs_sub_comm]
    exact (rho_change v hJ hb.le h x).trans (by linarith)

variable {d : I → I → ℕ}

theorem pin_swing (g : Layout d J t) (hW : 0 < W)
    (ht : t ≤ W/2^64) (hb : 0 < β) (hc : 32 ≤ β * W)
    (hm : |μ| ≤ W/2) (_he : 0 < η) (hw : η ≤ W/4)
    {i : I} (hi : J i i = 0) {p : ℝ} (hp : p = W ∨ p = -W)
    (v : I → ℝ) (hv : gate i p J μ β η v ≤ 1/4) :
    mean (ham (lock i p v) (μ+η) J) β - mean (ham (lock i p v) (μ-η) J) β ≤ 1/2 := by
  unfold gate at hv
  rw [avg_others,avg_others] at hv
  have h (u : ℝ) := green_range (lock i p v) u g.nn g.symm hb.le le_rfl i i
  have hlock : lock i p v i = p := by simp [lock]
  rcases hp with h₁|h₁
  · have h₂ := high_energy g (lock i p v) (μ+η) hW ht hb hc hi
      (by linarith [(abs_le.mp hm).2])
    linarith [(h (μ-η)).1]
  · have h₂ := low_energy g (lock i p v) (μ-η) hW ht hb hc hi
      (by linarith [(abs_le.mp hm).1])
    linarith [(h (μ+η)).2]

def pm (W : ℝ) (i : I) (p : ℝ) (J : I → I → ℝ) (β : ℝ) (x : I) (μ : ℝ) :=
  ∫ v, rho J β x μ (lock i p v) ∂iid I W

theorem pm_modulus (g : Layout d J t) (hW : 0 < W)
    (ht : t ≤ W/2^64) (hb : 0 < β) (hc : 32 ≤ β * W)
    (hm : |μ| ≤ W/2) (he : 0 < η) (hw : η ≤ W/4)
    {i : I} (hi : J i i = 0) {p : ℝ} (hp : p = W ∨ p = -W)
    (ha : 2 ≤ β*η) {ν : ℝ} (hu : |ν-μ| ≤ η/2) (x : I) :
    |pm W i p J β x ν - pm W i p J β x μ| ≤ 12/(β*η) + 4 * ((Fintype.card I:ℝ)^2 * (η/W)) := by
  let _ := iid_prob (I := I) hW
  have hj (w : ℝ) : Integrable (fun v => rho J β x w (lock i p v)) (iid I W) :=
    iid_int hW ((green_ct w β g.nn hb.le x x).comp (lock_ct i p))
  have hl := iid_int hW (gate_ct i p μ η g.nn hb.le)
  have hs (v : I → ℝ) :
      |rho J β x ν (lock i p v) - rho J β x μ (lock i p v)| ≤
          12/(β*η) + 4 * gate i p J μ β η v := by
    by_cases h : gate i p J μ β η v ≤ 1/4
    · refine (small_swing _ g.nn hb he ha (pin_swing g hW ht hb hc hm he hw hi hp v h) hu x).trans ?_
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (gate_nn i p μ g.nn hb.le he.le v))
    · have h₁ := green_range (lock i p v) ν g.nn g.symm hb.le le_rfl x x
      have h₂ := green_range (lock i p v) μ g.nn g.symm hb.le le_rfl x x
      have h₃ : 0 < 12/(β*η) := by positivity
      unfold rho
      rw [abs_le]
      constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  unfold pm
  rw [← integral_sub (hj ν) (hj μ),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono ((hj ν).sub (hj μ)).norm
    ((integrable_const (12/(β*η))).add (hl.const_mul 4)) hs).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hl.const_mul 4),integral_const,probReal_univ,
    one_smul,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (gate_expect i p μ g.nn g.symm hW hb he)
    (by norm_num))

end DirtyBH.Pressure
