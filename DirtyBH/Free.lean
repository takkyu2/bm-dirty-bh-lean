module

public import DirtyBH.Rows
public import DirtyBH.Variation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}


def phi (H : Mat I) (β : ℝ) : ℝ := Real.log (part H β) / β

def avg (H : Mat I) (β : ℝ) (a : Conf I → ℝ) :=
  (∑ m, a m * heat H β m m) / part H β

def without (i : I) (m : Conf I) := mass m - pop m i

theorem phi_var (hβ : 0 < β) {F : ℝ → Mat I} (x : ℝ) (a : Conf I → ℝ)
    (hp : 0 < part (F x) β) (h : ∀ r, F (x+r) = F x - r • diagonal a) :
    HasDerivAt (fun u => phi (F u) β) (avg (F x) β a) x := by
  have he (r : ℝ) : (-β) • F (x+r) = (-β) • F x + r • (β • diagonal a) := by
    rw [h,smul_sub,smul_smul,smul_smul,neg_mul,neg_smul (β*r),sub_neg_eq_add,mul_comm β]
  have hd : HasDerivAt (fun u => part (F u) β)
      (trace (heat (F x) β * (β • diagonal a))) x :=
    trace_var (F := fun u => (-β) • F u) x _ he
  have hh := (hd.log hp.ne').div_const β
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul] at hh
  have hi : trace (heat (F x) β * diagonal a) = ∑ m, a m * heat (F x) β m m := by
    simp [trace,diag_apply,mul_diagonal,mul_comm]
  rw [hi, mul_div_assoc,mul_div_cancel_left₀ _ hβ.ne'] at hh
  exact hh

theorem phi_mu (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 < β) :
    HasDerivAt (fun u => phi (ham v u J) β) (mean (ham v μ J) β) μ :=
  phi_var hb μ mass (part_pos v μ hJ hb.le) (fun r => tilt_ham v μ r J)

theorem avg_sub (a b : Conf I → ℝ) (H : Mat I) (β : ℝ) :
    avg H β (fun m => a m - b m) = avg H β a - avg H β b := by
  simp only [avg,sub_mul,sum_sub_distrib,sub_div]

theorem local_avg (H : Mat I) (β : ℝ) (i : I) :
    avg H β (fun m => pop m i) = green H β β i i := by
  rw [← equal_time,avg,oneBody,hop,occupied]
  simp [trace,diag_apply,mul_diagonal,mul_comm]

theorem avg_others (H : Mat I) (β : ℝ) (i : I) :
    avg H β (without i) = mean H β - green H β β i i := by
  rw [← local_avg,← show avg H β mass = mean H β by rfl]
  exact avg_sub _ _ _ _

theorem avg_ct {F : ℝ → Mat I} (h : Continuous F) (a : Conf I → ℝ)
    (hp : ∀ r, 0 < part (F r) β) :
    Continuous fun r => avg (F r) β a := by
  refine Continuous.div ?_ ((part_ct β).comp h) (fun r => (hp r).ne')
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (((heat_ct β).comp h).matrix_elem m m)

theorem phi_ct (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β) :
    Continuous (fun v => phi (ham v μ J) β) :=
  (((part_ct β).comp (ham_ct μ J)).log fun v => (part_pos v μ hJ hb).ne').div_const _

theorem phi_range (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 < β) (he : 0 < η) :
    phi (ham v (μ+η) J) β - phi (ham v (μ-η) J) β ∈
      Set.Icc (0:ℝ) (2*η*Fintype.card I) := by
  have hd (u : ℝ) := phi_mu v u hJ hb
  obtain ⟨u,_,hu⟩ := exists_hasDerivAt_eq_slope _ _ (by linarith : μ-η < μ+η)
    (continuous_iff_continuousAt.mpr (fun r => (hd r).continuousAt) |>.continuousOn)
    (fun r _ => hd r)
  have hm := mean_range v u hJ hb.le
  rw [show μ + η - (μ - η) = 2*η by ring] at hu
  rw [eq_div_iff (by positivity : 2 * η ≠ 0)] at hu
  rw [← hu,mul_comm (mean (ham v u J) β)]
  exact ⟨mul_nonneg (by positivity) hm.1,mul_le_mul_of_nonneg_left hm.2 (by positivity)⟩

omit [DecidableEq I] in
theorem without_mono (i : I) {m n : Conf I} (h : mass m < mass n) :
    without i m ≤ without i n := by
  obtain ⟨j,hj⟩ := mass_int m
  obtain ⟨k,hk⟩ := mass_int n
  have hl : j < k := by exact_mod_cast (hj ▸ hk ▸ h : (j:ℝ) < k)
  have he : mass m + 1 ≤ mass n := by rw [hj,hk]; exact_mod_cast (by omega : j+1 ≤ k)
  unfold without pop
  split_ifs <;> linarith

theorem weighted_order {α : Type} [Fintype α] (w z f : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i j, (f i - f j) * (z i - z j) ≥ 0) :
    (∑ i, f i * w i) * (∑ i, z i * w i) ≤ (∑ i, f i * (z i * w i)) * ∑ i, w i := by
  have h (i j : α) : 0 ≤
      f i * (z i * w i) * w j + w i * (f j * (z j * w j)) -
      (f i * w i * (z j * w j) + z i * w i * (f j * w j)) := by
    convert mul_nonneg (hf i j) (mul_nonneg (hw i) (hw j)) using 1
    ring
  have hh := sum_nonneg (s := univ) fun i _ => sum_nonneg (s := univ) fun j _ => h i j
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hh
  linarith

theorem others_step (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 ≤ β) (he : 0 ≤ η) (i : I) :
    avg (ham v μ J) β (without i) ≤ avg (ham v (μ+η) J) β (without i) := by
  let w := fun m => heat (ham v μ J) β m m
  let z := fun m : Conf I => Real.exp (β*η * mass m)
  have hm : ∀ m n, (without i m - without i n) * (z m - z n) ≥ 0 := by
    intro m n
    have hp := mul_nonneg hb he
    rcases lt_trichotomy (mass m) (mass n) with h|h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (without_mono i h))
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hp)))
    · simp [z,h]
    · exact mul_nonneg (sub_nonneg.mpr (without_mono i h))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hp)))
  refine (div_le_div_iff₀ (part_pos v μ hJ hb) (part_pos v (μ+η) hJ hb)).mpr ?_
  simp only [part,trace,diag_apply,tilt_heat,fugacity,diagonal_mul]
  exact weighted_order w z _ (fun m => heat_nn _ _ hJ hb m m) hm

theorem others_mono (v : I → ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β) (i : I) :
    Monotone (fun μ => avg (ham v μ J) β (without i)) := by
  intro μ ν h
  simpa only [add_sub_cancel] using others_step v μ hJ hb (sub_nonneg.mpr h) i

end DirtyBH.Pressure
