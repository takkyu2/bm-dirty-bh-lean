module

public import DirtyBH.Tilt

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.HC

open Wire
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}


open scoped Matrix.Norms.Operator

theorem ham_ct (μ : ℝ) (J : I → I → ℝ) : Continuous fun v => ham v μ J := by
  refine Continuous.sub (continuous_matrix fun m n => ?_) continuous_const
  simp only [diagonal_apply,diagE]
  by_cases h : m = n <;> simp only [h,↓reduceIte] <;> fun_prop

theorem heat_ct (β : ℝ) : Continuous fun H : Mat I => heat H β :=
  NormedSpace.exp_continuous.comp (show Continuous (fun H : Mat I => (-β) • H) by fun_prop)

theorem part_ct (β : ℝ) : Continuous fun H : Mat I => part H β :=
  (heat_ct β).matrix_trace

theorem mean_ct (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) {β : ℝ} (hb : 0 ≤ β) :
    Continuous fun v => mean (ham v μ J) β := by
  refine Continuous.div ?_ ((part_ct β).comp (ham_ct μ J)) (fun v => (part_pos v μ hJ hb).ne')
  exact continuous_finsetSum _ fun m _ => continuous_const.mul
    (((heat_ct β).comp (ham_ct μ J)).matrix_elem m m)

omit [DecidableEq I] in
theorem mass_range (m : Conf I) : mass m ∈ Set.Icc (0:ℝ) (Fintype.card I) := by
  constructor
  · exact sum_nonneg fun i _ => by unfold pop; split <;> norm_num
  · refine le_trans (sum_le_sum (s := univ) (g := fun _ => (1:ℝ)) ?_) (by simp)
    intro i _
    unfold pop; split <;> norm_num

theorem mean_range (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) {β : ℝ} (hb : 0 ≤ β) :
    mean (ham v μ J) β ∈ Set.Icc (0:ℝ) (Fintype.card I) := by
  have hp := part_pos v μ hJ hb
  have h m := heat_nn v μ hJ hb m m
  refine ⟨div_nonneg (sum_nonneg fun m _ => mul_nonneg (mass_range m).1 (h m)) hp.le,
    (div_le_iff₀ hp).mpr ?_⟩
  rw [part,trace,Finset.mul_sum]
  exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (mass_range m).2 (h m)

theorem mean_center (H : Mat I) {β : ℝ} (hp : 0 < part H β) (c : ℝ) :
    ∑ m, (mass m - c) * heat H β m m = (mean H β - c) * part H β := by
  simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,mean,div_mul_cancel₀ _ hp.ne']
  rfl

theorem mean_step (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    {β η : ℝ} (hb : 0 ≤ β) (he : 0 ≤ η) :
    mean (ham v μ J) β ≤ mean (ham v (μ+η) J) β := by
  let H := ham v μ J
  let c := mean H β
  have hp := part_pos v μ hJ hb
  have hk := part_pos v (μ+η) hJ hb
  have hi (m : Conf I) : Real.exp (β*η*c) * ((mass m - c) * heat H β m m) ≤
      (mass m - c) * heat (ham v (μ+η) J) β m m := by
    rw [tilt_heat,fugacity,diagonal_mul,← mul_assoc,← mul_assoc,mul_comm (Real.exp (β*η*c))]
    refine mul_le_mul_of_nonneg_right ?_ (heat_nn _ _ hJ hb m m)
    rcases le_total c (mass m) with h|h
    · exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (mul_nonneg hb he))) (sub_nonneg.mpr h)
    · exact mul_le_mul_of_nonpos_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (mul_nonneg hb he))) (sub_nonpos.mpr h)
  have h := sum_le_sum (s := univ) (fun m _ => hi m)
  rw [← Finset.mul_sum,mean_center H hp,mean_center _ hk,show mean H β - c = 0 from sub_self _,
    zero_mul,mul_zero] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h hk)

theorem mean_mono (v : I → ℝ) (hJ : ∀ i j, 0 ≤ J i j) {β : ℝ} (hb : 0 ≤ β) :
    Monotone (fun μ => mean (ham v μ J) β) := by
  intro μ ν h
  simpa only [add_sub_cancel] using mean_step v μ hJ hb (sub_nonneg.mpr h)

theorem shift_pot (v : I → ℝ) (μ δ : ℝ) (J : I → I → ℝ) :
    ham (v + fun _ => δ) μ J = ham v (μ-δ) J := by
  unfold ham
  congr 2
  funext m
  simp only [diagE,Pi.add_apply,show ∀ i, v i + δ - μ = v i - (μ-δ) by intro i; ring]

end DirtyBH.HC
