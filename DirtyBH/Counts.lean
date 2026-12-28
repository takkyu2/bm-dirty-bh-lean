module

public import DirtyBH.FullGap

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {B : Basis H} {G E N : ℝ} {v : I → ℝ}

def count0 (H : Mat I) := ground H (total I)

theorem mean_eq (H : Mat I) (β : ℝ) :
    mean H β = trace (heat H β * total I)/part H β := by
  simp only [mean,total,trace,diag_apply,mul_diagonal,mul_comm (mass _)]

theorem count0_lim (h : Hᵀ = H) : Tendsto (mean H) atTop (𝓝 (count0 H)) := by
  simpa only [show mean H = _ from funext (mean_eq H),count0] using cooling h (total I)

theorem Basis.rotate_number (B : Basis H) : rotate B.U (total I) = diagonal B.q := by
  have h : total I * B.U.val = B.U.val * diagonal B.q := by
    ext m i
    rw [total,diagonal_mul,mul_diagonal]
    by_cases he : B.U.val m i = 0
    · simp [he]
    rw [B.sector m i he,mul_comm]
  rw [rotate,mul_assoc,h,← mul_assoc]
  simp

theorem Basis.tilt (B : Basis (ham v μ J)) (δ : ℝ) :
    ham v (μ+δ) J =
      B.U.val * diagonal (fun i => B.e i - δ*B.q i) * ↑B.U⁻¹ := by
  have ht : total I = B.U.val * diagonal B.q * ↑B.U⁻¹ := by
    rw [← B.rotate_number]
    simp [rotate,mul_assoc]
  rw [tilt_ham]
  conv_lhs => lhs; rw [B.form]
  rw [ht,← smul_mul_assoc,← mul_smul_comm,← diagonal_smul]
  rw [← sub_mul,← mul_sub,diagonal_sub]
  rfl

theorem Basis.integer (B : Basis H) (i : Conf I) : ∃ k : ℤ, B.q i = k := by
  obtain ⟨m,hm⟩ := column_ne B.U i
  rw [← B.sector m i hm]
  exact mass_int _

theorem Basis.unit_step (B : Basis H) {i j : Conf I} (h : B.q i < B.q j) :
    B.q i + 1 ≤ B.q j := by
  obtain ⟨a,ha⟩ := B.integer i
  obtain ⟨b,hb⟩ := B.integer j
  rw [ha,hb] at h ⊢
  have he : a < b := by exact_mod_cast h
  exact_mod_cast (show a+1 ≤ b by omega)

theorem Basis.straddle (B : Basis (ham v μ J)) (δ : ℝ) :
    ∃ i j, B.q i ≤ count0 (ham v (μ+δ) J) ∧ count0 (ham v (μ+δ) J) ≤ B.q j ∧
    (∀ k, B.e i - δ*B.q i ≤ B.e k - δ*B.q k) ∧
    (∀ k, B.e j - δ*B.q j ≤ B.e k - δ*B.q k) := by
  classical
  let K := ham v (μ+δ) J
  obtain ⟨w,hw,hm,hf⟩ := ground_eq (B.tilt δ)
  have hs : ∑ i, w i = 1 := by
    have h₁ : ground K 1 = 1 := by
      have hk : Kᵀ = K := by
        unfold K
        rw [B.tilt δ,transpose_mul,transpose_mul,B.orth,
          diagonal_transpose,transpose_transpose,mul_assoc]
      apply tendsto_nhds_unique (cooling hk _)
      refine tendsto_const_nhds.congr (fun β => ?_)
      have hp : 0 < part K β := by
        unfold K
        rw [part_form (B.tilt δ)]
        exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
      rw [mul_one,← part,div_self hp.ne']
    simpa [rotate] using (hf 1).symm.trans h₁
  let s := univ.filter fun i => 0 < w i
  have hne : s.Nonempty := by
    by_contra h
    have hh : ∀ i, w i = 0 := fun i => le_antisymm (le_of_not_gt fun hi =>
      h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩) (hw _)
    simp [hh] at hs
  obtain ⟨i,hi,hl⟩ := exists_min_image s B.q hne
  obtain ⟨j,hj,hu⟩ := exists_max_image s B.q hne
  refine ⟨i,j,?_,?_,hm i (mem_filter.mp hi).2,hm j (mem_filter.mp hj).2⟩
  · rw [count0,hf,B.rotate_number,← one_mul (B.q i),← hs,Finset.sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [diagonal_apply_eq]
    rcases (hw k).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (hl _ (mem_filter.mpr ⟨mem_univ _,h⟩)) h.le
  · rw [count0,hf,B.rotate_number,← one_mul (B.q j),← hs,Finset.sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [diagonal_apply_eq]
    rcases (hw k).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (hu _ (mem_filter.mpr ⟨mem_univ _,h⟩)) h.le

end DirtyBH.Res
