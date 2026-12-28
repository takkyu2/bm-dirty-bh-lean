module

public import DirtyBH.Contrast

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Band
variable {B : Basis H} {j k : Conf I} {d δ : ℝ} {p : ℕ} {w : Packet p}

def uniqueLow (B : Basis H) (j : Conf I) := ∀ k, k ≠ j → B.e j < B.e k

theorem Basis.symmetric (B : Basis H) : Hᵀ = H := by
  rw [B.form,transpose_mul,transpose_mul,B.orth,diagonal_transpose,
    transpose_transpose,mul_assoc]

theorem Basis.trace_one (B : Basis H) : ground H 1 = 1 := by
  apply tendsto_nhds_unique (cooling B.symmetric _)
  refine tendsto_const_nhds.congr (fun β => ?_)
  have hp : 0 < part H β := by
    rw [part_form B.form]
    exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [mul_one,← part,div_self hp.ne']

theorem uniqueLow.value (h : uniqueLow B j) (A : Mat I) :
    ground H A = rotate B.U A j j := by
  obtain ⟨z,hz,hm,hf⟩ := ground_eq B.form
  have hs (C : Mat I) : ground H C = z j * rotate B.U C j j := by
    rw [hf,sum_eq_single_of_mem j (mem_univ _)]
    intro l _ hl
    rw [show z l = 0 from le_antisymm (not_lt.mp fun hh =>
      (h l hl).not_ge (hm l hh j)) (hz l),zero_mul]
  have ht : z j = 1 := by
    simpa [rotate] using (hs 1).symm.trans B.trace_one
  rw [hs,ht,one_mul]

theorem uniqueLow.gram (h : uniqueLow B j) (hw : windowed w) (x y : I) :
    Band.gram w H x y = ∑ l, occ B x j l * occ B y j l * wave w (B.e l-B.e j) := by
  have hs (A : Mat I) : ground H A = ∑ l, (if l = j then (1:ℝ) else 0) * rotate B.U A l l :=
    by simp [h.value]
  rw [gram_formula hw B.form B.orth hs]
  simp [occ,amplitude]

theorem Second.line (h : Second B j k d) (hj : uniqueLow B j)
    (hw : windowed w) (ht : ∀ E, d ≤ E → |wave w E| ≤ δ) (hδ : 0 ≤ δ) (x y : I) :
    |Band.gram w H x y - occ B x j k * occ B y j k * wave w (B.e k-B.e j)| ≤ δ := by
  rw [hj.gram hw,← add_sum_erase _ _ (mem_univ k),add_sub_cancel_left]
  have ha (y) : ∑ l, occ B y j l ^ 2 ≤ 1 := (occ_norm _ _ _).trans_le (density_mem _ _ _).2
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ l ∈ univ.erase k, |occ B x j l * occ B y j l| * δ) ?_ ?_)
  · refine sum_le_sum fun l hl => ?_
    rw [abs_mul]
    by_cases hi : l = j
    · subst l; rw [sub_self,hw.2.1,abs_zero]
      exact mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
    by_cases he : occ B x j l = 0
    · simp [he]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact ht _ (le_sub_iff_add_le'.mpr
      (h.rest l hi (mem_erase.mp hl).1 (occ_charge B x he).symm))
  · rw [← sum_mul]
    exact mul_le_of_le_one_left hδ (products _ _ _ (ha x) (ha y))

end DirtyBH.Res
