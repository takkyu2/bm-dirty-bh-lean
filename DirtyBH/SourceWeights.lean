module

public import DirtyBH.TimeSum

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {i j : Conf I} {B : Basis H} {d E u L : ℝ}

def above (B : Basis H) (E : ℝ) : Conf I → ℝ := fun k => B.e k-E

def stays (B : Basis H) (i : Conf I) (d : ℝ) :=
  ∀ k, k ≠ i → B.q k = B.q i → B.e i + d ≤ B.e k

def plusW (B : Basis H) (x : I) (i j : Conf I) :=
  fun k => occ B x j k * source B x i k

def minusW (B : Basis H) (x : I) (i j : Conf I) :=
  fun k => occ B x i k * source B x k j

def sourceW (B : Basis H) (x : I) (i : Conf I) :=
  fun k => source B x i k ^ 2

theorem products {α : Type} [Fintype α] (s : Finset α) (f g : α → ℝ)
    (hf : ∑ k, f k ^ 2 ≤ 1) (hg : ∑ k, g k ^ 2 ≤ 1) : (∑ k ∈ s, |f k * g k|) ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
    (le_trans ?_ (show ((∑ k, f k ^ 2)+(∑ k, g k ^ 2))/2 ≤ 1 by linarith))
  rw [← sum_add_distrib,Finset.sum_div]
  exact sum_le_sum fun k _ => by
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (f k-g k),sq_nonneg (f k+g k)]

theorem sourceW_le (B : Basis H) (x : I) (i : Conf I) (s : Finset (Conf I)) :
    ∑ k ∈ s, |sourceW B x i k| ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans ?_
  simp only [sourceW,abs_pow,sq_abs,source_out]
  linarith [(density_mem B x i).1]

theorem Cross.weights (h : Cross B i j) (hi : stays B i d) (hj : stays B j d) (x : I) :
    let e := above B (B.e i)
    supported (univ.erase j) e (plusW B x i j) d ∧
    supported (univ.erase i) e (minusW B x i j) d ∧
    supported (univ.erase j) e (sourceW B x i) d := by
  have hp (k) (hk : k ∈ univ.erase j) (hs : source B x i k ≠ 0) :
      d ≤ above B (B.e i) k := by
    have he := hj k (mem_erase.mp hk).1 ((source_charge B x hs).trans h.next.symm)
    unfold above
    linarith [h.eq]
  have hm (l) : ∑ k, occ B x l k ^ 2 ≤ 1 := (occ_norm B x l).trans_le (density_mem B x l).2
  have ha : ∑ k, source B x i k ^ 2 ≤ 1 := (source_out B x i).trans_le
    (sub_le_self _ (density_mem B x i).1)
  have hb : ∑ k, source B x k j ^ 2 ≤ 1 := (source_in B x j).trans_le (density_mem B x j).2
  refine ⟨⟨fun k hk he => hp k hk (right_ne_zero_of_mul he),products _ _ _ (hm j) ha⟩,
    ⟨fun k hk he => ?_,products _ _ _ (hm i) hb⟩,
    ⟨fun k hk he => hp k hk (fun he' => he (by simp [sourceW,he'])),sourceW_le B x i _⟩⟩
  have hs := source_charge B x (i := k) (j := j) (right_ne_zero_of_mul he)
  have hh := hi k (mem_erase.mp hk).1 (by linarith only [hs,h.next])
  unfold above
  linarith

end DirtyBH.Res
