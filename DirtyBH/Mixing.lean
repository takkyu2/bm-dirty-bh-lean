module

public import DirtyBH.IsolatedMode

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : I → ℝ} {i j k l : Conf I} {B : Basis H} {x : I} {d L u E : ℝ}

theorem retained (B : Basis H) (x : I) (E u : ℝ) (i k : Conf I) :
    source B x i k^2 * Real.exp (-u*(B.e k-E)) ≤ greens B (hot0 H E u) x i := by
  rw [greens_sum]
  exact single_le_sum (f := fun k => source B x i k^2 * Real.exp (-u*(B.e k-E)))
    (fun _ _ => by positivity) (mem_univ k)

theorem source_sq (B : Basis H) (x : I) (i j : Conf I) :
    source B x i j ^ 2 ≤ density B x j := by
  rw [← source_in]
  exact single_le_sum (f := fun i => source B x i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem source_le (B : Basis H) (x : I) (i j : Conf I) : |source B x i j| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  exact (source_sq B x i j).trans (density_mem B x j).2

theorem Cross.addition (h : Cross B i j) (hk : Second B j k L) (x : I) (hu : 0 ≤ u) :
    greens B (hot0 H (B.e i) u) x i ≤
      source B x i j^2 + source B x i k^2 * Real.exp (-u*(B.e k-B.e j)) + Real.exp (-u*L) := by
  have he := (abs_le.mp ((h.high hk x).1.tail hu)).2
  have ha := (h.timelines x u).2.2
  rw [atTime,← add_sum_erase _ _ (show k ∈ univ.erase j from mem_erase.mpr ⟨hk.diff,mem_univ _⟩)]
    at ha
  rw [h.eq]
  unfold atTime others at he
  unfold sourceW above at he ha
  linarith only [ha,he]

theorem mix_scalar {ρ n p Z Y m r f a b : ℝ} (hp : ρ ≠ 0) (_hn : 0 ≤ n)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : |b| ≤ 1) (hm : n ≤ m) (hr : ρ^2 ≤ n)
    (hg : Z*a ≤ Y) (hq : |p/ρ-Y| ≤ (m+ρ^2)/2)
    (hf : |p-n*ρ-f*b*a| ≤ r) :
    |ρ| * (Z*a - 2*m) ≤ |f| + r := by
  have hl : Z*a - 2*m ≤ p/ρ - n := by linarith [(abs_le.mp hq).1]
  calc
    _ ≤ |ρ| * |p/ρ-n| := mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (abs_nonneg _)
    _ = |p-n*ρ| := by rw [← abs_mul]; congr 1; field_simp
    _ ≤ |f*b*a| + r := by linarith only [hf,abs_sub_abs_le_abs_sub (p-n*ρ) (f*b*a)]
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha]
      exact add_le_add_left ((mul_le_of_le_one_right (by positivity) ha').trans
        (mul_le_of_le_one_right (abs_nonneg _) hb)) _

/-- A transfer at the crossing forces density mixing at the selected site. -/
theorem Cross.local_mixing {B : Basis (ham v μ J)} (h : Cross B i j) (hk : Second B j k L)
    (hJ : ∀ i j, 0 ≤ J i j) (hp : source B x i j ≠ 0) (hu : 0 ≤ u) :
    |source B x i j| * (source B x i k^2 * Real.exp (-u*(B.e k-B.e j)) -
      2*(density B x i+density B x j)) ≤ |occ B x j k| + Real.exp (-u*L) := by
  refine mix_scalar hp (density_mem B x j).1 (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu)
      (sub_nonneg.mpr hk.pos.le))) (source_le B x i k)
    (le_add_of_nonneg_left (density_mem B x i).1) (source_sq B x i j)
    ?_ (h.relative hJ x hp hu).1 (h.mixing hk x hu)
  rw [h.eq]
  exact retained B x _ _ _ _

theorem Cross.second_add {B : Basis (ham v μ J)} (h : Cross B i j) (hk : Second B j k L)
    (hJ : ∀ i j, 0 ≤ J i j) (x : I) (l : Conf I) (hu : 0 ≤ u) :
    source B x j l^2 * Real.exp (-u*(B.e l-B.e i)) ≤
      2 * source B x i j^2 + source B x i k^2 * Real.exp (-u*(B.e k-B.e j)) +
        Real.exp (-u*L) := by
  apply le_trans (retained B x _ _ _ l)
  linarith only [(abs_le.mp (h.sandwich hJ x hu).1).2,h.addition hk x hu]

end DirtyBH.Res
