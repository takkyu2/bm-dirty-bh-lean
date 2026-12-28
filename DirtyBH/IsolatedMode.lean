module

public import DirtyBH.Cost

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {i j k : Conf I} {B : Basis H} {x : I} {d L t u : ℝ}

/-- A selected third state in the upper sector and a gap to the other states there. -/
structure Second (B : Basis H) (j k : Conf I) (L : ℝ) : Prop where
  diff : k ≠ j
  sector : B.q k = B.q j
  pos : B.e j < B.e k
  rest : ∀ l, l ≠ j → l ≠ k → B.q l = B.q j → B.e j + L ≤ B.e l

theorem Second.stays (h : Second B j k L) (hl : d ≤ L) (hd : d ≤ B.e k-B.e j) :
    Res.stays B j d := by
  intro l hne he
  by_cases hk : l = k
  · rw [hk]; linarith
  linarith only [hl,h.rest l hne hk he]

theorem supported.cost {α : Type} {a e : α → ℝ} {s : Finset α}
    (h : supported s e a d) (hd : 0 < d) :
    |integralCost s e a| ≤ 1/d := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (div_le_div_of_nonneg_right h.2 hd.le))
  rw [Finset.sum_div]
  refine sum_le_sum fun k hk => ?_
  by_cases ha : a k = 0
  · simp [ha]
  have he := h.1 k hk ha
  rw [abs_div,abs_of_pos (hd.trans_le he)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hd he

theorem Cross.fast (h : Cross B i j) (hj : stays B j d) (x : I) (hd : 0 < d) :
    |susceptibility B x i j| ≤ 1/d := by
  apply supported.cost _ hd
  refine ⟨fun k hk ha => ?_,sourceW_le B x i _⟩
  have hs : source B x i k ≠ 0 := fun he => ha (by simp [he,sourceW])
  have hh := hj k (mem_erase.mp hk).1 ((source_charge B x hs).trans h.next.symm)
  unfold above
  linarith [h.eq]

def others (j k : Conf I) := (univ.erase j).erase k

theorem Cross.high (h : Cross B i j) (hk : Second B j k L) (x : I) :
    supported (others j k) (above B (B.e i)) (sourceW B x i) L ∧
    supported (others j k) (above B (B.e i)) (plusW B x i j) L := by
  have ha (l) (hl : l ∈ others j k) (hs : source B x i l ≠ 0) :
      L ≤ above B (B.e i) l := by
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hl
    have hh := hk.rest l (mem_erase.mp h₂).1 h₁ ((source_charge B x hs).trans h.next.symm)
    unfold above
    linarith [h.eq]
  refine ⟨⟨fun l hl ha' => ha l hl (fun he => ha' (by simp [he,sourceW])),sourceW_le B x i _⟩,
    ⟨fun l hl he => ha l hl (right_ne_zero_of_mul he),?_⟩⟩
  exact products _ (occ B x j) (source B x i) ((occ_norm B x j).trans_le (density_mem B x j).2)
    ((source_out B x i).trans_le (sub_le_self _ (density_mem B x i).1))

theorem Cross.pole (h : Cross B i j) (hk : Second B j k L) (x : I) (hl : 0 < L) :
    |susceptibility B x i j - source B x i k^2 / (B.e k-B.e j)| ≤ 1/L := by
  have ha := (h.high hk x).1.cost hl
  unfold susceptibility integralCost
  rw [← add_sum_erase _ _ (show k ∈ univ.erase j from mem_erase.mpr ⟨hk.diff,mem_univ _⟩),
    h.eq]
  change |sourceW B x i k / above B (B.e i) k + _ - sourceW B x i k / above B (B.e i) k| ≤ _
  rwa [add_sub_cancel_left]

theorem Cross.mixing (h : Cross B i j) (hk : Second B j k L) (x : I) (hu : 0 ≤ u) :
    let T := hot0 H (B.e i) u
    let ρ := source B x i j
    let d := B.e k-B.e j
    |qPlus B T x i j - density B x j * ρ -
      occ B x j k * source B x i k * Real.exp (-u*d)| ≤ Real.exp (-u*L) := by
  dsimp only
  rw [← (h.timelines x u).1,atTime,← add_sum_erase _ _
    (show k ∈ univ.erase j from mem_erase.mpr ⟨hk.diff,mem_univ _⟩),h.eq]
  change |plusW B x i j k * _ + _ - plusW B x i j k * Real.exp (-u*above B (B.e i) k)| ≤ _
  rw [add_sub_cancel_left]
  exact (h.high hk x).2.tail hu

end DirtyBH.Res
