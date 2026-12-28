module

public import DirtyBH.SlopeBound
public import DirtyBH.Stage
public import DirtyBH.BarrierCut

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {d : I → I → ℕ} {v : I → ℝ} {x y z : I} {D : Finset I}
  {l k p a r m l' k' p' a' w : ℕ} {b : ℝ}

omit [DecidableEq I] in
theorem seed_cost (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hi : Fintype.card I ≤ 2^33) :
    toll t 33 * (Fintype.card I * (4*t) * ((2^140:ℝ)⁻¹*ceilingAt W 33 34)^2) ≤
      dyad 18 := by
  have h : (Fintype.card I:ℝ) ≤ 2^33 := by exact_mod_cast hi
  have hl : (Fintype.card I:ℝ)*(4*t) ≤ toll t 33 := by rw [toll,mul_comm]; gcongr
  have hp : toll t 33 * ((2^140:ℝ)⁻¹*ceilingAt W 33 34) ≤ (2^9:ℝ)⁻¹ := by
    rw [toll,ceilingAt,slit]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 4)) (by positivity)) (by positivity)) ?_
    field_simp
    norm_num
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    (toll_pos ht 33).le).trans ?_
  rw [← mul_assoc,← sq,← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (toll_pos ht _).le (mul_nonneg (by positivity)
    (ceiling_pos hW _ _).le)) hp 2).trans_eq (by norm_num [dyad])

theorem seed (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (hi : Fintype.card I ≤ 2^33) (μ : ℝ) :
    (iid I W).real (lacks d J t μ β 32768 33 18) ≤ dyad 34 := by
  let _ := iid_prob (I := I) hW
  have hw := sparse_grid g
  have h : lacks d J t μ β 32768 33 18 ⊆ excess W μ β J 33 34 ∪ longRoute d J W μ := by
    rintro v ⟨x,y,hxy,hh⟩
    by_contra he
    have hm : v ∉ excess W μ β J 33 34 := fun hx => he (.inl hx)
    have hn : v ∉ longRoute d J W μ := fun hx => he (.inr hx)
    exact hh.not_ge ((mul_le_mul_of_nonneg_left
      (barrier_cut g hw hb hW ht' g.single (ceiling_pos hW _ _) (below hm) hn hxy)
      (toll_pos ht _).le).trans (seed_cost hW ht ht' hi))
  exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    ((add_le_add (excess_prob g hW hb hi μ 34) (route_prob g hw (slope_grid g) hW hi)).trans_eq
      (dyad_half 34)))

end DirtyBH.Barrier
