module

public import DirtyBH.Translate

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}


def smallCost (q W u r : ℝ) :=
  3*(r/u) + (r/u) + 2*Real.exp (-(u*r)) + 4*q^2*(r/u/W) +
    8*(q+1)^3*(r/u)/W^2

theorem average_bound (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 < β) (hu : 0 < u) (hb' : u ≤ β/2) (hr : 0 < r)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (heq : (Fintype.card I:ℝ)*ε ≤ 1/8)
    (hη : 0 < η) (hη' : η ≤ W) (ha : 1 ≤ β*η) (heβ : 8 ≤ ε * (β*η)) (x : I) (hW : 0 < W) :
    (∫ v, neutral (ham v μ J) β u x ∂iid I W) ≤
      (3*ε + u/β + 2*Real.exp (-(u*r))) + 4*(Fintype.card I:ℝ)^2*(η/W) +
      8*((Fintype.card I:ℝ)+1)^3*(r/u)/W^2 := by
  let _ := iid_prob (I := I) hW
  have hf : Continuous (fun v => neutral (ham v μ J) β u x) :=
    Optics.sensor_ct μ u hJ hb.le false x x x x
  have hg := (iid_int hW (swing_ct μ η hJ hb.le)).add
    (iid_int hW (swing_ct (μ+r) η hJ hb.le))
  have hc : Integrable (opportunities J μ β u r x) (iid I W) :=
    iid_int hW ((swing_ct _ _ hJ hb.le).mul (tower_ct hJ hb.le _ _))
  have hi := (integrable_const (3*ε + u/β + 2*Real.exp (-(u*r)))).add (hg.const_mul 2)
  refine (integral_mono (iid_int hW hf) (hi.add (hc.const_mul 2))
    (fun v => band_cost v μ hJ hs hb hu.le hb' hr.le he he' heq hη ha heβ x)).trans ?_
  rw [integral_add' hi (hc.const_mul _),integral_add' (integrable_const _) (hg.const_mul _),
    integral_const_mul,integral_const_mul,integral_add' (iid_int hW (swing_ct μ η hJ hb.le))
      (iid_int hW (swing_ct (μ+r) η hJ hb.le)),integral_const,probReal_univ,one_smul]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · exact (mul_le_mul_of_nonneg_left (add_le_add (swing_expect μ hJ hb.le hW hη.le hη')
      (swing_expect (μ+r) hJ hb.le hW hη.le hη')) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left (mean_cost μ hJ hs hb hu hb' hr x hW)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)


theorem small_bound (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hu : 0 < u) (hr : 0 < r) (he : r/u ≤ W) (hW : 0 < W) :
    ∀ᶠ β in atTop, ∀ x : I, (∫ v, neutral (ham v μ J) β u x ∂iid I W) ≤
      smallCost (Fintype.card I) W u r := by
  let y := r/u
  have hy : 0 < y := div_pos hr hu
  let e := min y (1/(8*((Fintype.card I:ℝ)+1)))
  have he₁ : 0 < e := by unfold e; positivity
  have he₂ : e * (8*((Fintype.card I:ℝ)+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ht : Tendsto (fun β : ℝ => β*y) atTop atTop := tendsto_id.atTop_mul_const hy
  filter_upwards [eventually_ge_atTop (2*u),ht.eventually (eventually_ge_atTop 1),
    (Tendsto.const_mul_atTop he₁ ht).eventually (eventually_ge_atTop 8),
    eventually_ge_atTop (u/y)] with β hb ha hb' hd
  intro x
  have hβ : 0 < β := by linarith
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) he₁.le
  have he₃ : e ≤ 1/2 := by linarith
  have he₄ : (Fintype.card I:ℝ) * e ≤ 1/8 := by linarith
  refine (average_bound μ hJ hs hβ hu (by linarith) hr he₁.le he₃ he₄ hy he ha hb' x hW).trans ?_
  have hf : u/β ≤ y := (div_le_iff₀ hβ).mpr (((div_le_iff₀ hy).mp hd).trans_eq (mul_comm _ _))
  unfold smallCost
  have hg : e ≤ r/u := min_le_left _ _
  unfold y at *
  linarith only [hg,hf]

end DirtyBH.Neutral
