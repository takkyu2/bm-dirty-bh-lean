module

public import DirtyBH.BulkSource

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Charge

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {u h ε : ℝ} {L n : ℕ}

theorem avg_total (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 ≤ β) (μ : ℝ) :
    (∫ v, mean (ham v μ J) β ∂iid I W) = ∑ i, m W J β i μ := by
  simp_rw [← sum_rho]
  exact integral_finsetSum _ fun i _ => iid_int hW (green_ct μ β hJ hb i i)

theorem compare_total (hW : 0 < W) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hb : u ≤ β)
    (hh : 0 ≤ h) (he : 0 < ε) (he' : ε ≤ 1/2)
    (heq : (Fintype.card I:ℝ)^2 * ε ≤ 1/16) (b : Bool)
    (hη : 0 ≤ η) (hw : η ≤ W) (ha : 1 ≤ β*η) (hc : 8 ≤ ε*(β*η))
    (hq : (Fintype.card I:ℝ)^2 * (η/W) ≤ ε) :
    let q := (Fintype.card I:ℝ)
    ε^2 * |(∑ i, m W J β i (μ+sign b*h)) - ∑ i, m W J β i μ| ≤
      4*q*ε^3 + q*Real.exp (u*h) * ∑ i, integralG W J β (time β u b) i μ := by
  let _ := iid_prob (I := I) hW
  let q := (Fintype.card I:ℝ)
  let M := fun a v => mean (ham v a J) β
  let F := fun i => siteG J β (time β u b) i μ
  have hβ := hu.trans hb
  have hM (a) : Integrable (M a) (iid I W) := iid_int hW (mean_ct a hJ hβ)
  have hF (x) : Integrable (F x) (iid I W) := iid_int hW (green_ct μ _ hJ hβ x x)
  have hi : Integrable (fun v => ∑ i, F i v) (iid I W) := integrable_finsetSum _ fun i _ => hF i
  have hg := iid_int hW (swing_ct μ η hJ hβ)
  dsimp only
  rw [← avg_total hW hJ hβ,← avg_total hW hJ hβ,
    ← integral_sub (hM _) (hM _),← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (sq_nonneg ε)).trans ?_
  rw [← integral_const_mul]
  have h₁ := integrable_const (μ := iid I W) (2*q*ε^3)
  have h₂ := hg.const_mul (2*q*ε^2)
  have h₃ := hi.const_mul (q*Real.exp (u*h))
  refine (integral_mono (((hM (μ+sign b*h)).sub (hM μ)).norm.const_mul (ε^2))
    ((h₁.add h₂).add h₃) ?_).trans ?_
  · intro v
    have hx := cross_test v μ hJ hs hu hb hh he he' heq b hη ha hc
    simp only [obs_green] at hx
    exact hx
  · rw [integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const,probReal_univ,
      one_smul,integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _ => hF i)]
    apply add_le_add _ le_rfl
    have hi := (swing_expect μ hJ hβ hW hη hw).trans hq
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi
      (by unfold q; positivity : 0 ≤ 2*q*ε^2))).trans_eq (by unfold q; ring)

theorem thermal_compare (hW : 0 < W) (μ : ℝ) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ u) (hb : u ≤ β) (hh : 0 ≤ h) (he : 0 < ε) (he' : ε ≤ 1/2)
    (b : Bool) (hl : 4*len n < L)
    (heq : ((L:ℝ)^2)^2 * ε ≤ 1/16)
    (hη : 0 ≤ η) (hw : η ≤ W) (ha : 1 ≤ β*η) (hc : 8 ≤ ε*(β*η))
    (hq : ((L:ℝ)^2)^2 * (η/W) ≤ ε) :
    ε^2 * (|density W t β (μ+sign b*h) - density W t β μ| - 4*err n) ≤
      4*ε^3 + (L:ℝ)^2*Real.exp (u*h) * (bulkG W t β (time β u b) μ + 2*err n) := by
  have g := torus (L := L) ht.le
  have hp : 0 < (L:ℝ)^2 := by
    have hL : 0 < L := by omega
    positivity
  have hm (a) := abs_le.mp (volume_mean hW ht ht' (hu.trans hb) a hl)
  have htime := time_range hu hb b
  have hG := (abs_le.mp (volume_diff hW ht ht' htime.1 htime.2 μ hl)).2
  let ν := μ+sign b*h
  have had : |density W t β ν - density W t β μ| - 4*err n ≤
      |Mavg W t β ν L - Mavg W t β μ L| := by
    have hk := abs_le.mp (le_refl |Mavg W t β ν L - Mavg W t β μ L|)
    rw [sub_le_iff_le_add,abs_le]; constructor <;> linarith [hm ν,hm μ]
  refine (mul_le_mul_of_nonneg_left had (sq_nonneg ε)).trans (le_trans ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp hG)
      (by positivity : 0 ≤ (L:ℝ)^2*Real.exp (u*h)))))
  have hcard : (Fintype.card (Torus L):ℝ) = (L:ℝ)^2 := by simp [Torus,sq]
  have hj := compare_total hW μ g.nn g.symm hu hb hh he he' (by rwa [hcard]) b hη hw ha hc
    (by rwa [hcard])
  dsimp only at hj
  rw [hcard] at hj
  unfold Mavg meanG
  rw [← sub_div,abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp,add_mul,
    mul_assoc _ (_ / _) _,div_mul_cancel₀ _ hp.ne']
  exact hj.trans_eq (by ring)


theorem cold_compare (hW : 0 < W) (μ : ℝ) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ u) (hh : 0 ≤ h) (he : 0 < ε) (he' : ε ≤ 1/2)
    (b : Bool) (hl : 4*len n < L) (heq : ((L:ℝ)^2)^2 * ε ≤ 1/16) :
    |filling W t (μ+sign b*h) - filling W t μ| ≤ 4*err n + 4*ε +
      ((L:ℝ)^2/ε^2)*Real.exp (u*h) * (source W t μ b u + 2*err n) := by
  let q := (L:ℝ)^2
  have hl' : 0 < L := by omega
  have hp : 1 ≤ q^2 := one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hl' : 1 ≤ (L:ℝ)))
  let η := W * ε / q^2
  have hη : 0 < η := by unfold η q; positivity
  have hw : η ≤ W := (div_le_self (by positivity) hp).trans
    (mul_le_of_le_one_right hW.le (by linarith))
  have hq : q^2 * (η/W) ≤ ε := by
    unfold η q
    apply le_of_eq
    field_simp
  let ν := μ + sign b*h
  have hlim := ((density_cooling hW ht ht' ν).sub (density_cooling hW ht ht' μ)).abs
  have hlim' := source_limit hW ht ht' μ hu b
  have hc : ε^2 * (|filling W t ν - filling W t μ| - 4 * err n) ≤
      4*ε^3 + q * Real.exp (u*h) * (source W t μ b u + 2 * err n) := by
    refine le_of_tendsto_of_tendsto ((hlim.sub_const _).const_mul _)
      (((hlim'.add_const _).const_mul _).const_add _) ?_
    have hβ : Tendsto (fun β : ℝ => β*η) atTop atTop := tendsto_id.atTop_mul_const hη
    filter_upwards [eventually_ge_atTop u,hβ.eventually (eventually_ge_atTop 1),
      (hβ.const_mul_atTop he).eventually (eventually_ge_atTop 8)] with β hb ha hz
    exact thermal_compare hW μ ht ht' hu hb hh he he' b hl heq hη.le hw ha hz hq
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos he)
  rw [mul_add,← mul_assoc (ε^2) _ (source W t μ b u + 2*err n),← mul_assoc (ε^2) _ (Real.exp _),
    mul_div_cancel₀ _ (by positivity : ε^2 ≠ 0)]
  unfold q ν at hc
  linarith

end DirtyBH.Charge
