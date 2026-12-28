module

public import DirtyBH.NeutralCost

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}


def slide (I : Type) (z : ℝ) (v : I → ℝ) := v + fun _ => z

omit [DecidableEq I] in
theorem enlarge (hW : 0 < W) {s z : ℝ} (hs : 0 ≤ s)
    (hqs : (Fintype.card I:ℝ) * s ≤ W/2) (hz : z ∈ Set.Icc 0 s)
    {f : (I → ℝ) → ℝ} (hf : Continuous f) (hn : ∀ v, 0 ≤ f v) :
    (∫ v, f v ∂iid I W) ≤ 2 * ∫ v, f (slide I z v) ∂iid I (W+s) := by
  let D := box I (-W) W
  let B := box I (-(W+s)) (W+s)
  let a : I → ℝ := fun _ => z
  have h' : 0 < W+s := by positivity
  have he : D ⊆ (fun v => v+a) '' B := by
    unfold D B HC.box
    rw [Set.image_add_const_Icc]
    exact Set.Icc_subset_Icc (fun _ => show -(W+s)+z ≤ -W by linarith [hz.2])
      (fun _ => show W ≤ W+s+z by linarith [hz.1])
  have h₁ : (∫ v in D, f v) ≤ ∫ v in B, f (slide I z v) := by
    change (∫ v in D, f v) ≤ ∫ v in B, f (v+a)
    rw [← (measurePreserving_add_right volume a).setIntegral_image_emb
      (MeasurableEquiv.addRight a).measurableEmbedding]
    refine integral_mono_measure (Measure.restrict_mono he le_rfl) (ae_of_all _ hn) ?_
    unfold B HC.box
    rw [Set.image_add_const_Icc]
    exact hf.integrableOn_Icc
  have h₂ : (2*(W+s))^Fintype.card I ≤ 2*(2*W)^Fintype.card I := by
    have hx := diff_pow h' hs (by linarith) (Fintype.card I)
    rw [show 2*(W+s) - 2*s = 2*W by ring] at hx
    have hq : (Fintype.card I:ℝ) * (s/(W+s)) ≤ 1/2 := by
      rw [← mul_div_assoc,div_le_iff₀ h']
      linarith
    linarith [mul_le_mul_of_nonneg_right hq
      (by positivity : 0 ≤ (2*(W+s))^Fintype.card I)]
  rw [iid_integral hW,iid_integral h',← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul h₁ h₂ (by positivity)
    (integral_nonneg fun v => hn (slide I z v))).trans_eq (by ring)

theorem slide_swing (v : I → ℝ) (μ β r z : ℝ) (J : I → I → ℝ) :
    swing J μ β r (slide I z v) = swing J (μ-z) β r v := by
  simp only [swing,slide,shift_pot,show μ+r-z = μ-z+r by ring,show μ-r-z = μ-z-r by ring]

theorem slide_tower (v : I → ℝ) (β u z : ℝ) (J : I → I → ℝ) (x : I) :
    tower J β u x (slide I z v) = tower J β u x v := by
  unfold tower
  refine sum_congr rfl fun k _ => ?_
  rw [slide,shift_pot,block_const v (0-z)]

theorem line_telescope (v : I → ℝ) (μ β r : ℝ) (J : I → I → ℝ) (N : ℕ) :
    ∑ n ∈ range N, swing J (μ-2*r*n) β r v =
      mean (ham v (μ+r) J) β - mean (ham v (μ+r-2*r*N) J) β := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,swing,Nat.cast_succ,
      show μ-2*r*n+r = μ+r-2*r*n by ring,
      show μ-2*r*n-r = μ+r-2*r*((n:ℝ)+1) by ring]
    ring

theorem choose_grid (hr : 0 < r) {s : ℝ} (hs : 0 < s) :
    ∃ N : ℕ, s ≤ 2*r*N ∧ ∀ n ∈ range N, 2*r*n ∈ Set.Icc 0 s := by
  let N := ⌊s/(2*r)⌋₊
  refine ⟨N+1,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one,mul_comm,← div_le_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  intro n hn
  have hl : n ≤ N := Nat.le_of_lt_succ (mem_range.mp hn)
  refine ⟨by positivity,?_⟩
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact (Nat.cast_le.mpr hl).trans (Nat.floor_le (by positivity))


def opportunities (J : I → I → ℝ) (μ β u r : ℝ) (x : I) (v : I → ℝ) :=
  swing J μ β r v * tower J β u x v

theorem grid_cost (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 ≤ β) (u : ℝ) (_hr : 0 ≤ r) (x : I) (N : ℕ) (v : I → ℝ) :
    (∑ n ∈ range N, opportunities J μ β u r x (slide I (2*r*n) v)) ≤
      (Fintype.card I:ℝ) * tower J β u x v := by
  simp only [opportunities,slide_swing,slide_tower,← Finset.sum_mul,line_telescope]
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr
    ((mean_range v _ hJ hb).2.trans (le_add_of_nonneg_right (mean_range v _ hJ hb).1)))
    (tower_nn hJ hs hb _ _ _)

theorem grid_total (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 < β) (u : ℝ) (hr : 0 < r) (x : I) (hW : 0 < W) {s : ℝ}
    (hs' : 0 < s) (hqs : (Fintype.card I:ℝ) * s ≤ W/2) :
    (∫ v, opportunities J μ β u r x v ∂iid I W) * s ≤
      4*r*Fintype.card I * (∫ v, tower J β u x v ∂iid I (W+s)) := by
  obtain ⟨N,hN,hg⟩ := choose_grid hr hs'
  let G := opportunities J μ β u r x
  have hg₀ : Continuous G := (swing_ct _ _ hJ hb.le).mul (tower_ct hJ hb.le x u)
  have hn (v) : 0 ≤ G v := mul_nonneg (swing_nn _ hJ hb.le hr.le v) (tower_nn hJ hs hb.le x u v)
  let a := fun n : ℕ => 2*r*n
  have hp : 0 < W+s := by positivity
  have hI (n : ℕ) : Integrable (fun v => G (slide I (a n) v)) (iid I (W+s)) :=
    iid_int hp (hg₀.comp (continuous_id.add continuous_const))

  have hv := sum_le_sum (s := range N) fun n hn' =>
    enlarge hW hs'.le hqs (hg n hn') hg₀ hn
  rw [sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,
    ← integral_finsetSum _ (fun n _ => hI n)] at hv
  have hc := integral_mono (integrable_finsetSum (range N) (fun n _ => hI n))
    ((iid_int hp (tower_ct hJ hb.le x u)).const_mul (Fintype.card I:ℝ))
    (fun v => grid_cost μ hJ hs hb.le u hr.le x N v)
  rw [integral_const_mul] at hc
  have hz := mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hc
    (by norm_num : (0:ℝ) ≤ 2))) (by positivity : 0 ≤ 2*r)
  exact (mul_le_mul_of_nonneg_left hN (integral_nonneg hn (μ := iid I W))).trans
    ((by ring : _ = 2*r*(N * ∫ v, G v ∂iid I W)).le.trans (hz.trans_eq (by ring)))


theorem mean_cost (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 < β) (hu : 0 < u) (hb' : u ≤ β/2) (hr : 0 < r) (x : I) (hW : 0 < W) :
    (∫ v, opportunities J μ β u r x v ∂iid I W) ≤
      4 * ((Fintype.card I:ℝ)+1)^3 * (r/u) / W^2 := by
  let q := (Fintype.card I:ℝ)+1
  let s := W / (2*q)
  have hq : 0 < q := by unfold q; positivity
  have hs' : 0 < s := by unfold s; positivity
  have hc : (Fintype.card I:ℝ) ≤ q := le_add_of_nonneg_right zero_le_one
  have he : (Fintype.card I:ℝ) * s ≤ W/2 :=
    (mul_le_mul_of_nonneg_right hc hs'.le).trans_eq (by unfold s; field_simp)
  have h := grid_total μ hJ hs hb u hr x hW hs' he
  have hm := tower_le hJ hs hb hu hb' x (by positivity : 0 < W+s)
  have ht : (∫ v, tower J β u x v ∂iid I (W+s)) ≤ q * (1/u/(2*W)) :=
    hm.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) hq.le)
  apply le_of_mul_le_mul_right _ hs'
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4*r)) ht
    (integral_nonneg (tower_nn hJ hs hb.le _ _)) (by positivity)).trans_eq ?_)
  change _ = 4 * q^3 * (r/u) / W^2 * s
  unfold s
  field_simp

end DirtyBH.Neutral
