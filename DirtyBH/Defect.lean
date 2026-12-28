module

public import DirtyBH.Movement

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Mobility

open HC Wire Scale Pressure Optics Neutral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u s : ℝ} {d : I → I → ℕ} {v : I → ℝ}


theorem defect_edge (g : Layout d J t) (hv : ∀ i, |v i| ≤ W) (ht : 0 < t)
    (μ : ℝ) (hu : 0 < u) (hb : u ≤ β) {i j : I} (h : i ≠ j) (he : J i j = t) :
    let H := ham v μ J
    t * (Pressure.rho J β i μ v * (1 - Pressure.rho J β j μ v)) ≤
      (1/u + t) * oneBody H β i j + 8*t*lip W t * u := by
  let H := ham v μ J
  have hn := hu.le.trans hb
  have hd : Optics.link H β 0 i i j j ≤ oneBody H β i j := by
    refine (le_abs_self _).trans ((link_bound v μ g.nn le_rfl hn i i j j).trans ?_)
    rw [sub_zero,equal_time]
    exact mul_le_of_le_one_right (green_range v μ g.nn g.symm hn le_rfl i j).1
      (green_range v μ g.nn g.symm le_rfl hn j i).2
  have hm := (movement_zero g v μ hn h).trans (adjacent_cost g hv μ hu hb i (step_hop j i))
  rw [g.symm,he,exchange_pair _ _ h] at hm
  change t * (oneBody H β i i - paired H β 0 (hop i i) (hop j j)) ≤
    oneBody H β j i / u + _ at hm
  rw [body_symm (ham_symm v μ g.symm) β j i] at hm
  unfold Optics.link at hd
  change t * (green H β β i i * (1 - green H β β j j)) ≤ (1/u + t) * oneBody H β i j + _
  rw [← equal_time,← equal_time,add_mul,one_div,inv_mul_eq_div]
  unfold H at *
  linarith only [hm,mul_le_mul_of_nonneg_left hd ht.le]

def mismatch (W : ℝ) (J : I → I → ℝ) (β μ : ℝ) (x y : I) :=
  ∫ v, Pressure.rho J β x μ v * (1 - Pressure.rho J β y μ v) ∂iid I W

def avgHop (W : ℝ) (J : I → I → ℝ) (β μ : ℝ) (x y : I) :=
  ∫ v, oneBody (ham v μ J) β x y ∂iid I W

theorem mismatch_int (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β) (μ : ℝ) (x y : I) :
    Integrable (fun v => Pressure.rho J β x μ v * (1 - Pressure.rho J β y μ v)) (iid I W) :=
  iid_int hW ((green_ct μ β hJ hb x x).mul (continuous_const.sub (green_ct μ β hJ hb y y)))

theorem mismatch_triangle (g : Layout d J t) (hW : 0 < W) (hb : 0 ≤ β)
    (μ : ℝ) (x y z : I) :
    mismatch W J β μ x z ≤ mismatch W J β μ x y + mismatch W J β μ y z := by
  have hi := mismatch_int hW g.nn hb μ
  rw [mismatch,mismatch,mismatch,← integral_add (hi x y) (hi y z)]
  refine integral_mono (hi x z) ((hi x y).add (hi y z)) fun v => ?_
  let a i := Pressure.rho J β i μ v
  have ha (i) : 0 ≤ a i ∧ a i ≤ 1 := green_range v μ g.nn g.symm hb le_rfl i i
  change a x * (1 - a z) ≤ a x * (1 - a y) + a y * (1 - a z)
  calc
    _ = a x * ((1-a y)*(1-a z)) + (a x*a y)*(1-a z) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (sub_nonneg.mpr (ha y).2) (sub_le_self _ (ha z).1)) (ha x).1)
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (ha y).1 (ha x).2)
        (sub_nonneg.mpr (ha z).2))

omit [DecidableEq I] in
theorem iid_inside (hW : 0 < W) : ∀ᵐ v ∂iid I W, ∀ i, |v i| ≤ W := by
  rw [iid_eq I hW]
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a := fun _ : I => -W) (b := fun _ => W))]
    with v hv
  exact fun i => abs_le.mpr ⟨hv.1 i,hv.2 i⟩

theorem mismatch_edge (g : Layout d J t) (hW : 0 < W) (ht : 0 < t)
    (μ : ℝ) (hu : 0 < u) (hb : u ≤ β) {i j : I} (h : i ≠ j) (he : J i j = t) :
    t * mismatch W J β μ i j ≤
      (1/u + t) * avgHop W J β μ i j + 8*t*lip W t * u := by
  have := iid_prob (I := I) hW
  have hi := (mismatch_int hW g.nn (hu.le.trans hb) μ i j).const_mul t
  have hg : Integrable (fun v => oneBody (ham v μ J) β i j) (iid I W) := by
    simp_rw [equal_time]
    exact iid_int hW (green_ct μ β g.nn (hu.le.trans hb) i j)
  have hh := integral_mono_ae hi ((hg.const_mul (1/u+t)).add (integrable_const (8*t*lip W t*u)))
    ((iid_inside hW).mono fun _ hv => defect_edge g hv ht μ hu hb h he)
  rw [integral_add' (hg.const_mul _) (integrable_const _),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul] at hh
  exact hh


theorem defect_cov (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β) (μ : ℝ) (x y : I) :
    mismatch W J β μ x y + cov W J β β μ x y =
      m W J β x μ * (1 - m W J β y μ) := by
  have := iid_prob (I := I) hW
  let A := m W J β x μ
  let B := m W J β y μ
  let f i := fluct W J β β μ i
  let q (v : I → ℝ) := Pressure.rho J β x μ v * (1 - Pressure.rho J β y μ v)
  have h (v : I → ℝ) : q v + f x v * f y v =
      A*(1-B) + (1-B)*f x v - A*f y v := by
    change Pressure.rho J β x μ v * (1 - Pressure.rho J β y μ v) +
      (Pressure.rho J β x μ v-A)*(Pressure.rho J β y μ v-B) =
      A*(1-B)+(1-B)*(Pressure.rho J β x μ v-A)-A*(Pressure.rho J β y μ v-B)
    ring
  have hf (i : I) : Continuous (f i) := fluct_ct W μ hJ hb le_rfl i
  have hi (i : I) := iid_int hW (hf i)
  have hz (i : I) : ∫ v, f i v ∂iid I W = 0 := fluct_zero hW hJ hb le_rfl μ i
  change (∫ v, q v ∂iid I W) + (∫ v, f x v*f y v ∂iid I W) = A*(1-B)
  have hq : Integrable q (iid I W) := mismatch_int hW hJ hb μ x y
  have hi' : Integrable (fun v => f x v*f y v) (iid I W) := iid_int hW ((hf x).mul (hf y))
  rw [← integral_add hq hi']
  simp only [h]
  have hs : Integrable (fun v => A*(1-B)+(1-B)*f x v) (iid I W) :=
    (integrable_const _).add ((hi x).const_mul _)
  rw [integral_sub hs ((hi y).const_mul A),
    integral_add (integrable_const _) ((hi x).const_mul (1-B)),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul,hz,hz,mul_zero,mul_zero,add_zero,sub_zero]

variable {L n : ℕ}

theorem far_mismatch (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) {x y : Torus L} (hxy : 2*len n ≤ radius x y)
    {N : ℕ} (hl : 4 * len N < L) :
    density W t β μ * (1-density W t β μ) ≤ mismatch W (bond t) β μ x y +
      4 * err n + 6 * Pressure.loss N := by
  have g := torus (L := L) ht.le
  have h := cov_far g hW ht ht' hb le_rfl μ n hxy
  have hm (x : Torus L) : |density W t β μ - m W (bond t) β x μ| ≤ 3 * Pressure.loss N :=
    (abs_sub_le _ (boxM W t β N μ) _).trans ((add_le_add
      ((boxM_bound hW ht ht' hb μ).2 N) ((abs_sub_comm _ _).le.trans
        ((torus_m hW ht ht' hb μ x hl).trans (error_loss N)))).trans_eq (by ring))
  have hd := density_unit hW ht ht' hb μ
  have hi := m_unit hW g.nn g.symm hb x μ
  have hp := product_est (a := density W t β μ) (d := 1 - m W (bond t) β y μ)
    (show |1-density W t β μ| ≤ 1 from abs_le.mpr ⟨by linarith [hd.2],by linarith [hd.1]⟩)
    (show |m W (bond t) β x μ| ≤ 1 by rw [abs_of_nonneg hi.1]; exact hi.2)
  rw [← defect_cov hW g.nn hb μ,sub_sub_sub_cancel_left,abs_sub_comm (m _ _ _ y _)] at hp
  linarith only [hp,h,hm x,hm y]

end DirtyBH.Mobility
