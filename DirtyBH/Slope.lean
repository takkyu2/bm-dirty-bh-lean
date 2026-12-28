module

public import DirtyBH.Series

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



theorem cold_atom (v : I → ℝ) (μ : ℝ) (i : I) :
    (μ < v i → cold 0 i μ v = 0) ∧ (v i < μ → cold 0 i μ v = 1) := by
  have h : Tendsto (fun β => atom v μ β i β) atTop (𝓝 (cold 0 i μ v)) :=
    cold_limit (J := 0) (fun _ _ => rfl) i μ v
  have h₀ : Tendsto (fun β => atom v μ β i 0) atTop (𝓝 (1 - cold 0 i μ v)) := by
    refine (h.const_sub 1).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with β hb
    linarith [atom_ends v μ hb i]
  have he (a : ℝ) (ha : a < 0) :
      Tendsto (fun β => Real.exp (a*β)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  constructor
  · intro hi
    have hj := ((he _ (sub_neg.mpr hi)).mul h₀)
    rw [zero_mul] at hj
    exact tendsto_nhds_unique h (hj.congr fun β => (atomic_formula v μ β β i).symm)
  · intro hi
    have hj := ((he _ (sub_neg.mpr hi)).mul h)
    rw [zero_mul] at hj
    have h' : 1 - cold 0 i μ v = 0 :=
      tendsto_nhds_unique h₀ (hj.congr fun β => by
        simpa only [sub_zero,Pi.mul_apply] using (atom_reverse v μ β 0 i).symm)
    linarith

theorem base_root (x : Patch 0) : x = root 0 := by
  have h := (frame_mem x.val).mp x.2
  change max x.val.1.natAbs x.val.2.natAbs < 1 at h
  apply Subtype.ext
  change x.val = (0:Site)
  ext <;> simp <;> omega

theorem base_deriv (hW : 0 < W) (t : ℝ) (hm : |μ| ≤ W/2) :
    boxD W t 0 μ = 1/(2*W) := by
  let _ := iid_prob (I := Patch 0) hW
  have he : localJ t 0 = 0 := by
    ext i j
    rw [base_root i,base_root j]
    exact patch_loop t 0 _
  let x := root 0
  have h₁ (v : Patch 0 → ℝ) : cold 0 x μ (lock x (-W) v) = 1 :=
    (cold_atom _ μ x).2 (by simp only [lock,Function.update_self]; linarith [(abs_le.mp hm).1])
  have h₂ (v : Patch 0 → ℝ) : cold 0 x μ (lock x W v) = 0 :=
    (cold_atom _ μ x).1 (by simp only [lock,Function.update_self]; linarith [(abs_le.mp hm).2])
  have hs : (univ : Finset (Patch 0)) = {x} := by
    ext i; simp [show i = x from base_root i]
  rw [boxD,cdm,he,hs,sum_singleton]
  change (cpm W x (-W) 0 x μ - cpm W x W 0 x μ)/(2*W) = _
  simp [cpm,h₁,h₂]


def density (W t β μ : ℝ) := limUnder atTop fun n => boxM W t β n μ
def filling (W t μ : ℝ) := limUnder atTop fun n => boxC W t n μ
def kappa (W t μ : ℝ) := limUnder atTop fun n => boxD W t n μ

theorem boxM_bound (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 ≤ β) (μ : ℝ) :
    Tendsto (fun n => boxM W t β n μ) atTop (𝓝 (density W t β μ)) ∧
    ∀ n, |density W t β μ - boxM W t β n μ| ≤ 2 * loss n := by
  simpa only [density,mul_one] using series (f := fun n => boxM W t β n μ) zero_le_one
    (fun n => by rw [mul_one]; exact boxM_step hW ht ht' hb μ n)

theorem boxC_bound (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) :
    Tendsto (fun n => boxC W t n μ) atTop (𝓝 (filling W t μ)) ∧
    ∀ n, |filling W t μ - boxC W t n μ| ≤ 2 * loss n := by
  simpa only [filling,mul_one] using series (f := fun n => boxC W t n μ) zero_le_one
    (fun n => by rw [mul_one]; exact boxC_step hW ht ht' μ n)

theorem density_cooling (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) :
    Tendsto (fun β => density W t β μ) atTop (𝓝 (filling W t μ)) := by
  refine approx_tendsto (g := fun n β => boxM W t β n μ) ?_ (fun n =>
    m_limit hW (patch_g ht n).nn (patch_g ht n).symm (root n) μ) (boxC_bound hW ht ht' μ).1
  intro n
  filter_upwards [eventually_ge_atTop 0] with β hb
  exact (boxM_bound hW ht ht' hb μ).2 n

theorem filling_deriv (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hm : |μ| < W/2) : HasDerivAt (filling W t) (kappa W t μ) μ := by
  have hd : TendstoUniformlyOn (boxD W t) (kappa W t) atTop (center W) :=
    series_uniform (by have := scaleUp_pos; positivity : 0 ≤ scaleUp⁻¹ * W⁻¹) (fun n _ h => boxD_step hW ht ht' (le_of_lt h) n)
  exact hasDerivAt_of_tendstoUniformlyOn (f := boxC W t) (center_open W) hd
    (Eventually.of_forall fun n _ h =>
      cm_deriv (patch_g ht n) hW ht' (patch_loop _ _) _ h)
    (fun u _ => (boxC_bound hW ht (wider hW ht') u).1) hm

theorem kappa_bound (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hm : |μ| ≤ W/2) :
    |kappa W t μ - 1/(2*W)| ≤ 1/(2048*W) := by
  have h := (series (f := fun n => boxD W t n μ) (by have := scaleUp_pos; positivity : 0 ≤ scaleUp⁻¹ * W⁻¹)
    (boxD_step hW ht ht' hm)).2 0
  rw [base_deriv hW t hm] at h
  exact h.trans_eq (by rw [loss,fineLoss]; have := scaleUp_pos; field_simp; ring)

theorem kappa_pos (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hm : |μ| ≤ W/2) : 0 < kappa W t μ := by
  have h := (abs_le.mp (kappa_bound hW ht ht' hm)).1
  have hi : 1/(2048*W) < 1/(2*W) := by
    gcongr; norm_num
  linarith

theorem density_cont (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 ≤ β) :
    Continuous (density W t β) := by
  have hu : TendstoUniformlyOn (boxM W t β) (density W t β) atTop Set.univ :=
    series_uniform zero_le_one (fun n u _ => by rw [mul_one]; exact boxM_step hW ht ht' hb u n)
  rw [← continuousOn_univ]
  apply hu.continuousOn
  apply Eventually.frequently
  refine Eventually.of_forall fun n => Continuous.continuousOn ?_
  exact continuous_iff_continuousAt.mpr fun u =>
    (m_deriv hW (patch_g ht n).nn hb (root n) u).continuousAt



theorem avg_unit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Integrable f P) (h : ∀ v, f v ∈ Set.Icc (0:ℝ) 1) :
    (∫ v, f v ∂P) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun v => (h v).1),?_⟩
  exact (integral_mono hf (integrable_const 1) (fun v => (h v).2)).trans_eq (by simp)

theorem m_unit (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 ≤ β) (x : I) (μ : ℝ) : m W J β x μ ∈ Set.Icc (0:ℝ) 1 := by
  let _ := iid_prob (I := I) hW
  exact avg_unit (iid_int hW (green_ct μ β hJ hb x x)) fun v =>
    green_range v μ hJ hs hb le_rfl x x

theorem density_unit (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) : density W t β μ ∈ Set.Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (boxM_bound hW ht ht' hb μ).1
    (Eventually.of_forall fun n => m_unit hW (patch_g ht n).nn (patch_g ht n).symm hb (root n) μ)

theorem dm_bound (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 ≤ β) (x : I) (μ : ℝ) : ‖dm W J β x μ‖ ≤ (Fintype.card I:ℝ)/(2*W) := by
  let _ := iid_prob (I := I) hW
  have hu (i : I) (p : ℝ) : pm W i p J β x μ ∈ Set.Icc (0:ℝ) 1 :=
    avg_unit (iid_int hW ((green_ct μ β hJ hb x x).comp (lock_ct i p))) fun v =>
      green_range (lock i p v) μ hJ hs hb le_rfl x x
  rw [Real.norm_eq_abs,dm]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _ : I, 1/(2*W)) ?_ ?_)
  · refine sum_le_sum fun i _ => ?_
    change |(pm W i (-W) J β x μ - pm W i W J β x μ)/(2*W)| ≤ _
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*W)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]
    constructor <;> linarith [(hu i W).1,(hu i W).2,(hu i (-W)).1,(hu i (-W)).2]
  · rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]

theorem cm_cont (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i) (x : I) :
    Continuous (cm W J x) := by
  let C : NNReal := ⟨(Fintype.card I:ℝ)/(2*W),by positivity⟩
  suffices LipschitzWith C (cm W J x) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm,dist_eq_norm]
  apply le_of_tendsto ((m_limit hW hJ hs x a).sub (m_limit hW hJ hs x b)).norm
  filter_upwards [eventually_ge_atTop 0] with β hb
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (m_deriv hW hJ hb x u).hasDerivWithinAt)
    (fun u _ => dm_bound hW hJ hs hb x u) (Set.mem_univ b) (Set.mem_univ a)

theorem filling_cont (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) :
    Continuous (filling W t) := by
  have hu : TendstoUniformlyOn (boxC W t) (filling W t) atTop Set.univ :=
    series_uniform zero_le_one (fun n u _ => by rw [mul_one]; exact boxC_step hW ht ht' u n)
  rw [← continuousOn_univ]
  apply hu.continuousOn
  apply Eventually.frequently
  exact Eventually.of_forall fun n =>
    (cm_cont hW (patch_g ht n).nn (patch_g ht n).symm (root n)).continuousOn

end DirtyBH.Pressure
