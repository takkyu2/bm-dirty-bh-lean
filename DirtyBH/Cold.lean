module

public import DirtyBH.Compare

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}


theorem decompose (h : H.IsSymm) :
    ∃ (U : (Mat I)ˣ) (e : Conf I → ℝ), ↑U⁻¹ = (U.val)ᵀ ∧
      H = ↑U * diagonal e * ↑U⁻¹ := by
  have h' := Matrix.isHermitian_iff_isSymm.mpr h
  let V := h'.eigenvectorUnitary
  let U : (Mat I)ˣ := ⟨V.val,star V.val,V.property.2,V.property.1⟩
  refine ⟨U,(RCLike.ofReal ∘ h'.eigenvalues),?_,?_⟩
  · change star V.val = V.valᵀ
    simp [Matrix.star_eq_conjTranspose]
  · have hx := h'.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hx
    exact hx

theorem heat_form {U : (Mat I)ˣ} {e : Conf I → ℝ}
    (h : H = ↑U * diagonal e * ↑U⁻¹) (β : ℝ) :
    heat H β = ↑U * diagonal (fun i => Real.exp (-β*e i)) * ↑U⁻¹ := by
  rw [heat,h,← smul_mul_assoc,← mul_smul_comm,← diagonal_smul,Matrix.exp_units_conj,exp_diag]
  rfl

theorem trace_form {U : (Mat I)ˣ} {e : Conf I → ℝ}
    (h : H = ↑U * diagonal e * ↑U⁻¹) (β : ℝ) (A : Mat I) :
    trace (heat H β * A) = ∑ i, Real.exp (-β*e i) * (↑U⁻¹ * A * (U:Mat I)) i i := by
  rw [heat_form h,mul_assoc,mul_assoc,trace_mul_comm (U:Mat I),mul_assoc]
  simp only [trace,diag_apply,diagonal_mul]

theorem part_form {U : (Mat I)ˣ} {e : Conf I → ℝ}
    (h : H = ↑U * diagonal e * ↑U⁻¹) (β : ℝ) :
    part H β = ∑ i, Real.exp (-β*e i) := by
  simpa [part] using trace_form h β 1

theorem cooled_ratio {α : Type} [Fintype α] [Nonempty α] (e a : α → ℝ) :
    ∃ c, Tendsto (fun β : ℝ => (∑ i, Real.exp (-β*e i) * a i) /
      ∑ i, Real.exp (-β*e i)) atTop (𝓝 c) := by
  obtain ⟨j,hj,hm⟩ := exists_min_image univ e univ_nonempty
  let b := fun i => if e j = e i then (1:ℝ) else 0
  have h (i : α) : Tendsto (fun β : ℝ => Real.exp (β * (e j - e i))) atTop (𝓝 (b i)) := by
    rcases (hm i (mem_univ i)).eq_or_lt with he|he
    · simp [b,he]
    · simp only [b,he.ne,↓reduceIte]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr he))
  have hp : 0 < ∑ i, b i :=
    sum_pos' (fun i _ => by unfold b; split <;> norm_num) ⟨j,hj,by simp [b]⟩
  have h₁ := tendsto_finsetSum univ fun i _ => (h i).mul (tendsto_const_nhds (x := a i))
  have h₂ := tendsto_finsetSum univ fun i _ => h i
  refine ⟨_,(h₁.div h₂ hp.ne').congr' (Eventually.of_forall fun β => ?_)⟩
  have hi (i : α) : Real.exp (β * (e j - e i)) =
      Real.exp (β*e j) * Real.exp (-β*e i) := by rw [← Real.exp_add]; congr 1; ring
  simp only [Pi.div_apply,hi,mul_assoc,← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

def ground (H A : Mat I) := limUnder atTop fun β => trace (heat H β * A) / part H β

theorem cooling (h : H.IsSymm) (A : Mat I) :
    Tendsto (fun β => trace (heat H β * A) / part H β) atTop (𝓝 (ground H A)) := by
  obtain ⟨U,e,_,he⟩ := decompose h
  unfold ground
  simp only [trace_form he,part_form he]
  obtain ⟨c,hc⟩ := cooled_ratio e fun i => (↑U⁻¹ * A * (U:Mat I)) i i
  rw [hc.limUnder_eq]
  exact hc


def cold (J : I → I → ℝ) (x : I) (μ : ℝ) (v : I → ℝ) :=
  ground (ham v μ J) (hop x x)

def cm (W : ℝ) (J : I → I → ℝ) (x : I) (μ : ℝ) :=
  ∫ v, cold J x μ v ∂iid I W

def cpm (W : ℝ) (i : I) (p : ℝ) (J : I → I → ℝ) (x : I) (μ : ℝ) :=
  ∫ v, cold J x μ (lock i p v) ∂iid I W

def cdm (W : ℝ) (J : I → I → ℝ) (x : I) (μ : ℝ) :=
  ∑ i, (cpm W i (-W) J x μ - cpm W i W J x μ) / (2*W)

theorem cold_limit (hs : ∀ i j, J i j = J j i) (x : I) (μ : ℝ) (v : I → ℝ) :
    Tendsto (fun β => rho J β x μ v) atTop (𝓝 (cold J x μ v)) := by
  simp only [rho,← equal_time]
  exact cooling (ham_symm v μ hs) (hop x x)

theorem cold_integral (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (x : I) (μ : ℝ) {f : (I → ℝ) → I → ℝ} (hf : Continuous f) :
    Tendsto (fun β => ∫ v, rho J β x μ (f v) ∂iid I W) atTop
      (𝓝 (∫ v, cold J x μ (f v) ∂iid I W)) := by
  let _ := iid_prob (I := I) hW
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
    (integrable_const _) (ae_of_all _ fun v => cold_limit hs x μ (f v))
  · filter_upwards [eventually_ge_atTop 0] with β hb
    exact ((green_ct μ β hJ hb x x).comp hf).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with β hb
    refine ae_of_all _ fun v => ?_
    have h := green_range (f v) μ hJ hs hb le_rfl x x
    rw [rho,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2

theorem m_limit (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (x : I) (μ : ℝ) :
    Tendsto (fun β => m W J β x μ) atTop (𝓝 (cm W J x μ)) :=
  cold_integral hW hJ hs x μ continuous_id

theorem pm_limit (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (i : I) (p : ℝ) (x : I) (μ : ℝ) :
    Tendsto (fun β => pm W i p J β x μ) atTop (𝓝 (cpm W i p J x μ)) :=
  cold_integral hW hJ hs x μ (lock_ct i p)

theorem dm_limit (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (x : I) (μ : ℝ) :
    Tendsto (fun β => dm W J β x μ) atTop (𝓝 (cdm W J x μ)) :=
  tendsto_finsetSum univ fun i _ =>
    ((pm_limit hW hJ hs i (-W) x μ).sub (pm_limit hW hJ hs i W x μ)).div_const (2*W)

end DirtyBH.Pressure
