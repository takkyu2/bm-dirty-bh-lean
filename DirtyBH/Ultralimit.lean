module

public import DirtyBH.Laplace

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Spectral

open scoped NNReal

open OnePoint

variable {α : Type} {b u E : ℝ} {A : Measure ℝ}

def weight (b E : ℝ) := 1 + kernel b E

theorem weight_ct (b : ℝ) : Continuous (weight b) := continuous_const.add (ker_ct b)
theorem weight_ge (b E : ℝ) : 1 ≤ weight b E := le_add_of_nonneg_right (Real.exp_pos _).le
theorem weight_pos (b E : ℝ) : 0 < weight b E := zero_lt_one.trans_le (weight_ge b E)

theorem exp_range (hu : 0 ≤ u) (hb : u ≤ b) (E : ℝ) : kernel u E ≤ weight b E := by
  rcases le_total 0 E with h|h
  · exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((ker_le h hu).trans (weight_ge b E)))
  · exact le_add_of_nonneg_of_le zero_le_one (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr h)))

theorem exp_int (hA : Integrable (weight b) A) (hu : 0 ≤ u) (hb : u ≤ b) :
    Integrable (kernel u) A := by
  refine hA.mono' (ker_ct u).aestronglyMeasurable (ae_of_all _ fun E => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (by exact Real.exp_pos _ : 0 < kernel u E)]
  exact exp_range hu hb E

theorem finite_weight (hA : Integrable (weight b) A) : IsFiniteMeasure A := by
  have hi : Integrable (fun _ => (1:ℝ)) A :=
    hA.mono' aestronglyMeasurable_const (ae_of_all _ fun E => by
      rw [norm_one]; exact weight_ge b E)
  exact (integrable_const_iff.mp hi).resolve_left one_ne_zero

theorem ultra_tends (g : Ultrafilter α) (f : α → ℝ) (M : ℝ)
    (h : ∀ᶠ i in (g : Filter α), |f i| ≤ M) :
    Tendsto f (g : Filter α) (𝓝 (limUnder (g : Filter α) f)) := by
  have hh : Set.Icc (-M) M ∈ g.map f := Ultrafilter.mem_map.mpr
    (show ∀ᶠ i in (g : Filter α), f i ∈ Set.Icc (-M) M from h.mono fun i hi => abs_le.mp hi)
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (g.map f) hh
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x,hx⟩

abbrev Arena := OnePoint ℝ

local instance : MeasurableSpace Arena := borel Arena
local instance : BorelSpace Arena := ⟨rfl⟩

def takeTest (b : ℝ) (A : Measure ℝ) (f : C(Arena,ℝ)) :=
  ∫ E, weight b E * f (↑E) ∂A

theorem test_int (h : Integrable (weight b) A) (f : C(Arena,ℝ)) :
    Integrable (fun E : ℝ => weight b E * f (↑E)) A := by
  refine (h.mul_const ‖f‖).mono'
    ((weight_ct b).mul (f.continuous.comp continuous_coe)).aestronglyMeasurable ?_
  exact ae_of_all _ fun E => by
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (weight_pos b E)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (weight_pos _ _).le

theorem test_le (h : Integrable (weight b) A) (f : C(Arena,ℝ)) :
    |takeTest b A f| ≤ (∫ E, weight b E ∂A) * ‖f‖ := by
  rw [takeTest,← Real.norm_eq_abs,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (test_int h f).norm
    (h.mul_const _) fun E => ?_)
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (weight_pos b E)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (weight_pos _ _).le

theorem compact_extract (g : Ultrafilter α) (a : α → Measure ℝ) (M : ℝ)
    (h : ∀ᶠ i in (g : Filter α), Integrable (weight b) (a i) ∧ (∫ E, weight b E ∂a i) ≤ M) :
    ∃ B : Measure Arena, IsFiniteMeasure B ∧ ∀ f : C(Arena,ℝ),
      Tendsto (fun i => takeTest b (a i) f) (g : Filter α) (𝓝 (∫ x, f x ∂B)) := by
  let P (f : C(Arena,ℝ)) := limUnder (g : Filter α) fun i => takeTest b (a i) f
  have hp (f : C(Arena,ℝ)) : Tendsto (fun i => takeTest b (a i) f) (g : Filter α) (𝓝 (P f)) := by
    apply ultra_tends g _ (M * ‖f‖)
    filter_upwards [h] with i hi
    exact (test_le hi.1 f).trans (mul_le_mul_of_nonneg_right hi.2 (norm_nonneg _))
  let S : C(Arena,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := P
      map_add' := by
        intro f k
        apply tendsto_nhds_unique (hp (f+k))
        apply ((hp f).add (hp k)).congr'
        filter_upwards [h] with i hi
        simp only [takeTest,ContinuousMap.add_apply,mul_add]
        exact (integral_add (test_int hi.1 f) (test_int hi.1 k)).symm
      map_smul' := by
        intro c f
        change P _ = c * P f
        apply tendsto_nhds_unique (hp (c • f))
        apply (tendsto_const_nhds.mul (hp f)).congr
        intro i
        simp only [takeTest,ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm (weight _ _) c,
          integral_const_mul] }
  have hs (f : C(Arena,ℝ)) (hf : 0 ≤ f) : 0 ≤ S f :=
    ge_of_tendsto (hp f) (Eventually.of_forall fun _ => integral_nonneg fun E =>
      mul_nonneg (weight_pos b E).le (hf _))
  obtain ⟨B,hB,hB'⟩ := represent LinearMap.id S 1 rfl hs
  exact ⟨B,hB,fun f => (hB' f : P f = ∫ x, f x ∂B) ▸ hp f⟩


theorem back (B : Measure Arena) [IsFiniteMeasure B] (b : ℝ) :
    ∃ A : Measure ℝ, Integrable (weight b) A ∧
      ∀ f : C(Arena,ℝ), f ∞ = 0 → takeTest b A f = ∫ x, f x ∂B := by
  have he : MeasurableEmbedding ((↑) : ℝ → Arena) := isOpenEmbedding_coe.measurableEmbedding
  let D := B.comap ((↑) : ℝ → Arena)
  have : IsFiniteMeasure D := by
    have hi : Integrable (fun _ => (1:ℝ)) D := by
      apply (he.integrable_map_iff (g := fun _ => (1:ℝ)) (μ := D)).mp
      unfold D
      rw [he.map_comap]
      exact integrable_const _
    exact (integrable_const_iff.mp hi).resolve_left one_ne_zero
  let d (E : ℝ) := ENNReal.ofReal (weight b E)⁻¹
  have hm : Measurable d := (weight_ct b).measurable.inv.ennreal_ofReal
  have ht : ∀ᵐ E ∂D, d E < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hd (E : ℝ) : (d E).toReal = (weight b E)⁻¹ := ENNReal.toReal_ofReal
    (inv_nonneg.mpr (weight_pos b E).le)
  refine ⟨D.withDensity d,?_,?_⟩
  · rw [integrable_withDensity_iff hm ht]
    simp only [hd,mul_inv_cancel₀ (weight_pos b _).ne']
    exact integrable_const _
  intro f hf
  rw [takeTest,integral_withDensity_eq_integral_toReal_smul hm ht]
  simp only [smul_eq_mul,hd,inv_mul_cancel_left₀ (weight_pos b _).ne']
  rw [← he.integral_map f]
  unfold D
  rw [he.map_comap]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact hf
  | coe y => exact (hx ⟨y,rfl⟩).elim

def admissible (b : ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ Tendsto (fun E => f E / weight b E) (cocompact ℝ) (𝓝 0)

theorem extract (g : Ultrafilter α) (a : α → Measure ℝ) (M : ℝ)
    (h : ∀ᶠ i in (g : Filter α), Integrable (weight b) (a i) ∧ (∫ E, weight b E ∂a i) ≤ M) :
    ∃ A : Measure ℝ, Integrable (weight b) A ∧ ∀ f, admissible b f →
      Tendsto (fun i => ∫ E, f E ∂a i) (g : Filter α) (𝓝 (∫ E, f E ∂A)) := by
  obtain ⟨B,hB,hB'⟩ := compact_extract g a M h
  obtain ⟨A,hA,hA'⟩ := back B b
  refine ⟨A,hA,fun f hf => ?_⟩
  let F : C(Arena,ℝ) :=
    ⟨OnePoint.rec (C := fun _ : Arena => ℝ) 0 (fun E => f E / weight b E),
      (OnePoint.continuous_iff _).mpr
        ⟨by rw [coclosedCompact_eq_cocompact]; exact hf.2,
          hf.1.div (weight_ct b) (fun E => (weight_pos b E).ne')⟩⟩
  have e (D : Measure ℝ) : takeTest b D F = ∫ E, f E ∂D := by
    apply integral_congr_ae
    apply ae_of_all
    intro E
    exact mul_div_cancel₀ _ (weight_pos _ _).ne'
  have hh := hB' F
  rw [← hA' F rfl] at hh
  simp only [e] at hh
  exact hh

end DirtyBH.Spectral
