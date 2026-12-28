module

public import DirtyBH.Ultralimit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Spectral

open scoped NNReal

open ProbabilityTheory Complex
variable {A B : Measure ℝ} {b u : ℝ}

theorem admissible_exp (hu : 0 < u) (hb : u < b) : admissible b (kernel u) := by
  refine ⟨ker_ct _,?_⟩
  rw [cocompact_eq_atBot_atTop,tendsto_sup]
  constructor
  · have ht : Tendsto (fun E : ℝ => Real.exp (E*(b-u))) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const (sub_pos.mpr hb))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun E => div_nonneg (Real.exp_pos _).le (weight_pos _ _).le) fun E => ?_
    rw [div_le_iff₀ (weight_pos _ _)]
    refine le_trans (b := Real.exp (E*(b-u)) * kernel b E) ?_
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le)
    rw [kernel,kernel,← Real.exp_add]
    exact (congrArg Real.exp (by ring)).le
  · have ht : Tendsto (kernel u) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_mul_const hu)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun E => div_nonneg (Real.exp_pos _).le (weight_pos _ _).le)
      (fun E => div_le_self (Real.exp_pos _).le (weight_ge _ _))

def times (b : ℝ) (n : ℕ) := b/2 + (b/4) / ((n:ℝ)+1)

theorem times_mem (hb : 0 < b) (n : ℕ) : b/2 < times b n ∧ times b n < b := by
  have h : b/4 / ((n:ℝ)+1) ≤ b/4 := div_le_self (by positivity) (by simp)
  unfold times
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  · linarith

theorem times_tends (b : ℝ) : Tendsto (times b) atTop (𝓝 (b/2)) := by
  have h : Tendsto (fun n : ℕ => (b/4) / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have h' := h.const_add (b/2)
  rw [add_zero] at h'
  exact h'

def strip (b : ℝ) := reLm ⁻¹' Set.Ioo (-b) 0

theorem holomorphic (hA : Integrable (weight b) A) :
    AnalyticOnNhd ℂ (complexMGF id A) (strip b) := by
  apply analyticOnNhd_complexMGF.mono
  intro z hz
  change z.re ∈ interior (integrableExpSet id A)
  refine interior_maximal (t := Set.Ioo (-b) 0) (s := integrableExpSet id A) ?_ isOpen_Ioo (show z.re ∈ Set.Ioo (-b) 0 from hz)
  intro r hr
  have hi := exp_int hA (u := -r) (by linarith [hr.2]) (by linarith [hr.1])
  change Integrable (fun E : ℝ => Real.exp (r * E)) A
  unfold kernel at hi
  simpa only [neg_mul_neg,mul_comm] using hi

theorem agree_strip (hb : 0 < b) (hA : Integrable (weight b) A)
    (hB : Integrable (weight b) B) (he : ∀ n, lap A (times b n) = lap B (times b n)) :
    Set.EqOn (complexMGF id A) (complexMGF id B) (strip b) := by
  apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (holomorphic hA) (holomorphic hB)
    ((convex_Ioo (-b) 0).linear_preimage reLm).isPreconnected (z₀ := ((-(b/2) : ℝ):ℂ))
  · change ((-(b/2):ℝ):ℂ).re ∈ Set.Ioo (-b) 0
    rw [ofReal_re]; constructor <;> linarith
  rw [frequently_iff_seq_forall]
  refine ⟨fun n => ((-times b n:ℝ):ℂ),?_,?_⟩
  · rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_ofReal_iff.mpr (times_tends b).neg,Eventually.of_forall fun n h =>
      (times_mem hb n).1.ne' (neg_injective (ofReal_injective h))⟩
  intro n
  rw [complexMGF_ofReal,complexMGF_ofReal]
  have h (D : Measure ℝ) (u : ℝ) : mgf id D (-u) = lap D u := by
    simp only [mgf,id_eq,lap,kernel,mul_neg,mul_comm]
  rw [h,h,he]


theorem char_limit (hb : 0 < b) (hA : Integrable (weight b) A) (t : ℝ) :
    Tendsto (fun u : ℝ => complexMGF id A (((-u:ℝ):ℂ) + t * I)) (𝓝[>] (0:ℝ))
      (𝓝 (charFun A t)) := by
  have he := complexMGF_mul_I (aemeasurable_id (μ := A)) t
  rw [Measure.map_id] at he
  rw [← he]
  unfold complexMGF
  apply tendsto_integral_filter_of_dominated_convergence (weight b) _ _ hA
  · apply ae_of_all
    intro x
    simpa only [ContinuousWithinAt,id_eq,neg_zero,ofReal_zero,zero_add] using
      (show Continuous (fun u : ℝ => Complex.exp ((((-u:ℝ):ℂ) + t * I) * (x:ℂ))) by
        fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0)
  · exact Eventually.of_forall fun u => by fun_prop
  · filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)]
      with u hu hv
    apply ae_of_all
    intro E
    simp only [id_eq,norm_exp,mul_re,add_re,ofReal_re,I_re,ofReal_im,I_im,mul_zero,zero_mul,
      sub_zero,add_zero,neg_mul,mul_comm u E]
    simpa only [kernel,neg_mul] using exp_range (le_of_lt (show 0 < u from hu)) hv.le E

theorem unique_strip (hb : 0 < b) (hA : Integrable (weight b) A)
    (hB : Integrable (weight b) B) (he : ∀ n, lap A (times b n) = lap B (times b n)) :
    A = B := by
  have : IsFiniteMeasure A := finite_weight hA
  have : IsFiniteMeasure B := finite_weight hB
  apply Measure.ext_of_charFun
  funext t
  apply tendsto_nhds_unique (char_limit hb hA t)
  apply (char_limit hb hB t).congr'
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)]
    with u hu hv
  apply (agree_strip hb hA hB he _).symm
  change (((-u:ℝ):ℂ) + t * I).re ∈ Set.Ioo (-b) 0
  simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  exact ⟨neg_lt_neg hv,neg_neg_of_pos hu⟩

end DirtyBH.Spectral
