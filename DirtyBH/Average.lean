module

public import DirtyBH.Mix

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {σ : ℝ}
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {L : ℕ}

theorem eventually_noise (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ ω ∂quenched W, ∀ᶠ L in atTop, |noise t β σ W μ (window L ω)| < ε := by
  let _ := quenched_prob hW
  let E := fun L => {v : Torus L → ℝ | ε^2 ≤ (noise t β σ W μ v)^2}
  have hl (L : ℕ) (hL : 0 < L) :
      (quenched W).real {ω | window L ω ∈ E L} ≤ (varianceCap/ε^2)*(1/(L:ℝ)^2) := by
    let _ := iid_prob (I := Torus L) hW
    have hi : Integrable (fun v => (noise t β σ W μ v)^2) (iid (Torus L) W) :=
      iid_int hW ((noise_ct ht hu hb W μ L).pow 2)
    have hh := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
      hi (ε^2)).trans (noise_second hW ht ht' hu hb μ hL)
    refine (field_prob inject_place hW (E L)).trans ?_
    rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos he)]
    exact hh.trans_eq (by field_simp)
  have hs : Summable fun L => (quenched W).real {ω | window L ω ∈ E L} := by
    apply Summable.of_norm_bounded_eventually
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (varianceCap/ε^2))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact hl L hL
  filter_upwards [aefin hs] with ω h
  filter_upwards [h] with L hL
  have h' : (noise t β σ W μ (window L ω))^2 < ε^2 := lt_of_not_ge hL
  exact (sq_lt_sq.mp h').trans_eq (abs_of_pos he)

theorem aenoise (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) :
    ∀ᵐ ω ∂quenched W, Tendsto (fun L => noise t β σ W μ (window L ω)) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => eventually_noise hW ht ht' hu hb μ
    (by positivity : 0 < 1/((n:ℝ)+1)))] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  filter_upwards [hω n] with L h
  rw [Real.dist_eq,sub_zero]
  exact h.trans hn

def Mavg (W t β μ : ℝ) (L : ℕ) :=
  (∑ x : Torus L, m W (bond t) β x μ)/(L:ℝ)^2

theorem sum_bound {f : Torus L → ℝ} {a b : ℝ} (hl : 0 < L) (h : ∀ x, |f x - a| ≤ b) :
    |(∑ x, f x)/(L:ℝ)^2 - a| ≤ b := by
  have hc : (Fintype.card (Torus L) : ℝ) = (L:ℝ)^2 := by simp [Torus,sq]
  have ha : (∑ _ : Torus L, a) / (L:ℝ)^2 = a := by
    rw [sum_const,card_univ,nsmul_eq_mul,hc,mul_div_cancel_left₀ _ (by positivity)]
  calc
    _ = |(∑ x, (f x - a))/(L:ℝ)^2| := by rw [sum_sub_distrib,sub_div,ha]
    _ ≤ (∑ _ : Torus L, b)/(L:ℝ)^2 := by
      rw [abs_div,abs_of_nonneg (sq_nonneg (L:ℝ))]
      exact div_le_div_of_nonneg_right
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => h i))) (sq_nonneg _)
    _ = b := by rw [sum_const,card_univ,nsmul_eq_mul,hc,mul_div_cancel_left₀ _ (by positivity)]

theorem torus_occupation (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) :
    Tendsto (Mavg W t β μ) atTop (𝓝 (density W t β μ)) := by
  refine approx_tendsto (g := fun n _ => boxM W t β n μ) ?_
    (fun n => tendsto_const_nhds) (boxM_bound hW ht ht' hb μ).1
  intro n
  filter_upwards [eventually_gt_atTop (4*len n)] with L hl
  refine sum_bound (by omega : 0 < L) fun x => ?_
  exact (torus_m hW ht ht' hb μ x hl).trans ((error_loss n).trans (by linarith [loss_pos n]))

theorem sum_rho (v : I → ℝ) (J : I → I → ℝ) (β μ : ℝ) :
    ∑ x, rho J β x μ v = mean (ham v μ J) β := by
  simp only [rho,← local_avg,avg,mean,mass,sum_mul,← Finset.sum_div]
  rw [sum_comm]

def densityL (t β : ℝ) (ω : Site → ℝ) (L : ℕ) (μ : ℝ) :=
  mean (periodic t μ (window L ω)) β / (L:ℝ)^2

theorem sample_density (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) :
    ∀ᵐ ω ∂quenched W, Tendsto (fun L => densityL t β ω L μ) atTop (𝓝 (density W t β μ)) := by
  filter_upwards [aenoise hW ht ht' hb le_rfl μ] with ω hω
  have h := hω.add (torus_occupation hW ht ht' hb μ)
  rw [zero_add] at h
  refine h.congr fun L => ?_
  have hf (x) : fluct W (bond t) β β μ x (window L ω) =
      rho (bond t) β x μ (window L ω) - m W (bond t) β x μ := rfl
  simp only [noise,hf,Mavg,sum_sub_distrib,sum_rho,sub_div,sub_add_cancel]
  rfl


theorem monotone_limit {α : Type} {l : Filter α} {f : α → ℝ → ℝ} {g : ℝ → ℝ}
    (hc : Continuous g) (hm : ∀ᶠ a in l, Monotone (f a))
    (hr : ∀ q : ℚ, Tendsto (fun a => f a q) l (𝓝 (g q))) (μ : ℝ) :
    Tendsto (fun a => f a μ) l (𝓝 (g μ)) := by
  rw [tendsto_order]
  constructor
  · intro c h
    obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp
      ((hc.tendsto μ).eventually (lt_mem_nhds h))
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (sub_lt_self μ hd)
    have hq : c < g q := hδ (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    filter_upwards [hm,(hr q).eventually (lt_mem_nhds hq)] with a ha he
    exact lt_of_lt_of_le he (ha h₂.le)
  · intro c h
    obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp
      ((hc.tendsto μ).eventually (gt_mem_nhds h))
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (lt_add_of_pos_right μ hd)
    have hq : g q < c := hδ (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    filter_upwards [hm,(hr q).eventually (gt_mem_nhds hq)] with a ha he
    exact lt_of_le_of_lt (ha h₁.le) he

theorem densityL_mono (ht : 0 < t) (hb : 0 ≤ β) (ω : Site → ℝ) (L : ℕ) :
    Monotone (densityL t β ω L) :=
  fun _ _ h => div_le_div_of_nonneg_right (mean_mono (window L ω) (torus ht.le).nn hb h)
    (sq_nonneg _)

theorem densityL_bound (ht : 0 < t) (hb : 0 ≤ β) (ω : Site → ℝ) (L : ℕ) (μ : ℝ) :
    densityL t β ω L μ ∈ Set.Icc (0:ℝ) 1 := by
  have h := mean_range (window L ω) μ (torus ht.le).nn hb
  refine ⟨div_nonneg h.1 (sq_nonneg _),?_⟩
  exact div_le_one_of_le₀ (h.2.trans_eq (by simp [Torus,sq])) (sq_nonneg _)

theorem density_all (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 ≤ β) :
    ∀ᵐ ω ∂quenched W, ∀ μ, Tendsto (fun L => densityL t β ω L μ) atTop (𝓝 (density W t β μ)) := by
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => sample_density hW ht ht' hb (q:ℝ))] with ω hω
  exact monotone_limit (density_cont hW ht ht' hb) (Eventually.of_forall (densityL_mono ht hb ω)) hω

end DirtyBH.Pressure
