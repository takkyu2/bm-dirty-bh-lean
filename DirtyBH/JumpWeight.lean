module

public import DirtyBH.JumpSlide

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Jump

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res FacePin
variable {v : I → ℝ} {d : I → I → ℕ}

variable {G b : ℝ} {α : Type} [Fintype α] {D : Set (I → ℝ)}

def totalMean (W : ℝ) (J : I → I → ℝ) (μ : ℝ) := ∑ i, cm W J i μ

theorem swing_change (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hW : 0 < W) (hg : 0 < G) :
    (iid I W).real {v | 1 ≤ swing0 J μ G v} ≤
      totalMean W J (μ+G) - totalMean W J (μ-G) := by
  let _ := iid_prob (I := I) hW
  have hp (v : I → ℝ) : 0 ≤ swing0 J μ G v := by
    apply ge_of_tendsto (swing_limit μ G hs v)
    filter_upwards [eventually_ge_atTop 0] with β hb
    exact swing_nn μ hJ hb hg.le v
  have h (β : ℝ) (hb : 0 ≤ β) (v : I → ℝ) : ‖swing J μ β G v‖ ≤ (Fintype.card I:ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (swing_nn μ hJ hb hg.le v),swing]
    exact (sub_le_self _ (mean_range v _ hJ hb).1).trans (mean_range v _ hJ hb).2
  have hi : Integrable (swing0 J μ G) (iid I W) := by
    apply (integrable_const (Fintype.card I:ℝ)).mono' (swing0_meas μ G hJ hs).aestronglyMeasurable
    exact ae_of_all _ fun v => le_of_tendsto (swing_limit μ G hs v).norm
      ((eventually_ge_atTop 0).mono fun β hb => h _ hb v)
  have ht : Tendsto (fun β => ∫ v, swing J μ β G v ∂iid I W) atTop
      (𝓝 (∫ v, swing0 J μ G v ∂iid I W)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (Fintype.card I:ℝ))
      ?_ ?_ (integrable_const _) (ae_of_all _ (swing_limit μ G hs))
    · filter_upwards [eventually_ge_atTop 0] with β hb
      exact (swing_ct μ G hJ hb).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 0] with β hb
      exact ae_of_all _ (h β hb)
  have hh := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hp) hi 1
  rw [one_mul] at hh
  have hl (u : ℝ) : Tendsto (fun β => ∫ v, mean (ham v u J) β ∂iid I W)
      atTop (𝓝 (totalMean W J u)) := by
    refine (tendsto_finsetSum univ fun i _ => m_limit hW hJ hs i u).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with β hb
    exact (avg_total hW hJ hb u).symm
  have h₁ := (hl (μ+G)).sub (hl (μ-G))
  have hv : Tendsto (fun β => ∫ v, swing J μ β G v ∂iid I W) atTop
      (𝓝 (totalMean W J (μ+G) - totalMean W J (μ-G))) := by
    refine h₁.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with β hb
    exact (integral_sub (iid_int hW (mean_ct _ hJ hb)) (iid_int hW (mean_ct _ hJ hb))).symm
  exact hh.trans_eq (tendsto_nhds_unique ht hv)

def crossing (W : ℝ) (J : I → I → ℝ) (μ b : ℝ) (v : I → ℝ) :=
  1 ≤ swing0 J μ b v ∧ ∀ i, |v i| ≤ W-b

theorem renormalize (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hW : 0 < W) (hb : 0 < b) (x : α → I → ℝ)
    (h : ∀ v ∈ D, ∃ i, crossing W J μ b (v+x i)) (k : ℕ) :
    let G := 2*(b/((k:ℝ)+1))
    (iid I W).real D ≤ (Fintype.card α:ℝ) * (((k:ℝ)+1) *
      (totalMean W J (μ+G) - totalMean W J (μ-G))) := by
  intro G
  let X := fun z : α × Fin (k+1) => x z.1 + fun _ => slide b k z.2
  have e (v) (hv : v ∈ D) :
      ∃ i, v + X i ∈ {w | 1 ≤ swing0 J μ G w} ∩ box I (-W) W := by
    obtain ⟨a,ha,hw⟩ := h v hv
    obtain ⟨j,hj⟩ := slide_hits hs hb k ha
    refine ⟨(a,j),?_⟩
    change v + (x a + fun _ => slide b k j) ∈ _
    rw [← add_assoc]
    have he (i : I) : |(v+x a) i + slide b k j| ≤ W := by
      exact (abs_add_le _ _).trans (by linarith only [hw i,slide_mem hb k j])
    exact ⟨hj,fun i => (abs_le.mp (he i)).1,fun i => (abs_le.mp (he i)).2⟩
  have ht := packing hW X e
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    mul_assoc] at ht
  have hh := swing_change μ hJ hs hW (by positivity : 0 < G)
  exact ht.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (by positivity)) (by positivity))

theorem differential {f : ℝ → ℝ} {a : ℝ} (ha : HasDerivAt f a μ) (b : ℝ) :
    Tendsto (fun k : ℕ => ((k:ℝ)+1) * (f (μ+2*(b/((k:ℝ)+1))) -
      f (μ-2*(b/((k:ℝ)+1))))) atTop (𝓝 (4*b*a)) := by
  have hg : HasDerivAt (fun x => f (μ+2*b*x) - f (μ-2*b*x)) (4*b*a) 0 := by
    have hl : HasDerivAt f a (μ+2*b*0) := by simpa using ha
    have hr : HasDerivAt f a (μ-2*b*0) := by simpa using ha
    have h := (hasDerivAt_id' (0:ℝ)).const_mul (2*b)
    have hh := (hl.comp 0 (h.const_add μ)).sub (hr.comp 0 (h.const_sub μ))
    exact hh.congr_deriv (by ring)
  have hi : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) atTop (𝓝[>] 0) := by
    have h : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_nhdsGT_zero.comp h
  refine (hg.tendsto_slope_zero_right.comp hi).congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply,zero_add,mul_zero,add_zero,sub_zero,sub_self,
    smul_eq_mul,inv_inv,div_eq_mul_inv,mul_assoc]

theorem derivative_price (g : Layout d J t) (hW : 0 < W) (ht : 0 < t)
    (hm : |μ| < 2*W) (hi : linked J t) (hb : 0 < b) (x : α → I → ℝ)
    (h : ∀ v ∈ D, ∃ i, crossing W J μ b (v+x i)) :
    (iid I W).real D ≤ (Fintype.card α:ℝ) * (4*b*∑ i, cdm W J i μ) := by
  have hl : HasDerivAt (totalMean W J) (∑ i, cdm W J i μ) μ :=
    HasDerivAt.fun_sum fun i _ => finite_deriv g hW ht hi i hm
  exact ge_of_tendsto ((differential hl b).const_mul _)
    (Eventually.of_forall (renormalize g.nn g.symm hW hb x h))

end DirtyBH.Jump
