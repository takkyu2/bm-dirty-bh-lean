module

public import DirtyBH.Average

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {d : I → I → ℕ}

def kinetic (J : I → I → ℝ) := ∑ i, ∑ j, J i j • hop i j

theorem kinetic_smul (J : I → I → ℝ) (s : ℝ) :
    kinetic (s • J) = s • kinetic J := by
  simp only [kinetic,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem ramp (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (s : ℝ) :
    ham v μ (s • J) = ham v μ 0 - s • kinetic J := by
  rw [diagonal_case,ham,← kinetic_smul]; rfl

theorem ramp_down (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (s t : ℝ) :
    ham v (μ+s*(4*t)) ((1-s) • J) =
      ham v μ J - s • ((4*t) • total I - kinetic J) := by
  rw [tilt_ham,ramp,sub_smul,one_smul,smul_sub,smul_smul,diagonal_case]
  change _ = diagonal (diagE v μ) - kinetic J - _
  abel

theorem kinetic_nn (hJ : ∀ i j, 0 ≤ J i j) : NN (kinetic J) := by
  intro a b
  simp only [kinetic,Matrix.sum_apply]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (hJ _ _) (((upper_nn i).mul (lower_nn j)) a b)

theorem raw_hop (H : Mat I) (β : ℝ) (i j : I) :
    trace (heat H β * hop i j) = rawG H β β i j := by
  unfold rawG hop
  rw [sub_self,heat_zero,one_mul,mul_assoc (lower j),trace_mul_comm (lower j),mul_assoc]

theorem raw_sum (H : Mat I) (β : ℝ) :
    trace (heat H β * total I) = ∑ i, rawG H β β i i := by
  simp only [← raw_hop,total,hop,occupied,trace,diag_apply,mul_diagonal,mass,Finset.mul_sum]
  rw [sum_comm]

theorem kinetic_trace (H : Mat I) (β : ℝ) (J : I → I → ℝ) :
    trace (heat H β * kinetic J) = ∑ i, ∑ j, J i j * rawG H β β i j := by
  simp only [kinetic,Finset.mul_sum,Matrix.trace_sum,Matrix.mul_smul,trace_smul,smul_eq_mul,raw_hop]

theorem kinetic_bound (g : Layout d J t) (hH : Hᵀ = H) (hb : NN (heat H β)) :
    0 ≤ trace (heat H β * ((4*t) • total I - kinetic J)) := by
  let f := fun i => rawG H β β i i
  have hp (i) : 0 ≤ f i := by
    rw [show f i = _ from (raw_hop H β i i).symm]
    exact (hb.mul ((upper_nn i).mul (lower_nn i))).tr
  have h₁ : (∑ i, ∑ j, J i j * f j) ≤ 4*t * ∑ i, f i := by
    rw [sum_comm,Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (g.weight _) (hp _)
  have h₂ : (∑ i, ∑ j, J i j * f i) ≤ 4*t * ∑ i, f i := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun j _ =>
      sum_congr rfl fun i _ => by rw [g.symm i j])) h₁
  have hh : 2 * (∑ i, ∑ j, J i j * rawG H β β i j) ≤
      (∑ i, ∑ j, J i j * f j) + ∑ i, ∑ j, J i j * f i := by
    simp only [Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hk := raw_mid hH β β β i j
    rw [add_self_div_two] at hk
    rw [mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left hk (g.nn _ _)
  rw [mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul,raw_sum,kinetic_trace]
  unfold f at *
  linarith

theorem part_increases (A B : Mat I) (hb : 0 ≤ β)
    (h : ∀ s ∈ Set.Ioo (0:ℝ) 1, 0 ≤ trace (heat (A-s • B) β * B)) :
    part A β ≤ part (A-B) β := by
  let F := fun s : ℝ => part (A-s • B) β
  let F' := fun s : ℝ => β * trace (heat (A-s • B) β * B)
  have hd (s : ℝ) : HasDerivAt F (F' s) s := by
    have he (r : ℝ) : (-β) • (A - (s+r) • B) = (-β) • (A - s • B) + r • (β • B) := by
      rw [add_smul,← sub_sub,smul_sub,smul_smul,smul_smul,neg_mul,neg_smul (β*r),sub_neg_eq_add,
        mul_comm β]
    have hk : HasDerivAt F (trace (heat (A-s • B) β * (β • B))) s :=
      trace_var (F := fun x => (-β) • (A-x • B)) s _ he
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul] at hk
    exact hk
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one hc.continuousOn (fun x _ => hd x)
  simp only [F,F',one_smul,zero_smul,sub_zero,div_one] at he
  exact sub_nonneg.mp (he ▸ mul_nonneg hb (h s hs) : 0 ≤ part (A-B) β - part A β)


theorem part_bounds (g : Layout d J t) (hb : 0 ≤ β) (v : I → ℝ) (μ : ℝ) :
    part (ham v μ 0) β ≤ part (ham v μ J) β ∧
    part (ham v μ J) β ≤ part (ham v (μ+4*t) 0) β := by
  constructor
  · have h := part_increases (ham v μ 0) (kinetic J) hb
    rw [show ham v μ J = ham v μ 0 - kinetic J by rw [diagonal_case]; rfl]
    apply h
    intro s hs
    rw [← ramp]
    exact ((heat_nn v μ (fun i j => mul_nonneg hs.1.le (g.nn i j)) hb).mul (kinetic_nn g.nn)).tr
  · have he := ramp_down v μ J 1 t
    rw [one_mul,sub_self,zero_smul,one_smul] at he
    rw [he]
    apply part_increases _ _ hb
    intro s hs
    rw [← ramp_down]
    have hi (i j) : 0 ≤ ((1-s) • J) i j := mul_nonneg (sub_nonneg.mpr hs.2.le) (g.nn i j)
    have hj (i j) : ((1-s) • J) i j = ((1-s) • J) j i := by
      simp only [Pi.smul_apply,g.symm i j]
    exact kinetic_bound g (ham_symm v _ hj) (heat_nn _ _ hi hb)

theorem part_product (v : I → ℝ) (μ β : ℝ) :
    part (ham v μ 0) β = ∏ i, (1 + Real.exp (β*(μ-v i))) := by
  let f := fun i (b : Bool) => Real.exp ((-β)*((v i-μ) * (if b then 1 else 0)))
  have h (i) : 1 + Real.exp (β*(μ-v i)) = ∑ b : Bool, f i b := by
    rw [Fintype.sum_bool,add_comm]
    simp only [f,Bool.false_eq_true,↓reduceIte,mul_one,mul_zero,Real.exp_zero,
      show -β*(v i-μ)=β*(μ-v i) by ring]
  simp_rw [h]
  rw [Fintype.prod_sum f,part,atomic_heat,trace_diagonal]
  simp only [diagE,Finset.mul_sum,Real.exp_sum,f,pop]

theorem part_band (g : Layout d J t) (hb : 0 ≤ β) {v : I → ℝ}
    (hv : ∀ i, -W ≤ v i) (μ : ℝ) :
    1 ≤ part (ham v μ J) β ∧
    part (ham v μ J) β ≤ (1 + Real.exp (β*(μ+4*t+W)))^Fintype.card I := by
  obtain ⟨h₁,h₂⟩ := part_bounds g hb v μ
  rw [part_product] at h₁ h₂
  refine ⟨le_trans ?_ h₁,h₂.trans ?_⟩
  · refine le_trans (b := ∏ _ : I, (1:ℝ)) (by simp) ?_
    exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ =>
      le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [← card_univ,← prod_const]
    apply Finset.prod_le_prod₀ (fun i _ => by positivity)
    intro i _
    gcongr
    linarith [hv i]

theorem env_full (hW : 0 < W) :
    ∀ᵐ ω ∂quenched W, ∀ i, ω i ∈ Set.Icc (-W) W := by
  let _ : IsProbabilityMeasure (law W) := flat_prob hW
  rw [ae_all_iff]
  intro i
  apply ae_of_ae_map (μ := quenched W) (f := fun ω : Site → ℝ => ω i) (measurable_pi_apply _).aemeasurable
    (p := fun x => x ∈ Set.Icc (-W) W)
  unfold quenched
  rw [Measure.infinitePi_map_eval]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

end DirtyBH.Pressure
