module

public import DirtyBH.Ward
public import DirtyBH.Twist

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


open scoped Matrix.Norms.Operator

def link (H : Mat I) (β u : ℝ) (i j k l : I) :=
  paired H β u (hop i j) (hop k l) - oneBody H β i j * oneBody H β k l

theorem link_bound (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) (i j k l : I) :
    let H := ham v μ J
    |link H β u i j k l| ≤ green H β (β-u) i l * green H β u k j := by
  intro H
  have hp := part_pos v μ hJ (hu.trans hb)
  have h := div_le_div_of_nonneg_right (quad_cut v μ hJ hu hb i j k l) (sq_nonneg (part H β))
  have ha (x : ℝ) : |x| / part H β ^ 2 = |x / part H β ^ 2| := by
    rw [abs_div,abs_of_nonneg (sq_nonneg (part H β))]
  rw [ha] at h
  refine le_trans (le_of_eq (congrArg abs ?_)) (h.trans_eq ?_)
  · unfold link paired oneBody rawPair H
    field_simp
  · unfold green H
    field_simp

theorem link_ct (H : Mat I) (β : ℝ) (i j k l : I) :
    Continuous fun u => link H β u i j k l :=
  (paired_ct H _ _ β).sub continuous_const

theorem body_symm (h : Hᵀ = H) (β : ℝ) (i j : I) : oneBody H β i j = oneBody H β j i := by
  rw [oneBody,oneBody,← trace_transpose (heat H β * hop i j),transpose_mul,
    heat_symm h,trace_mul_comm,hop,transpose_mul,transpose_transpose,hop]

theorem skew_zero (h : Hᵀ = H) (β : ℝ) {F : I → I → ℝ} (hf : ∀ i j, F i j = -F j i) :
    ∑ i, ∑ j, F i j * oneBody H β i j = 0 := by
  have he : ∑ i, ∑ j, F i j * oneBody H β i j =
      -∑ i, ∑ j, F i j * oneBody H β i j := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [hf j i,body_symm h β j i,neg_mul]
  linarith

theorem paired_left (H : Mat I) (β u : ℝ) (J A : I → I → ℝ) (Y : Mat I) :
    paired H β u (flow J A) Y = ∑ i, ∑ j, J i j * A i j * paired H β u (hop i j) Y := by
  simp only [paired,flow,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,trace_sum,
    trace_smul,smul_eq_mul,Finset.sum_div,mul_div_assoc]

theorem paired_right (H : Mat I) (β u : ℝ) (J A : I → I → ℝ) (X : Mat I) :
    paired H β u X (flow J A) = ∑ i, ∑ j, J i j * A i j * paired H β u X (hop i j) := by
  simp only [paired,flow,Finset.mul_sum,mul_smul_comm,trace_sum,
    trace_smul,smul_eq_mul,Finset.sum_div,mul_div_assoc]

theorem contact_sum (H : Mat I) (β : ℝ) (J A B : I → I → ℝ) :
    contact H β J A B = ∑ i, ∑ j, J i j * B i j * (A i j * oneBody H β i j) := by
  simp only [contact,flow,Pi.mul_apply,Finset.mul_sum,mul_smul_comm,trace_sum,
    trace_smul,smul_eq_mul,Finset.sum_div,oneBody]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem pair_link (h : Hᵀ = H) (β u : ℝ) (J A : I → I → ℝ)
    (ha : ∀ i j, J i j * A i j = -(J j i * A j i)) (k l : I) :
    paired H β u (flow J A) (hop k l) = ∑ i, ∑ j, J i j * A i j * link H β u i j k l := by
  rw [paired_left]
  simp only [link,mul_sub,sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
  rw [skew_zero h β (F := fun i j => J i j * A i j) ha,zero_mul,sub_zero]

theorem static_scale (H : Mat I) (β : ℝ) (J A : I → I → ℝ) (c : ℝ) :
    static H β J (fun i j => A i j / c) (fun i j => A i j / c) =
      static H β J A A / c^2 := by
  have he : flow J (fun i j => A i j / c) = c⁻¹ • flow J A := by
    simp only [flow,Finset.smul_sum,smul_smul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by congr 1; rw [div_eq_mul_inv]; ring
  rw [static,static,add_div]
  congr 1
  · simp only [contact_sum,Finset.sum_div]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [he,← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [paired,mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul,div_eq_mul_inv]
    ring

end DirtyBH.Optics
