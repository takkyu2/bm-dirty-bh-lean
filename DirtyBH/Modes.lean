module

public import DirtyBH.BulkSource
public import DirtyBH.Laplace

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Charge

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



theorem cooled_weights {α : Type} [Fintype α] [Nonempty α] (e : α → ℝ) :
    ∃ w : α → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 0 < w i → ∀ j, e i ≤ e j) ∧
      ∀ a : α → ℝ, Tendsto (fun β : ℝ => (∑ i, Real.exp (-β*e i) * a i) /
      ∑ i, Real.exp (-β*e i)) atTop (𝓝 (∑ i, w i * a i)) := by
  obtain ⟨j,hj,hm⟩ := exists_min_image univ e univ_nonempty
  let b := fun i => if e j = e i then (1:ℝ) else 0
  have h (i : α) : Tendsto (fun β : ℝ => Real.exp (β * (e j - e i))) atTop (𝓝 (b i)) := by
    rcases (hm i (mem_univ i)).eq_or_lt with he|he
    · simp [b,he]
    · simp only [b,he.ne,↓reduceIte]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr he))
  have hp : 0 < ∑ i, b i :=
    sum_pos' (fun i _ => by unfold b; split <;> norm_num) ⟨j,hj,by simp [b]⟩
  refine ⟨fun i => b i / ∑ k, b k,fun i => div_nonneg (by unfold b; split <;> norm_num) hp.le,
    fun i hi k => ?_,fun a => ?_⟩
  · have hji : e j = e i := by
      by_contra hn
      simp [b,hn] at hi
    rw [← hji]
    exact hm k (mem_univ k)
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
  have h₁ := tendsto_finsetSum univ fun i _ => (h i).mul (tendsto_const_nhds (x := a i))
  have h₂ := tendsto_finsetSum univ fun i _ => h i
  refine (h₁.div h₂ hp.ne').congr' (Eventually.of_forall fun β => ?_)
  have hi (i : α) : Real.exp (β * (e j - e i)) =
      Real.exp (β*e j) * Real.exp (-β*e i) := by rw [← Real.exp_add]; congr 1; ring
  simp only [Pi.div_apply,hi,mul_assoc,← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'


def rotate (U : (Mat I)ˣ) (X : Mat I) := (↑U⁻¹ : Mat I) * X * ↑U

variable {U : (Mat I)ˣ} {e : Conf I → ℝ}

theorem rotate_mul (U : (Mat I)ˣ) (X Y : Mat I) :
    rotate U (X*Y) = rotate U X * rotate U Y := by
  simp [rotate,mul_assoc]

theorem rotate_trans (hu : ↑U⁻¹ = (U.val)ᵀ) (X : Mat I) :
    rotate U Xᵀ = (rotate U X)ᵀ := by
  simp [rotate,hu,transpose_mul,mul_assoc]

theorem rotate_heat (h : H = ↑U * diagonal e * ↑U⁻¹) (u : ℝ) :
    rotate U (heat H u) = diagonal (fun i => Real.exp (-u*e i)) := by
  simp [rotate,heat_form h,mul_assoc]

theorem ground_eq (h : H = ↑U * diagonal e * ↑U⁻¹) :
    ∃ w : Conf I → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 0 < w i → ∀ j, e i ≤ e j) ∧
      ∀ A : Mat I, ground H A = ∑ i, w i * rotate U A i i := by
  obtain ⟨w,hw,hm,hf⟩ := cooled_weights e
  refine ⟨w,hw,hm,fun A => ?_⟩
  unfold ground
  simp only [trace_form h,part_form h]
  exact (hf _).limUnder_eq

theorem entry_form (h : H = ↑U * diagonal e * ↑U⁻¹) (hu : ↑U⁻¹ = (U.val)ᵀ)
    (A : Mat I) (u : ℝ) (i : Conf I) :
    rotate U (heat H (-u) * A * heat H u * Aᵀ) i i =
      ∑ j, (rotate U A i j)^2 * Real.exp (-(e j - e i) * u) := by
  simp only [rotate_mul,rotate_heat h,rotate_trans hu]
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,diagonal_mul,transpose_apply]
  rw [show -(e j - e i)*u = - -u * e i + -u * e j by ring,Real.exp_add]
  ring

theorem ground_modes (h : Hᵀ = H) (b : Bool) (x : I) :
    Spectral.Positive (fun u => groundG H u b x) ∧ Continuous (fun u => groundG H u b x) := by
  obtain ⟨U,e,hu,he⟩ := decompose h
  obtain ⟨w,hw,hm,hf⟩ := ground_eq he
  simp only [groundG,insertion,hf,entry_form he hu]
  constructor
  · apply Spectral.pos_sum hw
    intro i hi
    apply Spectral.pos_sum (fun j => sq_nonneg _)
    exact fun j _ => Spectral.point (sub_nonneg.mpr (hm i hi j))
  · fun_prop

end DirtyBH.Charge
