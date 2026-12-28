module

public import DirtyBH.Barrier

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : I → ℝ} {J₀ : I → I → ℝ} {B : Basis (ham v μ J)} {i : Conf I}
    {E R C : ℝ} {dist : I → I → ℕ}

theorem ham_diff (v : I → ℝ) (μ : ℝ) (J J₀ : I → I → ℝ) :
    ham v μ J₀ - ham v μ J = ∑ x, ∑ y, (J x y - J₀ x y) • hop x y := by
  simp only [ham,sub_sub_sub_cancel_left,← sum_sub_distrib,sub_smul]

theorem hop_form (v : I → ℝ) (μ : ℝ) (J J₀ : I → I → ℝ) (f g : Vec I) :
    f ⬝ᵥ (ham v μ J₀ - ham v μ J) *ᵥ g = ∑ x, ∑ y, (J x y - J₀ x y) *
      (f ⬝ᵥ hop x y *ᵥ g) := by
  rw [ham_diff]
  simp only [sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul]

theorem cut_sq (B : Basis (ham v μ J)) (i : Conf I)
    (hc : 0 ≤ C) (hR : 0 ≤ R) (hJ : ∀ x y, |J x y-J₀ x y| ≤ C)
    (h : ∀ x y, J x y ≠ J₀ x y → Real.sqrt (density B y i) ≤ R) :
    let f := (ham v μ J₀-ham v μ J) *ᵥ B.ket i
    f ⬝ᵥ f ≤ ((Fintype.card I:ℝ)^2*C*R)^2 := by
  apply dual_to_sq
  intro g
  rw [hop_form]
  let c := C*(Real.sqrt (g ⬝ᵥ g) * R)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ =>
    ∑ _ : I, c) ?_).trans_eq ?_)
  · intro x _
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    by_cases he : J x y = J₀ x y
    · simp only [he,sub_self,zero_mul,abs_zero]
      unfold c; positivity
    rw [abs_mul]
    exact mul_le_mul (hJ x y) ((hop_dual B i g x y).trans (mul_le_mul_of_nonneg_left
      (h x y he) (Real.sqrt_nonneg _))) (abs_nonneg _) hc
  · simp only [sum_const,card_univ,nsmul_eq_mul,c]; ring

def residual (K : Mat I) (E : ℝ) (f : Vec I) := K *ᵥ f - E • f

theorem residual_eq (B : Basis H) (i : Conf I) (K : Mat I) :
    residual K (B.e i) (B.ket i) = (K-H) *ᵥ B.ket i := by
  rw [residual,Matrix.sub_mulVec,B.eigen]

theorem cut_residual {n : ℕ} (B : Basis (ham v μ J)) (g : Layout dist J t)
    (ht : 0 < t) (hE : ∀ k, E ≤ B.e k) (i : Conf I)
    (hc : 0 ≤ C) (hJ : ∀ x y, |J x y-J₀ x y| ≤ C)
    (h : ∀ x y, J x y ≠ J₀ x y → ∀ p, dist y p < n → B.e i-E+8*t ≤ v p-μ) :
    let f := residual (ham v μ J₀) (B.e i) (B.ket i)
    f ⬝ᵥ f ≤ ((Fintype.card I:ℝ)^2*C*(1/2:ℝ)^n)^2 := by
  simp only [residual_eq]
  exact cut_sq B i hc (by positivity) hJ fun x y he => collar g ht hE y (h x y he)

end DirtyBH.Res
