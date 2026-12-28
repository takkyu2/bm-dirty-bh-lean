module

public import DirtyBH.Collar
public import DirtyBH.SelectedDip

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : I → ℝ} {B : Basis (ham v μ J)} {i : Conf I}
    {E R β : ℝ} {dist : I → I → ℕ} {D : Mat I}

theorem collar {n : ℕ} (g : Layout dist J t) (ht : 0 < t)
    (hE : ∀ k, E ≤ B.e k) (x : I)
    (hx : ∀ y, dist x y < n → B.e i - E + 8*t ≤ v y - μ) :
    Real.sqrt (density B x i) ≤ (1/2:ℝ)^n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero]
    exact Real.sqrt_le_one.mpr (density_mem B x i).2
  | succ n ih =>
    rw [pow_succ,← div_eq_mul_one_div]
    refine collar_step g hE (by positivity) ht x (hx _ (by simp [g.self])) ?_
    intro y hy
    exact ih y fun z hz => hx z (by have ha := g.tri x y z; have hb := g.edge x y hy; omega)

theorem hop_dual {H : Mat I} (B : Basis H) (i : Conf I) (f : Vec I) (x y : I) :
    |f ⬝ᵥ hop x y *ᵥ B.ket i| ≤ Real.sqrt (f ⬝ᵥ f)*Real.sqrt (density B y i) := by
  rw [hop,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  apply dot_limit _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rw [Real.sq_sqrt (dot_nn _)]
    have hh := (number_form f x).2
    rwa [hop,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose] at hh
  · rw [Real.sq_sqrt (density_mem _ _ _).1,lowered_norm]

theorem dual_to_sq (f : Vec I) (h : ∀ g, |g ⬝ᵥ f| ≤ Real.sqrt (g ⬝ᵥ g) * R) :
    f ⬝ᵥ f ≤ R^2 := by
  have he := h f
  rw [abs_of_nonneg (dot_nn _)] at he
  have hf := Real.sq_sqrt (dot_nn f)
  rcases (dot_nn f).eq_or_lt with h|h
  · rw [← h]; exact sq_nonneg _
  have hh := le_of_mul_le_mul_left ((sq _).symm.le.trans (hf.le.trans he)) (Real.sqrt_pos.mpr h)
  exact hf.ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hh _)

end DirtyBH.Res
