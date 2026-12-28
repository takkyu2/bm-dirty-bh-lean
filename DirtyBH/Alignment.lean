module

public import DirtyBH.InitialModes

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {K : Mat I} {B : Basis H} {C : Basis K} {i j k l : Conf I}
    {a ε p : ℝ} {x : I} {f g : Vec I}

def aligned (f g : Vec I) (ε : ℝ) :=
  ∃ σ : ℝ, σ^2 = 1 ∧ (f-σ • g) ⬝ᵥ (f-σ • g) ≤ ε^2

theorem align (hf : f ⬝ᵥ f = 1) (hg : g ⬝ᵥ g = 1)
    (h : 1-p ≤ (g ⬝ᵥ f)^2) (he : 2*p ≤ ε^2) : aligned f g ε := by
  have hn : (g ⬝ᵥ f)^2 ≤ 1 := by simpa [hf,hg] using dot_cs g f
  have hx : (g ⬝ᵥ f)^2 ≤ |g ⬝ᵥ f| := by nlinarith [sq_abs (g ⬝ᵥ f),abs_nonneg (g ⬝ᵥ f)]
  let σ := if 0 ≤ g ⬝ᵥ f then (1:ℝ) else -1
  have hs : σ^2 = 1 := by unfold σ; split <;> norm_num
  have ha : σ*(g ⬝ᵥ f) = |g ⬝ᵥ f| := by
    unfold σ
    split
    · next hh => rw [abs_of_nonneg hh,one_mul]
    · next hh => rw [abs_of_neg (not_le.mp hh),neg_one_mul]
  refine ⟨σ,hs,?_⟩
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hf,dotProduct_smul,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,hg,dotProduct_comm f g]
  simp only [smul_eq_mul]
  linarith only [ha,hs,h,he,hx]

theorem sign_norm (h : a^2 = 1) (f : Vec I) : a • f ⬝ᵥ a • f = f ⬝ᵥ f := by
  rw [dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,h,one_mul]

theorem aligned.diagonal {F : Vec I} (hi : aligned (B.ket i) (C.ket j) ε)
    (hf : ∀ m, |F m| ≤ a) (ha : 0 ≤ a) (he : 0 ≤ ε) :
    |rotate B.U (Matrix.diagonal F) i i-rotate C.U (Matrix.diagonal F) j j| ≤ 2*ε*a := by
  obtain ⟨σ,hσ,hd⟩ := hi
  have hh := diag_change hf ha (B.normal i).le
    ((sign_norm hσ (C.ket j)).trans (C.normal j)).le he hd
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc σ,
    ← sq,hσ,one_mul] at hh
  rwa [B.element,C.element]

end DirtyBH.Res
