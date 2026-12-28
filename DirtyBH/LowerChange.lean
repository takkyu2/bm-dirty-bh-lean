module

public import DirtyBH.Alignment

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
    {a b ε p : ℝ} {x : I} {f g f' g' : Vec I}

theorem under_lower (g : Vec I) (x : I) :
    (lower x *ᵥ g) ⬝ᵥ (lower x *ᵥ g) ≤ g ⬝ᵥ g := by
  have h := (number_form g x).2
  rwa [hop,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose] at h

theorem lower_limit (x : I) (hf : f ⬝ᵥ f ≤ a^2) (hg : g ⬝ᵥ g ≤ b^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |f ⬝ᵥ lower x *ᵥ g| ≤ a*b :=
  dot_limit hf ((under_lower _ _).trans hg) ha hb

theorem lower_change (x : I) (hf : f' ⬝ᵥ f' = 1) (hg : g ⬝ᵥ g = 1)
    (he : 0 ≤ ε) (h₁ : (f-f') ⬝ᵥ (f-f') ≤ ε^2) (h₂ : (g-g') ⬝ᵥ (g-g') ≤ ε^2) :
    |f ⬝ᵥ lower x *ᵥ g - f' ⬝ᵥ lower x *ᵥ g'| ≤ 2*ε := by
  have ha := lower_limit x h₁ (g := g) (by simp [hg]) he zero_le_one
  have hb := lower_limit x (f := f') (by simp [hf]) h₂ zero_le_one he
  rw [sub_dotProduct] at ha
  rw [Matrix.mulVec_sub,dotProduct_sub] at hb
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem aligned.density_error (h : aligned (B.ket i) (C.ket j) ε) (he : 0 ≤ ε) (x : I) :
    |density B x i-density C x j| ≤ 2*ε := by
  have h' := h.diagonal (F := fun m => pop m x)
    (fun m => by unfold pop; split <;> norm_num) zero_le_one he
  rwa [density,density,hop,occupied,← mul_one (2*ε)]

theorem unit_abs {d : ℝ} (h : d^2 = 1) : |d| = 1 :=
  (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,h,one_pow])

theorem aligned.source_error (hi : aligned (B.ket i) (C.ket k) ε)
    (hj : aligned (B.ket j) (C.ket l) ε) (he : 0 ≤ ε) (x : I) :
    |source B x i j ^ 2-source C x k l ^ 2| ≤ 4*ε := by
  obtain ⟨σ,hσ,hd⟩ := hi
  obtain ⟨τ,hτ,hf⟩ := hj
  have h := lower_change x ((sign_norm hσ _).trans (C.normal k)) (B.normal j) he hd hf
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← C.element,
    ← B.element] at h
  let y := σ*(τ*source C x k l)
  have hy : y^2 = source C x k l^2 := by simp [y,mul_pow,hσ,hτ]
  have hy' : |y| ≤ 1 := by simpa [y,abs_mul,unit_abs hσ,unit_abs hτ] using source_le C x k l
  have ht : |source B x i j+y| ≤ 2 := by
    linarith only [abs_add_le (source B x i j) y,source_le B x i j,hy']
  rw [← hy, sq_sub_sq,abs_mul]
  change |source B x i j-y| ≤ 2*ε at h
  exact (mul_le_mul ht h (abs_nonneg _) (by norm_num)).trans (by linarith)

end DirtyBH.Res
