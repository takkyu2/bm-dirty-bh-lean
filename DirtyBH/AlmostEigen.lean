module

public import DirtyBH.CutResidual

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {f : Vec I} {K : Mat I} {B : Basis H} {C : Basis K}
    {E q d a δ : ℝ} {i j : Conf I}

/-- Squared spectral error against a target Hamiltonian. -/
def almost (B : Basis H) (f : Vec I) (E δ : ℝ) :=
  ∑ k, (B.e k-E)^2 * mode B f k^2 ≤ δ^2

theorem Basis.mode_mul (B : Basis H) (f : Vec I) (i : Conf I) :
    mode B (H *ᵥ f) i = B.e i * mode B f i := by
  rw [mode,dotProduct_mulVec,← mulVec_transpose,B.symmetric,B.eigen,smul_dotProduct,
    smul_eq_mul]
  rfl

theorem almost_iff (B : Basis H) (f : Vec I) (E δ : ℝ) :
    almost B f E δ ↔ residual H E f ⬝ᵥ residual H E f ≤ δ^2 := by
  rw [← mode_norm B,almost]
  have h (k) : mode B (residual H E f) k = (B.e k-E)*mode B f k := by
    rw [residual,mode,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_mul]
    exact congrArg (· - E * mode B f k) (B.mode_mul f k)
  simp only [h,mul_pow]

theorem almost.near (h : almost B f E δ) (hf : inSector f q) (hn : f ⬝ᵥ f = 1)
    (hδ : 0 ≤ δ) : ∃ k, B.q k = q ∧ |B.e k-E| ≤ δ := by
  by_contra! he
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, mode B f i^2 ≠ 0 by rw [mode_norm,hn]; norm_num)
  have hh (i) (hi : mode B f i^2 ≠ 0) : δ^2 < (B.e i-E)^2 := by
    rw [← sq_abs (B.e i-E)]
    exact pow_lt_pow_left₀ (he i (mode_sector hf (by intro ht; simp [ht] at hi))) hδ (by decide)
  apply h.not_gt
  calc
    δ^2 = ∑ i, δ^2 * mode B f i^2 := by rw [← mul_sum,mode_norm,hn,mul_one]
    _ < _ := by
      apply sum_lt_sum
      · intro i _
        by_cases h' : mode B f i^2 = 0
        · simp [h']
        exact mul_le_mul_of_nonneg_right (hh i h').le (sq_nonneg _)
      · exact ⟨k,mem_univ k,mul_lt_mul_of_pos_right (hh k hk) (lt_of_le_of_ne (sq_nonneg _) hk.symm)⟩

theorem almost.weight (h : almost B f E δ) (hf : inSector f q) (hn : f ⬝ᵥ f = 1)
    (hd : 0 < d) (ha : δ^2 ≤ d^2*a)
    (S : Finset (Conf I)) (he : ∀ k, B.q k = q → k ∉ S → d ≤ |B.e k-E|) :
    1-a ≤ ∑ k ∈ S, mode B f k ^ 2 := by
  have hh : d^2*(∑ k ∈ Sᶜ, mode B f k^2) ≤ d^2*a := by
    rw [mul_sum]
    refine le_trans ?_ (h.trans ha)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ Sᶜ)
      (fun _ _ _ => by positivity))
    · refine sum_le_sum fun k hk => ?_
      by_cases hx : mode B f k = 0
      · simp [hx]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs (B.e k-E)]
      exact pow_le_pow_left₀ hd.le (he k (mode_sector hf hx) (mem_compl.mp hk)) _
  have hw := sum_add_sum_compl S (fun k => mode B f k^2)
  rw [mode_norm,hn] at hw
  linarith only [hw,le_of_mul_le_mul_left hh (sq_pos_of_pos hd)]

end DirtyBH.Res
