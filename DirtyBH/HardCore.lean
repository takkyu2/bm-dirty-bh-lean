module

public import DirtyBH.Wrap

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.HC

open Wire
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}

def bit (i : I) (b : Bool) : Mat I := fun m n =>
  if m i = b ∧ n = Function.update m i (!b) then 1 else 0

omit [Fintype I] in
theorem bit_inv (m n : Conf I) (i : I) (b : Bool) :
    (m i = b ∧ n = Function.update m i (!b)) ↔ (n i = !b ∧ m = Function.update n i b) := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨by simp,by simp [← h]⟩
  · rintro ⟨h,rfl⟩
    exact ⟨by simp,by simp [← h]⟩

theorem bit_transpose (i : I) (b : Bool) : (bit i b)ᵀ = bit i (!b) := by
  ext m n
  simp only [transpose_apply,bit,bit_inv n m i b,Bool.not_not]

theorem upper_eq (i : I) : (lower i)ᵀ = bit i true := bit_transpose i false

theorem bit_pair (i : I) (b : Bool) :
    bit i b * (bit i b)ᵀ = diagonal (fun m => if m i = b then (1:ℝ) else 0) := by
  ext m n
  rw [Matrix.mul_apply,diagonal_apply]
  by_cases hm : m i = b
  · simp only [transpose_apply,bit,hm,true_and,ite_mul,one_mul,zero_mul,
      sum_ite_eq', mem_univ,↓reduceIte]
    have e : n i = b ∧ Function.update m i (!b) = Function.update n i (!b) ↔ m = n := by
      refine ⟨fun h => funext fun j => ?_,fun h => by subst n; exact ⟨hm,rfl⟩⟩
      by_cases hj : j = i
      · subst j; exact hm.trans h.1.symm
      · simpa [hj] using congrFun h.2 j
    simp [e]
  · simp [bit,hm]

theorem vacuum (i : I) :
    lower i * (lower i)ᵀ = diagonal (fun m => 1 - pop m i) := by
  refine (bit_pair i false).trans (congrArg diagonal ?_)
  funext m
  cases h : m i <;> simp [h,pop]

theorem occupied (i : I) : (lower i)ᵀ * lower i = diagonal (fun m => pop m i) := by
  rw [show (lower i)ᵀ * lower i = (lower i)ᵀ * (lower i)ᵀᵀ by rw [transpose_transpose],
    upper_eq,bit_pair]
  rfl

theorem anticom (i : I) : lower i * (lower i)ᵀ + (lower i)ᵀ * lower i = 1 := by
  rw [vacuum,occupied,diagonal_add]
  simp [diagonal_one]

theorem ham_symm (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, J i j = J j i) :
    (ham v μ J)ᵀ = ham v μ J := by
  simp only [ham,hop,transpose_sub,diagonal_transpose,transpose_sum,transpose_smul,
    transpose_mul,transpose_transpose]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hJ j i]

theorem heat_symm {H : Mat I} (hH : Hᵀ = H) (u : ℝ) : (heat H u)ᵀ = heat H u := by
  rw [heat,← exp_transpose,transpose_smul,hH]

theorem heat_zero (H : Mat I) : heat H 0 = 1 := by simp [heat,NormedSpace.exp_zero]

theorem raw_ends (H : Mat I) (β : ℝ) (i : I) :
    rawG H β 0 i i + rawG H β β i i = part H β := by
  rw [rawG,rawG,sub_self,sub_zero,heat_zero,mul_one,one_mul,
    trace_mul_comm (lower i * heat H β) _,mul_assoc,← mul_assoc (lower i)ᵀ,
    trace_mul_comm ((lower i)ᵀ * lower i) _,← trace_add,← mul_add,anticom,mul_one]
  rfl

end DirtyBH.HC
