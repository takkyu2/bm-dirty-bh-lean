module

public import DirtyBH.Word

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Function

def cell (m n : Conf I) : Mat I := fun i j => if i = m then if j = n then 1 else 0 else 0

theorem word.bitOp (i : I) (b : Bool) : word (bit i b) := by
  cases b
  · exact word.leg i false
  · rw [← upper_eq]
    exact word.leg i true

theorem word.pin (n : Conf I) (s : Finset I) :
    word (diagonal (fun m : Conf I => if ∀ i ∈ s, m i = n i then (1:ℝ) else 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (word.unit (I := I))
  | @insert i s _ ih =>
    have hi := (word.bitOp i (n i)).mul (word.bitOp i (!(n i)))
    rw [← bit_transpose,bit_pair] at hi
    have h := hi.mul ih
    rw [diagonal_mul_diagonal] at h
    convert h using 2
    funext m
    simp only [forall_mem_insert]
    split_ifs <;> grind

theorem word.diag (n : Conf I) : word (cell n n) := by
  classical
  convert word.pin n univ using 1
  ext i j
  simp only [diagonal_apply,cell,mem_univ,forall_const,← funext_iff]
  split_ifs <;> grind

theorem bit_cell (i : I) (m n : Conf I) :
    bit i (!(m i)) * cell m n = cell (update m i (!(m i))) n := by
  ext x y
  simp only [Matrix.mul_apply,cell,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  have e : bit i (!(m i)) x m = if x = update m i (!(m i)) then (1:ℝ) else 0 := by
    rw [← bit_transpose i (m i),transpose_apply,bit]
    simp
  rw [e]
  split_ifs <;> rfl

theorem word.change (n : Conf I) (s : Finset I) :
    ∀ m : Conf I, (∀ i ∉ s, m i = n i) → word (cell m n) := by
  induction s using Finset.induction_on with
  | empty =>
    intro m h
    have : m = n := funext fun i => h i (by simp)
    rw [this]
    exact word.diag n
  | @insert i s _ ih =>
    intro m h
    let p := update m i (n i)
    have hp : word (cell p n) := ih p fun j hj => by
      by_cases e : j = i
      · simp [p,e]
      simp [p,e,h j (by simp [e,hj])]
    by_cases he : m i = n i
    · simpa [p,← he] using hp
    have h' := (word.bitOp i (!(p i))).mul hp
    rw [bit_cell] at h'
    have hn : (!(n i)) = m i := by cases h₁ : n i <;> cases h₂ : m i <;> simp_all
    simpa [p,hn] using h'

theorem word.cellOp (m n : Conf I) : word (cell m n) :=
  word.change n univ m (by simp)

end DirtyBH.Res
