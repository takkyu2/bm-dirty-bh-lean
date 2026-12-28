module

public import DirtyBH.Cubic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Mobility

open HC Wire Scale Pressure Optics Neutral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u s : ℝ} {d : I → I → ℕ} {v : I → ℝ}


theorem bit_row (x : I) (b : Bool) (m n : Conf I) :
    bit x b m n = if m x = b then if Function.update m x (!b) = n then 1 else 0 else 0 := by
  by_cases h : m x = b <;> simp [bit,h,eq_comm (a := n)]

theorem bit_mult (x : I) (b : Bool) (A : Mat I) (m n : Conf I) :
    (bit x b * A) m n = if m x = b then A (Function.update m x (!b)) n else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : m x = b <;> simp [bit_row,h]

theorem bit_sq (x : I) (b : Bool) : bit x b * bit x b = 0 := by
  ext m n
  cases b <;> simp [bit_mult,bit]

theorem bit_comm {x y : I} (h : x ≠ y) (b c : Bool) :
    Commute (bit x b) (bit y c) := by
  show bit x b * bit y c = bit y c * bit x b
  ext m n
  rw [bit_mult,bit_mult,bit_row,bit_row,Function.update_of_ne h,Function.update_of_ne h.symm,
    Function.update_comm h.symm]
  split_ifs <;> rfl

theorem separate {i j k l : I} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) : Commute (hop i j) (hop k l) := by
  simp only [hop,upper_eq]
  exact ((bit_comm hik _ _).mul_right (bit_comm hil _ _)).mul_left
    ((bit_comm hjk _ _).mul_right (bit_comm hjl _ _))

theorem lower_sq (i : I) : lower i * lower i = 0 := bit_sq i false

theorem same_from (k : I) {i j : I} (h : j ≠ i) :
    hop k i * hop j i = 0 := by
  have hc : lower i * (lower j)ᵀ = (lower j)ᵀ * lower i :=
    by rw [upper_eq]; exact (bit_comm h.symm false true).eq
  rw [hop,hop,Matrix.mul_assoc,← Matrix.mul_assoc (lower i),hc,Matrix.mul_assoc _ (lower i),
    lower_sq,mul_zero,mul_zero]

theorem hop_pair {i j : I} (h : i ≠ j) :
    hop i j * hop j i = hop i i - hop i i * hop j j := by
  have hc : hop j j * lower i = lower i * hop j j := by
    rw [hop,upper_eq]
    exact ((bit_comm h.symm true false).mul_left (bit_comm h.symm false false)).eq
  have ha : lower j * (lower j)ᵀ = 1 - hop j j :=
    eq_sub_of_add_eq (anticom j)
  change (lower i)ᵀ * lower j * ((lower j)ᵀ * lower i) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (lower j),ha,Matrix.sub_mul,Matrix.one_mul,hc,
    Matrix.mul_sub,← Matrix.mul_assoc]
  rfl

theorem nn_hop (i j : I) : NN (hop i j) := (upper_nn i).mul (lower_nn j)

end DirtyBH.Mobility
