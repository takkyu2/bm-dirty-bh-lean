module

public import DirtyBH.Geometry
public import DirtyBH.Number

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

theorem diagonal_case (v : I → ℝ) (μ : ℝ) : ham v μ 0 = diagonal (diagE v μ) := by
  simp [ham]

theorem atomic_heat (v : I → ℝ) (μ u : ℝ) :
    heat (ham v μ 0) u = diagonal (fun m => Real.exp (-u * diagE v μ m)) := by
  rw [heat,diagonal_case,← diagonal_smul,exp_diag]
  rfl

theorem local_diff {i : I} {m n : Conf I} (h : lower i m n ≠ 0)
    (v : I → ℝ) (μ : ℝ) : diagE v μ n = diagE v μ m + (v i - μ) := by
  obtain ⟨hm,rfl⟩ : m i = false ∧ n = Function.update m i true := by
    by_contra e
    exact h (by simp [lower,e])
  unfold diagE
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_univ i)]
  have e : (∑ j ∈ univ.erase i, (v j - μ) * pop (Function.update m i true) j) =
      ∑ j ∈ univ.erase i, (v j - μ) * pop m j :=
    sum_congr rfl fun j hj => by simp [pop,(mem_erase.mp hj).1]
  rw [e]
  simp [pop,hm,add_comm]

theorem atomic_shift (v : I → ℝ) (μ u : ℝ) (i : I) :
    lower i * heat (ham v μ 0) u =
      Real.exp (-u * (v i - μ)) • (heat (ham v μ 0) u * lower i) := by
  ext m n
  rw [atomic_heat,mul_diagonal,Matrix.smul_apply,diagonal_mul,smul_eq_mul]
  by_cases h : lower i m n = 0
  · simp [h]
  · rw [local_diff h,mul_add,Real.exp_add]; ring

def atom (v : I → ℝ) (μ β : ℝ) (i : I) (u : ℝ) := green (ham v μ 0) β u i i

theorem atom_range (v : I → ℝ) (μ : ℝ) (i : I) {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) :
    atom v μ β i u ∈ Set.Icc (0:ℝ) 1 :=
  green_range v μ (J := 0) (fun _ _ => le_rfl) (fun _ _ => rfl) hu hb i i

theorem atomic_formula (v : I → ℝ) (μ β u : ℝ) (i : I) :
    atom v μ β i u = Real.exp ((μ - v i)*u) * atom v μ β i 0 := by
  unfold atom green rawG
  rw [mul_assoc (heat _ (β-u)) (lower i),atomic_shift,
    Matrix.mul_smul,← mul_assoc,heat_mul,sub_add_cancel,
    Matrix.smul_mul,trace_smul,smul_eq_mul,sub_zero,heat_zero,mul_one,
    show -u * (v i-μ) = (μ-v i)*u by ring, mul_div_assoc]

theorem atom_ends (v : I → ℝ) (μ : ℝ) (hb : 0 ≤ β) (i : I) :
    atom v μ β i 0 + atom v μ β i β = 1 := by
  unfold atom green
  rw [← add_div,raw_ends,div_self (part_pos v μ (J := 0) (fun _ _ => le_rfl) hb).ne']

theorem atom_reverse (v : I → ℝ) (μ β u : ℝ) (i : I) :
    atom v μ β i u = Real.exp ((v i - μ)*(β-u)) * atom v μ β i β := by
  rw [atomic_formula v μ β u,atomic_formula v μ β β,← mul_assoc,← Real.exp_add,
    show (v i - μ)*(β-u)+(μ-v i)*β=(μ-v i)*u by ring]

theorem atom_susc (v : I → ℝ) (μ : ℝ) (hb : 0 ≤ β) (i : I) :
    |v i - μ| * susc (ham v μ 0) β i i ≤ 1 := by
  by_cases h : μ - v i = 0
  · rw [show v i - μ = 0 by linarith,abs_zero,zero_mul]
    exact zero_le_one
  have he : (μ-v i) * susc (ham v μ 0) β i i = atom v μ β i β - atom v μ β i 0 := by
    change (μ-v i) * (∫ u in (0:ℝ)..β, atom v μ β i u) = _
    have ht : atom v μ β i = fun u => Real.exp ((μ-v i)*u) * atom v μ β i 0 :=
      funext (fun u => atomic_formula v μ β u i)
    rw [ht,intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_mul_left _ h,
      integral_exp,smul_eq_mul]
    simp only [mul_zero,Real.exp_zero,one_mul]
    field_simp
  rw [abs_sub_comm]
  refine le_trans (le_abs_self (|μ - v i| * susc (ham v μ 0) β i i)) ?_
  rw [abs_mul,abs_abs,← abs_mul,he,abs_le]
  have h₀ := atom_range v μ i (le_refl 0) hb
  have h₁ := atom_range v μ i hb le_rfl
  constructor <;> linarith [h₀.1,h₀.2,h₁.1,h₁.2]

omit [Fintype I] in
theorem single_J {i : I} (h : J i i = 0) : restrictJ {i} J = 0 := by
  funext x y
  simp only [restrictJ,mem_singleton,Pi.zero_apply]
  split
  · next hxy => rw [hxy.1,hxy.2,h]
  · rfl

end DirtyBH.Pressure
