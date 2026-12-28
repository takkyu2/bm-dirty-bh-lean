module

public import DirtyBH.Schwarz

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.HC

open Wire
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}


/-- Number operator in the original occupation basis. -/
def mass (m : Conf I) : ℝ := ∑ i, pop m i

def total (I : Type) [Fintype I] [DecidableEq I] : Mat I := diagonal mass

def fugacity (I : Type) [Fintype I] [DecidableEq I] (r : ℝ) : Mat I :=
  diagonal (fun m => Real.exp (r * mass m))

def mean (H : Mat I) (β : ℝ) :=
  (∑ m, mass m * heat H β m m) / part H β

omit [DecidableEq I] in
theorem mass_int (m : Conf I) : ∃ k : ℤ, mass m = k := by
  refine ⟨∑ i, if m i then (1 : ℤ) else 0, ?_⟩
  simp [mass,pop]

theorem mass_lower {i : I} {m n : Conf I} (h : lower i m n ≠ 0) :
    mass n = mass m + 1 := by
  obtain ⟨hm,rfl⟩ : m i = false ∧ n = Function.update m i true := by
    by_contra e
    exact h (by simp [lower,e])
  unfold mass
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (pop m) (mem_univ i)]
  have e : ∑ j ∈ univ.erase i, pop (Function.update m i true) j = ∑ j ∈ univ.erase i, pop m j :=
    sum_congr rfl fun j hj => by simp [pop,(mem_erase.mp hj).1]
  rw [e]
  simp [pop,hm,add_comm]

theorem charge_comm (i : I) :
    lower i * total I = total I * lower i + lower i := by
  ext m n
  rw [total,Matrix.add_apply,diagonal_mul,mul_diagonal]
  by_cases h : lower i m n = 0
  · simp [h]
  · rw [mass_lower h]; ring

theorem hop_comm (i j : I) : Commute (total I) (hop i j) := by
  have h := congrArg Matrix.transpose (charge_comm i)
  simp only [transpose_mul,transpose_add,show (total I)ᵀ = total I from diagonal_transpose _] at h
  unfold Commute SemiconjBy hop
  rw [← mul_assoc,h,add_mul,mul_assoc,mul_assoc,charge_comm,mul_add]

theorem charge_ham (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) :
    Commute (total I) (ham v μ J) := by
  apply Commute.sub_right
  · simp [Commute,SemiconjBy,total,diagonal_mul_diagonal,mul_comm]
  · exact Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
      (hop_comm i j).smul_right _

theorem tilt_ham (v : I → ℝ) (μ δ : ℝ) (J : I → I → ℝ) :
    ham v (μ+δ) J = ham v μ J - δ • total I := by
  have h : diagonal (diagE v (μ+δ)) = diagonal (diagE v μ) - δ • total I := by
    rw [total,← diagonal_smul,diagonal_sub]
    refine congrArg diagonal (funext fun m => ?_)
    simp only [diagE,mass,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [ham,ham,h,sub_right_comm]

theorem exp_diag {α : Type} [DecidableEq α] [Fintype α] (f : α → ℝ) :
    NormedSpace.exp (diagonal f) = diagonal (fun a => Real.exp (f a)) := by
  rw [Matrix.exp_diagonal,Real.exp_eq_exp_ℝ]
  refine congrArg diagonal (funext fun a => ?_)
  exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : α => ℝ) a) (continuous_apply a) f

theorem fug_eq (r : ℝ) : fugacity I r = NormedSpace.exp (r • total I) := by
  rw [total,← Matrix.diagonal_smul,exp_diag]
  rfl

theorem fug_add (r s : ℝ) : fugacity I r * fugacity I s = fugacity I (r+s) := by
  simp [fugacity,diagonal_mul_diagonal,add_mul,Real.exp_add]

theorem lower_fug (r : ℝ) (i : I) :
    lower i * fugacity I r = Real.exp r • (fugacity I r * lower i) := by
  ext m n
  rw [fugacity,Matrix.smul_apply,mul_diagonal,diagonal_mul,smul_eq_mul]
  by_cases h : lower i m n = 0
  · simp [h]
  · rw [mass_lower h,mul_add,mul_one,Real.exp_add]; ring

open scoped Matrix.Norms.Operator

theorem tilt_heat (v : I → ℝ) (μ δ : ℝ) (J : I → I → ℝ) (u : ℝ) :
    heat (ham v (μ+δ) J) u = fugacity I (u*δ) * heat (ham v μ J) u := by
  rw [heat,tilt_ham,smul_sub]
  rw [fug_eq,heat]
  rw [← Matrix.exp_add_of_commute _ _ (((charge_ham v μ J).smul_left _).smul_right _)]
  simp [sub_eq_add_neg,smul_smul,add_comm]

theorem heat_fug (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (u r : ℝ) :
    heat (ham v μ J) u * fugacity I r = fugacity I r * heat (ham v μ J) u := by
  rw [fug_eq]
  exact (((charge_ham v μ J).smul_left _).smul_right _).exp.symm.eq

def sourceMat (H : Mat I) (β u : ℝ) (x y : I) :=
  heat H (β-u) * lower y * heat H u * (lower x)ᵀ

theorem ins_nn (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) {u β : ℝ}
    (hu : 0 ≤ u) (hb : u ≤ β) (x y : I) : NN (sourceMat (ham v μ J) β u x y) :=
  (((heat_nn v μ hJ (sub_nonneg.mpr hb)).mul (lower_nn y)).mul
    (heat_nn v μ hJ hu)).mul (upper_nn x)

theorem tilt_insert (v : I → ℝ) (μ δ : ℝ) (J : I → I → ℝ)
    (β u : ℝ) (x y : I) :
    sourceMat (ham v (μ+δ) J) β u x y =
      Real.exp (u*δ) • (fugacity I (β*δ) * sourceMat (ham v μ J) β u x y) := by
  rw [sourceMat,sourceMat,tilt_heat,tilt_heat]
  simp only [← mul_assoc]
  rw [mul_assoc _ (lower y),lower_fug,mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
  simp only [← mul_assoc]
  rw [mul_assoc (fugacity I _) (heat _ _),heat_fug,← mul_assoc,fug_add,
    show (β-u)*δ+u*δ = β*δ by ring]

end DirtyBH.HC
