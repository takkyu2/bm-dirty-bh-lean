module

public import DirtyBH.Kubo

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


open scoped Matrix.Norms.Operator

def field (f : I → ℝ) : Mat I := diagonal (diagE f 0)
def grad (f : I → ℝ) (i j : I) := f i - f j

theorem field_lower (f : I → ℝ) {i : I} {m n : Conf I} (h : lower i m n ≠ 0) :
    diagE f 0 n = diagE f 0 m + f i := by
  obtain ⟨hm,rfl⟩ : m i = false ∧ n = Function.update m i true := by
    by_contra e
    exact h (by simp [lower,e])
  simp only [diagE,sub_zero]
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => f j * pop m j) (mem_univ i)]
  have e : ∑ j ∈ univ.erase i, f j * pop (Function.update m i true) j =
      ∑ j ∈ univ.erase i, f j * pop m j :=
    sum_congr rfl fun j hj => by simp [pop,(mem_erase.mp hj).1]
  rw [e]
  simp [pop,hm,add_comm]

theorem field_comm (f : I → ℝ) (i : I) :
    lower i * field f = field f * lower i + f i • lower i := by
  ext m n
  rw [field,Matrix.add_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases h : lower i m n = 0
  · simp [h]
  · rw [field_lower f h]; ring

theorem field_hop (f : I → ℝ) (i j : I) :
    field f * hop i j - hop i j * field f = grad f i j • hop i j := by
  have h := congrArg Matrix.transpose (field_comm f i)
  simp only [transpose_mul,transpose_add,transpose_smul,
    show (field f)ᵀ = field f from diagonal_transpose _] at h
  rw [hop,grad,← mul_assoc,h,add_mul,smul_mul_assoc,mul_assoc,mul_assoc _ (lower j),
    field_comm,mul_add,mul_smul_comm,sub_smul]
  abel

theorem continuity_eq (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (f : I → ℝ) :
    ham v μ J * field f - field f * ham v μ J = flow J (grad f) := by
  have hc : diagonal (diagE v μ) * field f = field f * diagonal (diagE v μ) := by
    simp [field,diagonal_mul_diagonal,mul_comm]
  rw [ham,sub_mul,mul_sub,hc,sub_sub_sub_cancel_left]
  simp only [flow,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib,mul_smul_comm,
    smul_mul_assoc,← smul_sub,field_hop,smul_smul]

theorem paired_ct (H X Y : Mat I) (β : ℝ) :
    Continuous (fun u => paired H β u X Y) := by
  have hc : Continuous (heat H) := (exp_cont H).comp continuous_id.neg
  exact ((((hc.comp (continuous_const.sub continuous_id)).mul continuous_const).mul
    hc).mul continuous_const).matrix_trace.div_const _

theorem paired_deriv (H X Y : Mat I) (β u : ℝ) :
    HasDerivAt (fun r => paired H β r X Y) (paired H β u (H*X-X*H) Y) u := by
  have hl := (hasDerivAt_exp_smul_const H (-(β-u))).scomp u
    (((hasDerivAt_id' u).const_sub β).neg)
  have hr := (hasDerivAt_exp_smul_const' H (-u)).scomp u ((hasDerivAt_id' u).neg)
  have hh := tr.hasFDerivAt.comp_hasDerivAt u (((hl.mul_const X).mul hr).mul_const Y)
  refine (hh.div_const (part H β)).congr_deriv ?_
  unfold paired heat
  congr 2
  simp only [Function.comp_apply,neg_neg,one_smul,neg_one_smul,mul_neg,
    Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub,← sub_eq_add_neg]
  rfl

theorem ward (v : I → ℝ) (μ β : ℝ) (J : I → I → ℝ) (f : I → ℝ) (k l : I) :
    let H := ham v μ J
    (∫ u in (0:ℝ)..β, paired H β u (flow J (grad f)) (hop k l)) =
      -(grad f k l) * oneBody H β k l := by
  intro H
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => paired_deriv H (field f) (hop k l) β u)
    ((paired_ct H _ (hop k l) β).intervalIntegrable 0 β)
  rw [show H * field f - field f * H = flow J (grad f) from continuity_eq v μ J f] at h
  rw [h,paired,paired,sub_self,sub_zero,heat_zero,one_mul,mul_one,← sub_div,
    mul_assoc (field f),trace_mul_comm (field f),← trace_sub,mul_assoc,mul_assoc,
    ← mul_sub,← neg_sub (field f * hop k l),field_hop,mul_neg,trace_neg,
    mul_smul_comm,trace_smul,smul_eq_mul,oneBody]
  ring

end DirtyBH.Optics
