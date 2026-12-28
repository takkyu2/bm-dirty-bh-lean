module

public import DirtyBH.Propagation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.FacePin

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res Mobility
variable {A X Y : Mat I} {v : I → ℝ} {d : I → I → ℕ}

def state (H : Mat I) (β : ℝ) (A : Mat I) := trace (heat H β * A) / part H β

theorem state_one (hp : 0 < part H β) : state H β 1 = 1 := by
  rw [state,mul_one]
  exact div_self hp.ne'

theorem state_add (A X : Mat I) :
    state H β (A+X) = state H β A + state H β X := by
  simp only [state,mul_add,trace_add,add_div]

theorem state_sub (A X : Mat I) :
    state H β (A-X) = state H β A - state H β X := by
  simp only [state,mul_sub,trace_sub,sub_div]

theorem state_scale (a : ℝ) (A : Mat I) :
    state H β (a • A) = a * state H β A := by
  simp only [state,mul_smul_comm,trace_smul,smul_eq_mul,mul_div_assoc]

theorem state_sum {α : Type} [Fintype α] (f : α → Mat I) :
    state H β (∑ i, f i) = ∑ i, state H β (f i) := by
  simp only [state,Finset.mul_sum,trace_sum,Finset.sum_div]

theorem state_nn (hh : NN (heat H β)) (hp : 0 < part H β) (hA : NN A) :
    0 ≤ state H β A :=
  div_nonneg (hh.mul hA).tr hp.le

theorem state_rev (hs : Hᵀ = H) (A : Mat I) : state H β Aᵀ = state H β A := by
  rw [state,state,← trace_transpose,transpose_mul,transpose_transpose,heat_symm hs,trace_mul_comm]

theorem state_rho (v : I → ℝ) (μ β : ℝ) (J : I → I → ℝ) (i : I) :
    state (ham v μ J) β (hop i i) = Pressure.rho J β i μ v := by
  rw [Pressure.rho,green,rawG,sub_self,heat_zero,one_mul,mul_assoc,trace_mul_comm (lower i),state,hop,mul_assoc]

theorem state_gram (B : Basis H) (hp : 0 < part H β) (X : Mat I) :
    0 ≤ state H β (Xᵀ*X) := by
  unfold state
  rw [trace_form B.form]
  refine div_nonneg (sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le ?_) hp.le
  change 0 ≤ rotate B.U (Xᵀ * X) i i
  rw [rotate_mul,rotate_trans B.orth,Matrix.mul_apply]
  exact sum_nonneg (fun j _ => mul_self_nonneg _)

theorem state_cross (B : Basis H) (hp : 0 < part H β) (hs : Hᵀ = H)
    (X Y : Mat I) (a : ℝ) :
    2*a*state H β (Xᵀ*Y) ≤ state H β (Xᵀ*X) + a^2*state H β (Yᵀ*Y) := by
  have h := state_gram B hp (X - a • Y)
  have hr : state H β (Yᵀ*X) = state H β (Xᵀ*Y) := by
    simpa only [transpose_mul,transpose_transpose] using state_rev (β := β) hs (Xᵀ*Y)
  simp only [transpose_sub,transpose_smul,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,
    state_sub,state_scale,hr] at h
  linarith only [h]

private theorem gap_weight {a b D : ℝ} (hb : 1 ≤ β) (ha : |a| ≤ D)
    (hc : |b| ≤ D) (hab : a ≤ b) :
    (Real.exp (-β*a)+Real.exp (-β*b))*(b-a)^2 ≤
      (2*D+2)*(Real.exp (-β*a)-Real.exp (-β*b))*(b-a) := by
  have hg : 0 ≤ b-a := sub_nonneg.mpr hab
  have hk : (b-a+1)*Real.exp (-β*b) ≤ Real.exp (-β*a) := by
    calc
      _ ≤ Real.exp (β*(b-a))*Real.exp (-β*b) := by
        gcongr
        exact le_trans (by nlinarith) (Real.add_one_le_exp _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hl : 0 ≤ Real.exp (-β*a)-Real.exp (-β*b) := by
    nlinarith only [hk,mul_nonneg hg (Real.exp_pos (-β*b)).le]
  rw [sq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hg
  linarith only [hk,mul_le_mul_of_nonneg_right
    (show b-a ≤ 2*D by linarith [(abs_le.mp ha).1,(abs_le.mp hc).2]) hl]

private theorem all_weights {a b D : ℝ} (hb : 1 ≤ β) (ha : |a| ≤ D) (hc : |b| ≤ D)
    (x : ℝ) :
    Real.exp (-β*a)*(x*(b-a))^2 + Real.exp (-β*b)*(x*(b-a))^2 ≤
      (2*D+2)*(Real.exp (-β*a)*(x*(b-a)*x)-Real.exp (-β*b)*(x*(b-a)*x)) := by
  rcases le_total a b with h|h
  · linarith only [mul_le_mul_of_nonneg_right (gap_weight hb ha hc h) (sq_nonneg x)]
  · linarith only [mul_le_mul_of_nonneg_right (gap_weight hb hc ha h) (sq_nonneg x)]

def speed (H X : Mat I) := X*H-H*X

theorem speed_rot (B : Basis H) (X : Mat I) (i j : Conf I) :
    rotate B.U (speed H X) i j = rotate B.U X i j * (B.e j-B.e i) := by
  have h : rotate B.U H = diagonal B.e := by rw [rotate,B.left]; simp [mul_assoc]
  have h' (M N : Mat I) : rotate B.U (M-N) = rotate B.U M - rotate B.U N := by
    rw [rotate,mul_sub,sub_mul]; rfl
  rw [speed,h',rotate_mul,rotate_mul,h,Matrix.sub_apply,mul_diagonal,diagonal_mul]
  ring

private theorem trace_right (B : Basis H) (β : ℝ) (X Y : Mat I) :
    trace (heat H β * (X*Yᵀ)) = ∑ i, ∑ j,
      Real.exp (-β*B.e i)*(rotate B.U X i j * rotate B.U Y i j) := by
  rw [trace_form B.form]
  refine sum_congr rfl fun i _ => ?_
  change _ * rotate B.U (X*Yᵀ) i i = _
  rw [rotate_mul,rotate_trans B.orth,Matrix.mul_apply,Finset.mul_sum]
  rfl

private theorem trace_left (B : Basis H) (β : ℝ) (X Y : Mat I) :
    trace (heat H β * (Yᵀ*X)) = ∑ i, ∑ j,
      Real.exp (-β*B.e j)*(rotate B.U X i j * rotate B.U Y i j) := by
  rw [trace_form B.form,sum_comm (f := fun i j =>
    Real.exp (-β*B.e j)*(rotate B.U X i j * rotate B.U Y i j))]
  refine sum_congr rfl fun i _ => ?_
  change _ * rotate B.U (Yᵀ*X) i i = _
  rw [rotate_mul,rotate_trans B.orth,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [transpose_apply,mul_comm (rotate _ Y _ _)]

/-- A finite spectral width turns a thermal double commutator into an
upper bound for the second energy moment of a local operation. -/
theorem double_comm (B : Basis H) {D : ℝ} (hD : ∀ i, |B.e i| ≤ D)
    (hb : 1 ≤ β) (hp : 0 < part H β) (X : Mat I) :
    let C := speed H X
    state H β (C*Cᵀ+Cᵀ*C) ≤ (2*D+2)*state H β (C*Xᵀ-Xᵀ*C) := by
  dsimp only
  rw [state,state,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [mul_add,trace_add,mul_sub,trace_sub,trace_right B,trace_left B,trace_right B,trace_left B,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [speed_rot B,← sq]
  exact all_weights hb (hD i) (hD j) _

end DirtyBH.FacePin
