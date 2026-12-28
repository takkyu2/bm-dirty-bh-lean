module

public import DirtyBH.HopRoom

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Mobility

variable {v : I → ℝ} {B : Basis (ham v μ J)} {i j : Conf I} {x y : I} {d D : ℝ}

theorem pair_rot (B : Basis H) (D : ℝ) (L : Mat I) (i j : Conf I) :
    let A := D • (1 : Mat I) - H
    rotate B.U (A*L+L*A) i j = (2*D-B.e i-B.e j)*rotate B.U L i j := by
  have hr : rotate B.U (D • (1 : Mat I) - H) = D • (1 : Mat I) - diagonal B.e := by
    rw [rotate,mul_sub,sub_mul,B.left]
    simp [mul_assoc]
  have hd (A K : Mat I) : rotate B.U (A+K) = rotate B.U A + rotate B.U K := by
    rw [rotate,mul_add,add_mul]; rfl
  dsimp only
  rw [hd,rotate_mul,rotate_mul,hr,sub_mul,mul_sub]
  simp only [smul_mul_assoc,one_mul,mul_smul_comm,mul_one,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,diagonal_mul,mul_diagonal]
  ring

theorem propagate (hi : stays B i d) (hj : stays B j d) (hd : 0 < d)
    (hJ : ∀ a b, 0 ≤ J a b) (hD : ∀ m, diagE v μ m ≤ D) (h : x ≠ y) :
    J y x * |source B x i j| ≤ |2*D-B.e i-B.e j| * |source B y i j| := by
  let A := D • (1 : Mat I) - ham v μ J
  have hn : NN (J y x • lower x) := NN.scale (hJ _ _) (lower_nn x)
  have hr := room hJ hD x y
  have ht : NN (A*lower y+lower y*A - J y x • lower x) := by
    rw [hop_identity h,smul_add,← smul_mul_assoc,← mul_smul_comm,
      add_sub_add_comm,← Matrix.sub_mul,← Matrix.mul_sub]
    exact (hr.mul (lower_nn y)).add ((lower_nn y).mul hr)
  have he := abs_mono hi hj hd hJ hn ht
  have h₁ : rotate B.U (J y x • lower x) = J y x • rotate B.U (lower x) := by
    rw [rotate,mul_smul_comm,smul_mul_assoc]; rfl
  unfold A at he
  rw [h₁,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (hJ _ _),
    pair_rot B D _ i j,abs_mul] at he
  exact he

omit [DecidableEq I] in
theorem diag_bound (hv : ∀ i, |v i| ≤ W) (μ : ℝ) (m : Conf I) :
    |diagE v μ m| ≤ Fintype.card I * (W+|μ|) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => W+|μ|) ?_).trans_eq ?_)
  · intro i _
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans
      ((abs_sub _ _).trans (add_le_add_left (hv i) _))
    unfold pop; split <;> norm_num
  · simp [mul_add]

theorem hop_bound (B : Basis H) (i : Conf I) (x y : I) : |rotate B.U (hop x y) i i| ≤ 1 := by
  rw [hop,rotate_mul,rotate_trans B.orth,Matrix.mul_apply]
  simp only [transpose_apply]
  exact (abs_sum_le_sum_abs _ _).trans (products univ (fun r => source B x r i)
    (fun r => source B y r i) (by rw [source_in]; exact (density_mem _ _ _).2)
      (by rw [source_in]; exact (density_mem _ _ _).2))

theorem Basis.energy_est {dist : I → I → ℕ} (B : Basis (ham v μ J)) (i : Conf I)
    (g : Layout dist J t) (hv : ∀ i, |v i| ≤ W) (hW : 0 ≤ W) :
    |B.e i| ≤ Fintype.card I * (W+|μ|+4*t) := by
  have hd := diag_bounded (diag_bound hv μ) (by positivity) (f := B.ket i) (g := B.ket i)
    (a := 1) (b := 1) (by simp) (by simp) zero_le_one zero_le_one
  rw [one_mul,mul_one,← B.element] at hd
  have ha : rotate B.U (ham v μ J) i i = B.e i := by rw [B.element,B.energy]
  have hh : rotate B.U (ham v μ J) = rotate B.U (diagonal (diagE v μ)) -
      ∑ x, ∑ y, J x y • rotate B.U (hop x y) := by
    simp only [ham,rotate,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,
      mul_smul_comm,smul_mul_assoc]
  rw [← ha,hh,Matrix.sub_apply,mul_add]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine (abs_sub _ _).trans (add_le_add hd ?_)
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 4*t) ?_).trans_eq (by simp))
  intro y _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (g.weight y))
  intro x _
  rw [abs_mul,abs_of_nonneg (g.nn _ _)]
  exact mul_le_of_le_one_right (g.nn _ _) (hop_bound _ _ _ _)

end DirtyBH.Res
