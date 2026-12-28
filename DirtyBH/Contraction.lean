module

public import DirtyBH.Bits

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Mobility

open HC Wire Scale Pressure Optics Neutral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u s : ℝ} {d : I → I → ℕ} {v : I → ℝ}


open Charge
variable {X Y : Mat I}

def Step (X : Mat I) : Prop :=
  NN X ∧ NN (1 - X * Xᵀ) ∧ NN (1 - Xᵀ * X)

theorem Step.rev (h : Step X) : Step Xᵀ := by
  rw [Step,transpose_transpose]
  exact ⟨fun i j => h.1 j i,h.2.2,h.2.1⟩

theorem step_lower (i : I) : Step (lower i) := by
  have h := anticom i
  exact ⟨lower_nn i,by rw [← h,add_sub_cancel_left]; exact (upper_nn i).mul (lower_nn i),
    by rw [← h,add_sub_cancel_right]; exact (lower_nn i).mul (upper_nn i)⟩

theorem Step.front (hx : Step X) (hy : Step Y) :
    NN (1 - X * Y * (X * Y)ᵀ) := by
  have h := hx.2.1.add ((hx.1.mul hy.2.1).mul hx.rev.1)
  rw [Matrix.mul_sub,mul_one,Matrix.sub_mul,sub_add_sub_cancel] at h
  simpa only [transpose_mul,Matrix.mul_assoc] using h

theorem Step.mul (hx : Step X) (hy : Step Y) : Step (X * Y) := by
  refine ⟨hx.1.mul hy.1,hx.front hy,?_⟩
  simpa only [← transpose_mul,transpose_transpose] using hy.rev.front hx.rev

theorem step_hop (i j : I) : Step (hop i j) := (step_lower i).rev.mul (step_lower j)

theorem step_zero (hn : NN (heat H β)) (hx : Step X) :
    corr H X β 0 ≤ part H β := by
  have h := (hn.mul hx.2.1).tr
  rw [Matrix.mul_sub,mul_one,trace_sub,sub_nonneg] at h
  rw [corr,sub_zero,heat_zero,mul_one,mul_assoc]
  exact h

theorem step_corr (h : Hᵀ = H) (hn : NN (heat H β)) (hu : 0 ≤ u) (hb : u ≤ β)
    (hx : Step X) : corr H X β u ≤ part H β := by
  rcases (hu.trans hb).eq_or_lt with he|he
  · rw [le_antisymm (hb.trans_eq he.symm) hu]
    exact step_zero hn hx
  have hq : 0 ≤ u/β := by positivity
  have hq' : 0 ≤ 1-u/β := sub_nonneg.mpr ((div_le_one he).mpr hb)
  have hc := corr_convex h X β hq' hq (sub_add_cancel _ _) 0 β
  rw [mul_zero,zero_add,div_mul_cancel₀ _ he.ne'] at hc
  have h₁ := step_zero hn hx.rev
  rw [corr_rev,sub_zero] at h₁
  exact hc.trans ((add_le_add (mul_le_mul_of_nonneg_left (step_zero hn hx) hq')
    (mul_le_mul_of_nonneg_left h₁ hq)).trans_eq (by ring))

theorem cs_pair (h : Hᵀ = H) (β u : ℝ) (X Y : Mat I) :
    trace (strand H X β u * (strand H Yᵀ β u)ᵀ) = raw H β u X Y := by
  unfold strand raw
  rw [transpose_mul,transpose_mul,transpose_transpose,heat_symm h,heat_symm h]
  simp only [← mul_assoc]
  rw [trace_mul_comm _ (heat H ((β-u)/2))]
  simp only [← mul_assoc,heat_mul,add_halves]
  rw [mul_assoc _ (heat _ (u/2)) (heat _ (u/2)),heat_mul,add_halves]

theorem pair_nn (hn : NN (heat H (β-u))) (hn' : NN (heat H u)) (hp : 0 < part H β)
    (hx : NN X) (hy : NN Y) : 0 ≤ paired H β u X Y :=
  div_nonneg (((hn.mul hx).mul hn').mul hy).tr hp.le

theorem step_bound (h : Hᵀ = H) (hn : NN (heat H β)) (hp : 0 < part H β)
    (hu : 0 ≤ u) (hb : u ≤ β) (hx : Step X) (hy : Step Y) :
    paired H β u X Y ≤ 1 := by
  have hc := cs_trace (strand H X β u) (strand H Yᵀ β u) 1
  rw [cs_pair h,split_corr h,split_corr h,add_self_div_two] at hc
  change raw H β u X Y / part H β ≤ 1
  rw [div_le_one hp]
  linarith only [hc,step_corr h hn hu hb hx,step_corr h hn hu hb hy.rev]

end DirtyBH.Mobility
