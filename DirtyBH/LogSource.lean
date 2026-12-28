module

public import DirtyBH.Motion

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {F : ℝ → Mat I} {D : ∀ z, Basis (F z)} {a : ℝ} {x : I} {l : ℝ → Conf I}

variable {i j : ℝ → Conf I}

theorem derive_log (hf : shiftAt F x a) (hi : Branch D i a) (hj : Branch D j a)
    (hs : source (D a) x (i a) (j a) ≠ 0) :
    HasDerivAt (fun z => Real.log (source (D z) x (i z) (j z)))
      (flow (D a) x (i a) (j a) / source (D a) x (i a) (j a)) a := by
  have hd := (derive_signed hf hi hj).log (by rwa [signed_base])
  rwa [log_signed,signed_base] at hd

section
variable {v : I → ℝ} {r s : Conf I} {B : Basis H}

def Basis.move (C : Basis (ham v μ J)) (u : ℝ) : Basis (ham v (μ+u) J) :=
  ⟨C.U,fun i => C.e i - u*C.q i,C.q,C.orth,C.tilt u,C.sector⟩

theorem occ_charge (B : Basis H) (x : I) (h : occ B x r s ≠ 0) : B.q r = B.q s := by
  have hn : jump 0 (hop x x) := by
    rw [hop,occupied]
    intro m n he
    by_cases hm : m = n
    · simp [hm]
    simp [diagonal_apply_ne _ hm] at he
  exact sub_eq_zero.mp (B.jump_rot hn h)

@[simp] theorem moved_tangent (C : Basis (ham v μ J)) (u : ℝ) (x : I) (r s : Conf I) :
    tangent (C.move u) x r s = tangent C x r s := by
  change occ C x r s / (C.e r-u*C.q r-(C.e s-u*C.q s)) = _
  by_cases h : occ C x r s = 0
  · simp [tangent,h]
  rw [occ_charge C x h,sub_sub_sub_cancel_right]
  rfl

theorem moved_flow (C : Basis (ham v μ J)) (u : ℝ) (x : I) (r s : Conf I) :
    flow (C.move u) x r s = flow C x r s := by
  simp only [flow,moved_tangent]
  rfl

theorem Cross.flow_eq (h : Cross B r s) (x : I) :
    flow B x r s / source B x r s = -slopeCost B x r s := by
  unfold flow slopeCost integralCost
  dsimp only
  rw [← neg_div,neg_add,add_comm]
  congr 1
  congr 1
  · rw [← add_sum_erase univ _ (mem_univ s)]
    simp only [tangent,sub_self,div_zero,mul_zero,zero_add,← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by
      unfold plusW above
      rw [h.eq,← neg_sub (B.e k) (B.e r),div_neg,mul_neg,← mul_div_assoc,
        mul_comm (source B x r k)]
  · rw [← add_sum_erase univ _ (mem_univ r)]
    simp only [tangent,sub_self,div_zero,zero_mul,zero_add,← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by
      unfold minusW above
      rw [← neg_sub (B.e k) (B.e r),div_neg,neg_mul,div_mul_eq_mul_div]
end

variable {v : ℝ → I → ℝ} {D' : ∀ z, Basis (ham (v z) μ J)} {u : ℝ}

theorem derive_around (hf : shiftAt (fun z => ham (v z) μ J) x a)
    (hi : Branch D' i a) (hj : Branch D' j a)
    (hs : source (D' a) x (i a) (j a) ≠ 0)
    (h : Cross ((D' a).move u) (i a) (j a)) :
    HasDerivAt (fun z => Real.log (source (D' z) x (i z) (j z)))
      (-slopeCost ((D' a).move u) x (i a) (j a)) a := by
  rw [← h.flow_eq,moved_flow]
  exact derive_log hf hi hj hs

end DirtyBH.Res
