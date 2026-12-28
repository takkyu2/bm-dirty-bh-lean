module

public import DirtyBH.Coordinate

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

theorem Branch.hellmann (hl : Branch D l a) (hf : shiftAt F x a) :
    HasDerivAt (level D l) (density (D a) x (l a)) a := by
  have hc := hl.cont_coords hf (l a)
  have hn : coords D l a a (l a) ≠ 0 := by simp [coords_base]
  have hd := derive_mul_offset (f := fun z => level D l z - level D l a)
    ((hl.cont_row hf (l a)).div hc hn) (sub_self _)
  have hh : HasDerivAt (fun z => level D l z - level D l a) (density (D a) x (l a)) a := by
    simp only [Pi.div_apply,row_base,coords_base,ite_true,div_one] at hd
    apply hd
    filter_upwards [hf.eq D l (l a),hc.eventually_ne hn] with z hz hnz
    rw [← mul_div_assoc,← hz,mul_div_cancel_right₀ _ hnz]
    rfl
  simpa using hh.add_const (level D l a)

variable {i j : ℝ → Conf I}

def signed (D : ∀ z, Basis (F z)) (i j : ℝ → Conf I) (x : I) (a z : ℝ) :=
  ∑ k, ∑ r, coords D i a z k * source (D a) x k r * coords D j a z r

theorem signed_eq (D : ∀ z, Basis (F z)) (i j : ℝ → Conf I) (x : I) (a z : ℝ) :
    signed D i j x a z = phase D i a z * phase D j a z * source (D z) x (i z) (j z) := by
  rw [signed,source,overlap_transform (D a) (D z),Finset.mul_sum]
  exact sum_congr rfl fun k _ => by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun r _ => by unfold coords source; ring

theorem signed_base (D : ∀ z, Basis (F z)) (i j : ℝ → Conf I) (x : I) (a : ℝ) :
    signed D i j x a a = source (D a) x (i a) (j a) := by
  simp [signed,coords_base,ite_mul,mul_ite]

theorem log_signed (D : ∀ z, Basis (F z)) (i j : ℝ → Conf I) (x : I) (a : ℝ) :
    (fun z => Real.log (signed D i j x a z)) =
    (fun z => Real.log (source (D z) x (i z) (j z))) := by
  funext z
  rw [signed_eq]
  unfold phase
  split <;> split <;> simp

def flow (B : Basis H) (x : I) (i j : Conf I) :=
  (∑ k, tangent B x i k * source B x k j) + ∑ r, source B x i r * tangent B x j r

theorem derive_signed (hf : shiftAt F x a) (hi : Branch D i a) (hj : Branch D j a) :
    HasDerivAt (signed D i j x a) (flow (D a) x (i a) (j a)) a := by
  have hd := HasDerivAt.fun_sum fun k (_ : k ∈ univ) => HasDerivAt.fun_sum fun r (_ : r ∈ univ) =>
    ((hi.deriv_coords hf k).mul_const (source (D a) x k r)).mul (hj.deriv_coords hf r)
  simpa [coords_base,ite_mul,mul_ite,sum_add_distrib,flow,signed] using! hd

end DirtyBH.Res
