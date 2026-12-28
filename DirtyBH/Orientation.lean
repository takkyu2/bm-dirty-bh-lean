module

public import DirtyBH.Rayleigh

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : I → ℝ} {B : Basis (ham v μ J)} {i j k : Conf I} {d : ℝ}

theorem stays.orient (h : stays B j d) (hd : 0 < d) (hJ : ∀ a b, 0 ≤ J a b) :
    let s := mode B (absolute (B.ket j)) j
    s^2 = 1 ∧ absolute (B.ket j) = s • B.ket j := by
  have ha := h.ray (B.fixed j).abs
  have hb := abs_energy (v := v) (μ := μ) hJ (B.ket j)
  rw [abs_norm,B.normal] at ha
  rw [B.energy] at hb
  have hh := mode_one B (absolute (B.ket j)) j
  rw [abs_norm,B.normal] at hh
  have he := le_antisymm hh (le_of_mul_le_mul_left (by linarith only [ha,hb]) hd)
  refine ⟨he,sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_)⟩
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,abs_norm,B.normal,dotProduct_smul,
    smul_dotProduct,smul_dotProduct,dotProduct_smul,B.normal,
    dotProduct_comm (absolute (B.ket j)) (B.ket j)]
  simp only [smul_eq_mul,mode] at he ⊢
  linarith only [he]

theorem abs_vector (h : stays B j d) (hd : 0 < d) (hJ : ∀ a b, 0 ≤ J a b) (f : Vec I) :
    ∑ m, |B.ket j m * f m| = |mode B (absolute f) j| := by
  obtain ⟨hs,he⟩ := h.orient hd hJ
  have h' : |mode B (absolute (B.ket j)) j| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,hs,Real.sqrt_one]
  have ha : ∑ m, |B.ket j m * f m| = absolute (B.ket j) ⬝ᵥ absolute f := by
    simp [dotProduct,absolute,abs_mul]
  rw [← abs_of_nonneg (sum_nonneg (s := univ) (f := fun m => |B.ket j m * f m|)
    (fun _ _ => abs_nonneg _)),ha,he,smul_dotProduct,smul_eq_mul,abs_mul,h',one_mul]
  rfl

end DirtyBH.Res
