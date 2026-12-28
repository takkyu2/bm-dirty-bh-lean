module

public import DirtyBH.FirstLine

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Band Optics
variable {n p : ℕ} {δ : ℝ} {w : Packet p}

def position (a : Bool) (n : ℕ) : Vec (Patch (n+1)) :=
  fun m => dip a n (fun z => pop m (placeAt _ z))

theorem position_le (a : Bool) (n : ℕ) (m : Conf (Patch (n+1))) :
    |position a n m| ≤ budget n := by
  apply dip_le
  intro i
  unfold pop; split <;> norm_num

theorem position_element {A : Mat (Patch (n+1))} (B : Basis A) (a : Bool)
    (j k : Conf (Patch (n+1))) :
    rotate B.U (diagonal (position a n)) j k =
      dip a n (fun z => occ B (placeAt _ z) j k) := by
  simp only [occ,hop,occupied,B.element,dotProduct,mulVec_diagonal,position,dip,
    Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

theorem position_error {a : Bool} {c : Site → ℝ} (hδ : 0 ≤ δ) (hc : ∀ i, |c i| ≤ δ) :
    |dip a n c| ≤ budget n * δ := by
  rcases hδ.eq_or_lt with h|h
  · subst δ
    have he : c = fun _ => 0 := funext fun i => abs_nonpos_iff.mp (hc i)
    simp [dip,he]
  have he : dip a n c = dip a n (fun i => c i / δ) * δ := by
    simp only [dip,sum_mul, mul_assoc, div_mul_cancel₀ _ h.ne']
  rw [he,abs_mul,abs_of_pos h]
  apply mul_le_mul_of_nonneg_right _ h.le
  apply dip_le
  intro i
  rw [abs_div,abs_of_pos h]
  exact (div_le_one h).mpr (hc i)

variable {v : Patch (n+1) → ℝ} {B : Basis (ham v μ (localJ t (n+1)))}
    {j k : Conf (Patch (n+1))} {g : ℝ}

theorem Second.position (h : Second B j k g) (hj : uniqueLow B j) (hw : windowed w)
    (ht : ∀ E, g ≤ E → |wave w E| ≤ δ) (hδ : 0 ≤ δ) (a : Bool) :
    |localDip w t μ a n v -
      (occ B (root _) j k * rotate B.U (diagonal (Res.position a n)) j k *
        wave w (B.e k-B.e j))| ≤ budget n * δ := by
  let c := fun i => localGram w t μ n v i - occ B (root _) j k *
    occ B (placeAt _ i) j k * wave w (B.e k-B.e j)
  have hc (i) : |c i| ≤ δ := h.line hj hw ht hδ _ _
  refine le_trans (le_of_eq (congrArg abs ?_)) (position_error (n := n) (a := a) hδ hc)
  rw [position_element,localDip]
  simp only [dip,c,Finset.sum_mul,Finset.mul_sum,mul_sub,sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

end DirtyBH.Res
