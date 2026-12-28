module

public import DirtyBH.FarSource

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

variable {v : I → ℝ} {B : Basis (ham v μ J)} {i j : Conf I} {A L : Mat I} {d D : ℝ}

theorem abs_entry (hi : stays B i d) (hj : stays B j d) (hd : 0 < d)
    (hJ : ∀ a b, 0 ≤ J a b) (h : NN A) :
    |rotate B.U A i j| = absolute (B.ket i) ⬝ᵥ A *ᵥ absolute (B.ket j) := by
  obtain ⟨h₁,h₁'⟩ := hi.orient hd hJ
  obtain ⟨h₂,h₂'⟩ := hj.orient hd hJ
  have hn : 0 ≤ absolute (B.ket i) ⬝ᵥ A *ᵥ absolute (B.ket j) :=
    sum_nonneg fun m _ => mul_nonneg (abs_nonneg _)
      (sum_nonneg fun n _ => mul_nonneg (h m n) (abs_nonneg _))
  rw [← abs_of_nonneg hn,h₁',h₂',mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,← Real.sqrt_sq_eq_abs (mode B _ i),
    ← Real.sqrt_sq_eq_abs (mode B _ j),h₁,h₂,Real.sqrt_one,one_mul,one_mul,B.element]

theorem abs_mono (hi : stays B i d) (hj : stays B j d) (hd : 0 < d)
    (hJ : ∀ a b, 0 ≤ J a b) (h : NN A) (hl : NN (L-A)) :
    |rotate B.U A i j| ≤ |rotate B.U L i j| := by
  have hn : NN L := by simpa only [sub_add_cancel] using hl.add h
  rw [abs_entry hi hj hd hJ h,abs_entry hi hj hd hJ hn]
  apply sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply sum_le_sum
  exact fun n _ => mul_le_mul_of_nonneg_right (sub_nonneg.mp (hl m n)) (abs_nonneg _)

theorem hop_identity {x y : I} (h : x ≠ y) :
    lower x = hop y x * lower y + lower y * hop y x := by
  have hc : lower x * lower y = lower y * lower x := (bit_comm h false false).eq
  rw [hop,mul_assoc,hc,← mul_assoc,← mul_assoc (lower y),← Matrix.add_mul,
    add_comm,anticom,one_mul]

theorem room (hJ : ∀ a b, 0 ≤ J a b) (hD : ∀ m, diagE v μ m ≤ D) (x y : I) :
    NN ((D • (1 : Mat I) - ham v μ J) - J y x • hop y x) := by
  intro m n
  simp only [ham,Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  have ha : diagonal (diagE v μ) m n ≤ D * (1 : Mat I) m n := by
    by_cases he : m = n
    · subst n; simpa using hD m
    simp [he]
  have hh (a b) : 0 ≤ J a b * hop a b m n := mul_nonneg (hJ a b) (nn_hop a b m n)
  have he := (single_le_sum (s := univ) (f := fun b => J y b * hop y b m n)
    (fun b _ => hh y b) (mem_univ x)).trans (single_le_sum (f :=
      fun a => ∑ b, J a b * hop a b m n)
        (fun a _ => sum_nonneg fun b _ => hh a b) (mem_univ y))
  linarith only [ha,he]

end DirtyBH.Res
