module

public import DirtyBH.Step

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {d : I → I → ℕ} {v : I → ℝ} {x y z : I} {D : Finset I}
  {l k p a r m l' k' p' a' w : ℕ} {b : ℝ}

def dyad (a : ℕ) : ℝ := (2^a)⁻¹

theorem dpos (a : ℕ) : 0 < dyad a := by unfold dyad; positivity

def toll (t : ℝ) (k : ℕ) : ℝ := 4*t*2^k

theorem toll_pos (ht : 0 < t) (k : ℕ) : 0 < toll t k := by unfold toll; positivity

def lacks (d : I → I → ℕ) (J : I → I → ℝ) (t μ β : ℝ) (l k a : ℕ) : Set (I → ℝ) :=
  {v | ∃ x y, l ≤ d x y + 1 ∧ dyad a < toll t k * susc (ham v μ J) β x y}

def slit (W : ℝ) (k p : ℕ) := W / 2^(2*k+p+2)
def ceilingAt (W : ℝ) (k p : ℕ) := 8/slit W k p

theorem slit_pos (hW : 0 < W) (k p : ℕ) : 0 < slit W k p := by
  unfold slit
  positivity

theorem ceiling_pos (hW : 0 < W) (k p : ℕ) : 0 < ceilingAt W k p :=
  div_pos (by norm_num) (slit_pos hW _ _)

def excess (W μ β : ℝ) (J : I → I → ℝ) (k p : ℕ) :=
  {v | ∃ i j, ceilingAt W k p < susc (ham v μ J) β i j}

theorem excess_prob (g : Layout d J t) (hW : 0 < W) (hb : 0 ≤ β)
    (hi : Fintype.card I ≤ 2^k) (μ : ℝ) (p : ℕ) :
    (iid I W).real (excess W μ β J k p) ≤ dyad (p+1) := by
  have hu : slit W k p ≤ W := div_le_self hW.le (one_le_pow₀ (by norm_num))
  refine (control_prob μ g.nn g.symm hb hW (slit_pos hW k p) hu).trans ?_
  have h : (Fintype.card I:ℝ) ≤ 2^k := by exact_mod_cast hi
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2) (by norm_num : (0:ℝ) ≤ 2))
    (div_nonneg (slit_pos hW _ _).le hW.le)) (le_of_eq ?_)
  rw [slit,dyad,Nat.mul_comm 2 k,pow_add,pow_add,pow_add,pow_mul]
  field_simp

theorem dyad_half (p : ℕ) : dyad (p+1) + dyad (p+1) = dyad p := by
  unfold dyad
  rw [pow_succ]
  field_simp
  ring

theorem below (h : v ∉ excess W μ β J k p) (i j : I) :
    susc (ham v μ J) β i j ≤ ceilingAt W k p := le_of_not_gt fun hh => h ⟨i,j,hh⟩

theorem fee (hW : 0 < W) (ht : t ≤ W/850)
    (h : 3*k+p+a' ≤ a*m+2) :
    toll t k * ((dyad a)^m * ceilingAt W k p) ≤ dyad a' := by
  have ht' : t ≤ W/2^9 := by linarith only [ht,hW]
  rw [toll,dyad,dyad,ceilingAt,slit,inv_pow,← pow_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 4)) (by positivity)) (by positivity)) ?_
  have he : 4*(W/2^9)*2^k*((2^(a*m))⁻¹*(8/(W/2^(2*k+p+2)))) =
      (2:ℝ)^(3*k+p) / 2^(a*m+2) := by
    rw [show 3*k = k+2*k by omega]
    simp only [pow_add]
    field_simp
    ring
  rw [he,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) h

end DirtyBH.Barrier
