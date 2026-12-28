module

public import DirtyBH.Dyadic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Band

open HC Wire Scale Pressure Optics Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}
variable {L k n : ℕ} {u r : ℝ} {R : Measure ℝ} {a : Bool}
variable {g : Packet k}

variable {S X Z A B M s D : ℝ}

theorem scaled (hr : 0 < r) (hx : 130 ≤ X) (hrx : r * X ≤ 1)
    (hs : 0 < s) (ht : 8*s*(1+|M|)/Real.pi ≤ X)
    (hb : 0 < B) (hb' : B ≤ X)
    (ha : r^2/X ≤ A) (he : D ≤ r^8) (hz : 0 ≤ Z) (hz' : Z ≤ r^8)
    (h : Real.pi * (A / B - 65 * B * D) ≤ 4*(s/r) * (S + Z*M)) :
    r^3/X^3 ≤ S := by
  have hx' : 1 ≤ X := by linarith
  have hxp : 0 < X := by linarith
  have hp := Real.pi_pos
  have hr' : r ≤ 1 := by nlinarith
  have h₁ : 130*r^6*X^3 ≤ 1 := by
    calc
      _ ≤ X*r^4*X^3 := by
        have hl := pow_le_pow_of_le_one hr.le hr' (by decide : 4 ≤ 6)
        gcongr ?_ * ?_ * _
      _ = (r*X)^4 := by ring
      _ ≤ _ := pow_le_one₀ (by positivity) hrx
  have h₂ : r^8 ≤ r^3/X^3 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = r^5*(r*X)^3 := by ring
      _ ≤ r^5 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hrx)
      _ ≤ _ := pow_le_pow_of_le_one hr.le hr' (by decide)
  have h₃ : 65*B*D ≤ r^2/(2*X^2) := by
    calc
      _ ≤ 65*B*r^8 := by gcongr
      _ ≤ 65*X*r^8 := by gcongr
      _ ≤ _ := by rw [le_div_iff₀ (by positivity)]; linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg r)]
  have h₄ : r^2/(2*X^2) ≤ A/B-65*B*D := by
    have h' : (r^2/X)/X ≤ A/B := by
      have : 0 ≤ A := le_trans (by positivity) ha
      gcongr
    rw [← div_mul_eq_div_div,← sq] at h'
    rw [show r^2/(2*X^2) = (r^2/X^2)/2 by ring] at *
    linarith
  have h₅ : Z*M ≤ r^3/X^3*|M| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hz).trans
      (mul_le_mul_of_nonneg_right (hz'.trans h₂) (abs_nonneg _))
  have h₆ : 4*(s/r) * (r^3/X^3+r^3/X^3*|M|) ≤ Real.pi * (r^2/(2*X^2)) := by
    calc
      _ = 8*s*(1+|M|) * (r^2/(2*X^3)) := by field_simp; ring
      _ ≤ X*Real.pi * (r^2/(2*X^3)) := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp ht) (by positivity)
      _ = _ := by field_simp
  by_contra! h'
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left h₄ hp.le).trans h))
    ((mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le h' h₅) (by positivity)).trans_le h₆)

theorem get_X {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hd' : d ≤ 1) (C : ℝ) :
    ∀ᶠ n in atTop, ∀ u, shell c u n →
      130 ≤ Real.exp (d*u) ∧ C ≤ Real.exp (d*u) ∧ Real.exp (-u) * Real.exp (d*u) ≤ 1 := by
  filter_upwards [poly_exp hc hd (max 130 C)] with n h u hu
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  have h₁ : max 130 C ≤ Real.exp (d*u) :=
    calc
      _ ≤ max 130 C * ((n:ℝ)+1) := le_mul_of_one_le_right (by positivity) (by simp)
      _ ≤ _ := (h u hu).trans (by linarith only [Real.add_one_le_exp (d*u)])
  refine ⟨(le_max_left _ _).trans h₁,(le_max_right _ _).trans h₁,?_⟩
  rw [← Real.exp_add,Real.exp_le_one_iff]
  nlinarith

end DirtyBH.Band
