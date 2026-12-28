module

public import DirtyBH.Inverse

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}


theorem corr_form {U : (Mat I)ˣ} {e : Conf I → ℝ}
    (h : H = ↑U * diagonal e * ↑U⁻¹) (hu : ↑U⁻¹ = (U.val)ᵀ)
    (A : Mat I) (β u : ℝ) :
    corr H A β u = ∑ i, Real.exp (-β*e i) *
      ∑ j, (rotate U A i j)^2 * Real.exp (-(e j - e i)*u) := by
  rw [corr,sub_eq_add_neg,← heat_mul]
  have hh := trace_form h β (heat H (-u) * A * heat H u * Aᵀ)
  conv_lhs at hh => simp only [← mul_assoc]
  simp only [hh,← entry_form h hu]
  rfl

theorem corr_pos (h : Hᵀ = H) (A : Mat I) (β u : ℝ) : 0 ≤ corr H A β u := by
  obtain ⟨U,e,hu,he⟩ := decompose h
  rw [corr_form he hu]
  exact sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le
    (sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

theorem corr_convex (h : Hᵀ = H) (A : Mat I) (β : ℝ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) (s u : ℝ) :
    corr H A β (p*s + q*u) ≤ p*corr H A β s + q*corr H A β u := by
  obtain ⟨U,e,hu,he⟩ := decompose h
  simp only [corr_form he hu,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hl := convexOn_exp.2 (Set.mem_univ (-(e j - e i)*s))
    (Set.mem_univ (-(e j - e i)*u)) hp hq hpq
  simp only [smul_eq_mul] at hl
  rw [show -(e j-e i)*(p*s+q*u) = p*(-(e j-e i)*s)+q*(-(e j-e i)*u) by ring]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl (sq_nonneg _)) (Real.exp_pos _).le).trans_eq (by ring)

theorem corr_between (h : Hᵀ = H) (A : Mat I) (β : ℝ) {s r u : ℝ}
    (hs : s ≤ u) (hr : u ≤ r) (he : corr H A β r = corr H A β s) :
    corr H A β u ≤ corr H A β s := by
  rcases (hs.trans hr).eq_or_lt with he'|he'
  · rw [le_antisymm (hr.trans_eq he'.symm) hs]
  have h₀ : 0 < r-s := sub_pos.mpr he'
  have hh : (r-u)/(r-s) + (u-s)/(r-s) = 1 := by field_simp; ring
  have hc := corr_convex h A β (div_nonneg (sub_nonneg.mpr hr) h₀.le)
    (div_nonneg (sub_nonneg.mpr hs) h₀.le) hh s r
  rwa [show (r-u)/(r-s)*s+(u-s)/(r-s)*r = u by field_simp; ring,he,← add_mul,hh,one_mul] at hc

theorem corr_mono (h : Hᵀ = H) (A : Mat I) (ha : Aᵀ = A) (β : ℝ) {s u : ℝ}
    (hs : s ≤ u) (hu : u ≤ β/2) : corr H A β u ≤ corr H A β s := by
  exact corr_between h A β hs (by linarith : u ≤ β-s) ((corr_rev H A β s).symm.trans
    (by rw [ha]))

end DirtyBH.Neutral
