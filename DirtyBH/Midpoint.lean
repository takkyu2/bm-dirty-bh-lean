module

public import DirtyBH.Rings

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {B : Basis H} {i j : Conf I} {u d E : ℝ}

def middle (B : Basis H) (u E : ℝ) (x y : I) (p q : Conf I) :=
  Real.exp (-u*(B.e p+B.e q-2*E)) * (source B y p q * source B x p q)

def totalWeight (B : Basis H) (u E : ℝ) := ∑ p, Real.exp (-(2*u)*(B.e p-E))

theorem totalWeight_eq (B : Basis H) (u E : ℝ) :
    totalWeight B u E = Real.exp (2*u*E) * part H (2*u) := by
  rw [totalWeight,part_form B.form,mul_sum]
  exact sum_congr rfl fun p _ => by rw [← Real.exp_add]; congr 1; ring

theorem mid_formula (B : Basis H) (u E : ℝ) (x y : I) :
    totalWeight B u E * green H (2*u) u x y = ∑ p, ∑ q, middle B u E x y p q := by
  have hp : 0 < part H (2*u) := by
    rw [part_form B.form]; exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [totalWeight_eq,green,mul_assoc,mul_div_cancel₀ _ hp.ne',rawG,
    show 2*u-u = u by ring,← tr2,B.lines,rotate_trans B.orth,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [middle,transpose_apply,← mul_assoc,← Real.exp_add,
    show 2*u*E + -u*(B.e p+B.e q) = -u*(B.e p+B.e q-2*E) by ring]
  rfl

/-- At a fixed chemical potential the two initial energies can differ slightly. -/
structure Initial (B : Basis H) (i j : Conf I) (d : ℝ) : Prop where
  next : B.q j = B.q i + 1
  low : ∀ p, B.e i ≤ B.e p
  rest : ∀ p, p ≠ i → p ≠ j → B.e i + d ≤ B.e p

theorem Initial.weight (h : Initial B i j d) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    totalWeight B u (B.e i) ≤ 2 + Fintype.card (Conf I) * Real.exp (-u*d) := by
  have hs (p) : Real.exp (-(2*u)*(B.e p-B.e i)) ≤
      ((if p = i then (1:ℝ) else 0) + (if p = j then (1:ℝ) else 0)) + Real.exp (-u*d) := by
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (show -(2*u) ≤ 0 by linarith) (sub_nonneg.mpr (h.low p)))
    have hp := Real.exp_pos (-u*d)
    split <;> split
    · linarith
    · linarith
    · linarith
    · simp only [zero_add,Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left (h.rest p (by assumption) (by assumption)) hu,
        mul_nonneg hu hd]
  simpa [totalWeight,sum_add_distrib,show (1:ℝ)+1 = 2 by norm_num] using
    sum_le_sum (s := univ) fun p _ => hs p

theorem Initial.err (h : Initial B i j d) (hu : 0 ≤ u) (x y : I) (p q : Conf I)
    (hn : ¬(p = i ∧ q = j)) : |middle B u (B.e i) x y p q| ≤ Real.exp (-u*d) := by
  rw [middle,abs_mul,abs_of_pos (Real.exp_pos _)]
  by_cases he : source B y p q = 0
  · simpa [he] using (Real.exp_pos (-u*d)).le
  have hs := source_charge B y he
  have hw : d ≤ B.e p+B.e q-2*B.e i := by
    by_cases hp : p ≠ i ∧ p ≠ j
    · linarith [h.rest p hp.1 hp.2,h.low q]
    by_cases hq : q ≠ i ∧ q ≠ j
    · linarith [h.rest q hq.1 hq.2,h.low p]
    simp only [not_and_or,not_not] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
      first | exact False.elim (hn ⟨rfl,rfl⟩) | linarith only [hs,h.next]
  rw [abs_mul]
  have ha := mul_le_mul (source_le B y p q) (source_le B x p q) (abs_nonneg _) zero_le_one
  rw [one_mul] at ha
  exact (mul_le_of_le_one_right (Real.exp_pos _).le ha).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hw (neg_nonpos.mpr hu)))

end DirtyBH.Res
