module

public import DirtyBH.OneSector

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {f g : Vec I} {q : ℝ} {v : I → ℝ} {B : Basis (ham v μ J)}
    {i j : Conf I} {x : I}
variable {a : I → ℝ} {R z : ℝ}

/-- A one-particle estimate controlling the entire norm by one coordinate
and energy above the minimum. -/
structure Anchored (a : I → ℝ) (J : I → I → ℝ) (x : I) (R : ℝ) : Prop where
  positive : 0 < R
  nn : ∀ w, 0 ≤ siteForm a J w
  estimate : ∀ w, siteNorm w ≤ R*(w x^2 + siteForm a J w)

theorem Anchored.rows (h : Anchored a J x R) (f : Vec I) :
    f ⬝ᵥ total I *ᵥ f ≤ R*(f ⬝ᵥ hop x x *ᵥ f + ∑ m, siteForm a J (rowAt f m)) := by
  rw [← sum_rows,hop_form_rows,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [← sq]; exact h.estimate _

theorem Anchored.mass (h : Anchored (detune v μ z) J x R)
    (B : Basis (ham v μ J)) (j : Conf I) :
    B.q j ≤ R*(density B x j + (B.e j-z*B.q j)) := by
  have hh := h.rows (B.ket j)
  rwa [← sum_rows,ket_rows,ket_deficit,← B.element,← density] at hh

omit [DecidableEq I] in
theorem Anchored.zero (h : Anchored a J x R) (w : I → ℝ) (hw : w x = 0) :
    siteNorm w ≤ R * siteForm a J w := by simpa [hw] using h.estimate w

theorem Anchored.block (h : Anchored a J x R) (f : Vec I) (m : Conf I) :
    pop m x * siteNorm (rowAt f m) ≤ R * siteForm a J (rowAt f m) := by
  unfold pop
  split
  · next hh => rw [one_mul]; exact h.zero _ (blocked_row f x m hh)
  · rw [zero_mul]
    exact mul_nonneg h.positive.le (h.nn _)

theorem Anchored.exclusion (h : Anchored (detune v μ z) J x R)
    (B : Basis (ham v μ J)) (j : Conf I) :
    (B.q j-1)*density B x j ≤ R*(B.e j-z*B.q j) := by
  have hh := sum_le_sum (s := univ) (fun m _ => h.block (B.ket j) m)
  rw [(B.fixed j).blocked,← mul_sum,ket_deficit,← B.element] at hh
  exact hh

theorem Anchored.many (h : Anchored (detune v μ z) J x R)
    (hq : 2 ≤ B.q j) :
    B.q j ≤ R*(R+1)*(B.e j-z*B.q j) := by
  have ht : density B x j ≤ (B.q j-1)*density B x j :=
    le_mul_of_one_le_left (density_mem _ _ _).1 (by linarith)
  linarith only [h.mass B j,
    mul_le_mul_of_nonneg_left (ht.trans (h.exclusion B j)) h.positive.le]

end DirtyBH.Res
