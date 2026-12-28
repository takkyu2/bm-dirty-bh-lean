module

public import DirtyBH.SiteBump

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {a w : I → ℝ} {R z C D u : ℝ} {x y : I} {S : Finset I}

def spanCost (t D : ℝ) := (8*D+16*D^2)/t^2 + 1

inductive Reached (J : I → I → ℝ) (t : ℝ) (x : I) : ℕ → I → Prop
  | root (n) : Reached J t x n x
  | next {i j n} : Reached J t x n i → J i j = t → Reached J t x (n+1) j

theorem edge_control (ht : 0 < t) (hD : 0 < D) {u v F : ℝ}
    (_hu : 0 ≤ u) (hv : 0 ≤ v) (hF : 0 ≤ F)
    (hr : ∀ z, 0 ≤ z → t*z*v ≤ F + D*(2*u*z+z^2)) :
    v^2+F ≤ spanCost t D*(u^2+F) := by
  have ha := hr (t*v/(2*D)) (by positivity)
  field_simp at ha
  rw [spanCost,add_mul,one_mul,div_mul_eq_mul_div]
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity : 0 < t^2)]
  linarith only [ha,sq_nonneg (t*v-4*D*u),mul_nonneg (sq_nonneg D) hF,
    mul_nonneg (le_of_lt hD) (sq_nonneg u),mul_nonneg (sq_nonneg t) (sq_nonneg u)]

omit [DecidableEq I] in
theorem Reached.bound {n : ℕ} (h : Reached J t x n y) (ht : 0 < t) (hD : 0 < D)
    (hJ : ∀ i j, 0 ≤ J i j) (ha : ∀ i, a i ≤ D) (hn : ∀ f, 0 ≤ siteForm a J f) (w : I → ℝ) :
    w y^2+siteForm a J w ≤ spanCost t D^n*(w x^2+siteForm a J w) := by
  classical
  have hc : 1 ≤ spanCost t D := le_add_of_nonneg_left (by positivity)
  induction h with
  | root n =>
    exact le_mul_of_one_le_left (add_nonneg (sq_nonneg _) (hn _)) (one_le_pow₀ hc)
  | @next i j n _ he ih =>
    have hr := edge_control ht hD (abs_nonneg (w i)) (abs_nonneg (w j)) (hn w)
      (fun z hz => by rw [← he]; exact local_ray hn hJ (ha i) j w hz)
    rw [sq_abs,sq_abs] at hr
    rw [pow_succ' (spanCost t D) n,mul_assoc]
    exact hr.trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hc))

end DirtyBH.Res
