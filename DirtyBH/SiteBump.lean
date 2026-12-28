module

public import DirtyBH.BuildWell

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

omit [DecidableEq I] in
theorem site_absolute (hJ : ∀ i j, 0 ≤ J i j) (a w : I → ℝ) :
    siteForm a J (fun i => |w i|) ≤ siteForm a J w := by
  simp only [siteForm,sq_abs]
  apply sub_le_sub_left
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => (le_abs_self _).trans_eq
    (by rw [abs_mul,abs_mul,abs_of_nonneg (hJ _ _)])

def bumpAt (w : I → ℝ) (x : I) (u : ℝ) := fun i => w i + if i = x then u else 0

theorem bump_form (hJ : ∀ i j, 0 ≤ J i j) (hw : ∀ i, 0 ≤ w i) (hu : 0 ≤ u)
    (a : I → ℝ) (x y : I) :
    siteForm a J (bumpAt w x u) ≤ siteForm a J w +
      a x*(2*w x*u+u^2) - J x y*u*w y := by
  let f := bumpAt w x u
  have hh : ∀ i, w i ≤ f i := by
    intro i
    unfold f bumpAt
    split <;> linarith
  have he : (∑ i, a i*f i^2) - (∑ i, a i*w i^2) = a x*(2*w x*u+u^2) := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem x (mem_univ _)]
    · simp [f,bumpAt]; ring
    · intro i _ hi; simp [f,bumpAt,hi]
  let r := fun i j => J i j*f i*f j - J i j*w i*w j
  have hn (i j) : 0 ≤ r i j := sub_nonneg.mpr (mul_le_mul
    (mul_le_mul_of_nonneg_left (hh i) (hJ i j)) (hh j) (hw j)
      (mul_nonneg (hJ i j) ((hw i).trans (hh i))))
  have hz : J x y*u*w y ≤ r x y := by
    have hl := mul_le_mul_of_nonneg_left (hh y) (mul_nonneg (hJ x y) ((hw x).trans (hh x)))
    have hx : f x = w x+u := by simp [f,bumpAt]
    unfold r; rw [hx] at hl ⊢
    linarith only [hl]
  have hc := (hz.trans (single_le_sum (f := r x) (fun _ _ => hn _ _) (mem_univ y))).trans
    (single_le_sum (f := fun i => ∑ j, r i j) (fun _ _ => sum_nonneg fun _ _ => hn _ _)
      (mem_univ x))
  simp only [r,sum_sub_distrib] at hc
  change siteForm a J f ≤ _
  unfold siteForm
  linarith only [he,hc]

theorem local_ray (hn : ∀ w, 0 ≤ siteForm a J w)
    (hJ : ∀ i j, 0 ≤ J i j) (hx : a x ≤ D) (y : I) (w : I → ℝ) (hu : 0 ≤ u) :
    J x y*u*|w y| ≤ siteForm a J w + D*(2*|w x| * u + u^2) := by
  have hh := (hn _).trans (bump_form hJ (fun i => abs_nonneg (w i)) hu a x y)
  linarith only [hh,site_absolute hJ a w,
    mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 2*|w x| * u+u^2)]

end DirtyBH.Res
