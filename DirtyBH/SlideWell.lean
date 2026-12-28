module

public import DirtyBH.FlatTrial

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v v' : I → ℝ} {B : Basis (ham v μ J)} {C : Basis (ham v' μ J)}
    {i j : Conf I} {x : I} {z : ℝ} {dist : I → I → ℕ}

variable {a b K c : ℝ} {hs : ∀ i j, J i j = J j i}

def slide (μ : ℝ) (hs : ∀ i j, J i j = J j i) (x : I) (v : I → ℝ) (z : ℝ) :=
  siteEnergy μ hs x (adjust v x z)

omit [Fintype I] in
theorem adjust_site (v : I → ℝ) (x : I) (s : ℝ) (i : I) :
    adjust v x s i = v i + if i = x then s else 0 := by simp [adjust,Optics.atom]

theorem slide_le (v : I → ℝ) (μ : ℝ) (hs : ∀ i j, J i j = J j i) (x : I)
    (hh : a ≤ b+z) (hz : 0 ≤ z) : slide μ hs x v a ≤ slide μ hs x v b + z := by
  apply siteEnergy.compare
  intro y
  rw [adjust_site,adjust_site]
  split <;> linarith only [hh,hz]

theorem slide_mono (v : I → ℝ) (μ : ℝ) (hs : ∀ i j, J i j = J j i) (x : I) :
    Monotone (slide μ hs x v) := by
  intro a b hab
  simpa using slide_le v μ hs x (show a ≤ b+0 by simpa) le_rfl

theorem slide_cont (v : I → ℝ) (μ : ℝ) (hs : ∀ i j, J i j = J j i) (x : I) :
    Continuous (slide μ hs x v) :=
  cont_from_le fun a b => slide_le v μ hs x
    (by linarith only [le_abs_self (b-a)]) (abs_nonneg _)

theorem slide_zero (v : I → ℝ) (μ : ℝ) (hs : ∀ i j, J i j = J j i) (x : I) :
    slide μ hs x v 0 = siteEnergy μ hs x v := by rw [slide,adjust_zero]

theorem slide_affine (hi : First B 1 i) (hs : ∀ i j, J i j = J j i) (x : I) (z : ℝ) :
    slide μ hs x v z ≤ B.e i + z*density B x i := by
  obtain ⟨C,j,hj,he⟩ := siteEnergy.get μ hs x (adjust v x z)
  have hh := hj.energy (f := B.ket i) (by rw [← hi.sector]; exact B.fixed i)
  have hf := adjust_pencil v x μ J 0 z
  simp only [adjust_zero,sub_zero] at hf
  rw [sub_eq_iff_eq_add'] at hf
  rw [B.normal,mul_one,he,hf,Matrix.add_mulVec,dotProduct_add,B.energy,
    smul_mulVec,dotProduct_smul,smul_eq_mul,← B.element] at hh
  exact hh

end DirtyBH.Res
