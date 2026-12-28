module

public import DirtyBH.CellHalo

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {dist : I → I → ℕ} {g : Layout dist J t} {α : Type} [Fintype α] [DecidableEq α]
    {pt : α → I} {z x y : I} {A R k L m n : ℕ}

def onRay (dist : I → I → ℕ) (x : I) (pt : Fin (L+1) → I) (R : ℕ) :=
  ∀ i, dist x (pt i) = i.val*(8*R)

def circle (R j : ℕ) := j*(8*R)+4*R

variable {p : Fin (L+1) → I}

theorem circle_le {i : ℕ} (h : i < L) : circle R i + R ≤ L*(8*R) := by
  have he := Nat.mul_le_mul_right (8*R) h
  rw [Nat.succ_mul] at he
  unfold circle
  omega

theorem circle_lt (hr : 0 < R) (j : ℕ) : circle R j + R < circle R (j+1) := by
  unfold circle
  rw [Nat.succ_mul j (8*R)]
  omega

omit [DecidableEq I] in
theorem onRay.apart (h : onRay dist x p R) (g : Layout dist J t) : apartAt dist p R := by
  have he (i j : Fin (L+1)) (hi : i < j) : 8*R ≤ dist (p i) (p j) := by
    have hh := Nat.mul_le_mul_right (8*R) (show i.val+1 ≤ j.val from hi)
    rw [Nat.succ_mul] at hh
    have hx := g.tri x (p i) (p j)
    rw [h i,h j] at hx
    omega
  intro i j hne
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact he i j hh
  · rw [g.sym]; exact he j i hh

theorem onRay.annulus (h : onRay dist x p R) (g : Layout dist J t)
    (ha : A ≤ R) (j : ℕ) (hz : dist x z = circle R j) (hy : y ∈ ball dist z R) :
    y ∉ halo dist p A := by
  intro he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  rw [mem_ball] at hi hy
  have h₀ := g.tri x (p i) y
  have h₁ := g.tri x y (p i)
  have h₂ := g.tri x z y
  have h₃ := g.tri x y z
  rw [h i] at h₀
  rw [h i,g.sym y (p i)] at h₁
  rw [g.sym y z] at h₃
  unfold circle at hz
  rcases le_or_gt i.val j with hl|hr
  · have := Nat.mul_le_mul_right (8*R) hl; omega
  · have hh := Nat.mul_le_mul_right (8*R) hr
    rw [Nat.succ_mul] at hh
    omega

end DirtyBH.Res
