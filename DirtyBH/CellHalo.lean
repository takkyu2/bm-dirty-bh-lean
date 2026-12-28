module

public import DirtyBH.WideCore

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

def cellsAt (dist : I → I → ℕ) (pt : α → I) (A : ℕ) :=
  fun i => ball dist (pt i) (2*A)

def halo (dist : I → I → ℕ) (pt : α → I) (A : ℕ) :=
  univ.biUnion fun i => ball dist (pt i) (3*A)

def apartAt (dist : I → I → ℕ) (pt : α → I) (R : ℕ) :=
  ∀ i j, i ≠ j → 8*R ≤ dist (pt i) (pt j)

omit [DecidableEq α] [Fintype α] [DecidableEq I] in
theorem apartAt.cut (h : apartAt dist pt R) (g : Layout dist J t) (ha : A ≤ R) :
    splitCells (cellsAt dist pt A) := by
  intro i j x hi hj
  by_contra hn
  have hh := h i j hn
  have he := g.tri (pt i) x (pt j)
  rw [g.sym x (pt j)] at he
  simp only [cellsAt,mem_ball] at hi hj
  omega

omit [DecidableEq α] in
theorem collar_ring (g : Layout dist J t)
    (hc : collarSite dist (cellsAt dist pt A) J A z) :
    ∃ i, A ≤ dist (pt i) z ∧ dist (pt i) z < 3*A := by
  obtain ⟨x,y,he,hy⟩ := hc
  have hn : J x y ≠ 0 := by
    intro hz; apply he; simp [separate,hz]
  have hh : ¬∀ i, x ∈ cellsAt dist pt A i ↔ y ∈ cellsAt dist pt A i :=
    fun h => he (ite_eq_left h).symm
  obtain ⟨i,hi⟩ := not_forall.mp hh
  rw [cellsAt,mem_ball,mem_ball] at hi
  have hx := g.edge x y hn
  have h₁ := g.tri (pt i) x y
  have h₂ := g.tri (pt i) y x
  have h₃ := g.tri (pt i) y z
  have h₄ := g.tri (pt i) z y
  rw [g.sym y x] at h₂
  rw [g.sym z y] at h₄
  exact ⟨i,by omega⟩

omit [DecidableEq α] in
theorem apartAt.interior (h : apartAt dist pt R) (g : Layout dist J t)
    (ha : A ≤ R) {i : α} (hz : dist (pt i) z < A) :
    ¬collarSite dist (cellsAt dist pt A) J A z := by
  intro hc
  obtain ⟨j,hj,hl⟩ := collar_ring g hc
  have he := g.tri (pt i) z (pt j)
  rw [g.sym z (pt j)] at he
  by_cases e : i = j
  · subst j; omega
  have := h _ _ e
  omega

omit [DecidableEq α] in
theorem halo_card (g : Layout dist J t) (pt : α → I) (ha : 0 < A) :
    (halo dist pt A).card ≤ Fintype.card α * cap (3*A) := by
  unfold halo
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun i _ => g.size (pt i) _ (show 0 < 3*A by omega))).trans_eq (by simp)

end DirtyBH.Res
