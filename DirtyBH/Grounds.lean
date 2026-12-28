module

public import DirtyBH.Prepared

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Block
variable {α : Type} [Fintype α] [DecidableEq α] {D : α → Finset I}
    {s : Finset α} {i j : α} {x y : I} {v X : I → ℝ} {b c q a l z : ℝ}

variable {dist : I → I → ℕ} {n d N : ℕ} {τ K σ : ℝ} {P : Finset I}

variable {g : Layout dist J t} {o : α} {pt : α → I} {A : I → ℝ} {R : ℕ}

def collarSite (dist : I → I → ℕ) (D : α → Finset I) (J : I → I → ℝ)
    (n : ℕ) (p : I) :=
  ∃ x y, J x y ≠ separate D J x y ∧ dist y p < n

/-- The buffer P covers entire cells and both sides of every cut. -/
structure Grounds (g : Layout dist J t) (D : α → Finset I) (P : Finset I)
    (pt : α → I) (τ : ℝ) (n d N : ℕ) : Prop where
  cut : splitCells D
  hop : ∀ x y, J x y ≤ t
  cover : ∀ i, D i ⊆ P
  buffer : ∀ p, collarSite dist D J n p → p ∈ P
  cells : ∀ i, ∃ (hx : pt i ∈ D i) (S : Finset (D i)),
    Chamber (Scale.sub J (D i)) ⟨pt i,hx⟩ S t τ d N ∧
    ∀ k ∈ S, ¬collarSite dist D J n k.val

structure Pattern (g : Layout dist J t) (D : α → Finset I) (pt : α → I)
    (o : α) (W μ τ b σ : ℝ) (n d N : ℕ) (A : I → ℝ) : Prop where
  limit : ∀ k, |A k| ≤ W-6*τ
  fence : ∀ k, collarSite dist D J n k → 12*t ≤ A k-μ
  assign : ∀ i, ∃ (hx : pt i ∈ D i) (S : Finset (D i)),
    Chamber (Scale.sub J (D i)) ⟨pt i,hx⟩ S t τ d N ∧
    ∀ k : D i, A k.val =
      aim W μ t S (g.subgraph (D i)).symm ⟨pt i,hx⟩ (target o b σ i) k

omit [Fintype α] in
theorem target_range (r : WellScale W t τ d N b c K σ) (o i : α) :
    target o b σ i ∈ Set.Icc (0:ℝ) τ := by
  unfold target
  split <;> constructor <;> linarith only [r.gap,r.width,r.small,r.fine]

omit [Fintype I] [Fintype α] [DecidableEq I] [DecidableEq α] in
theorem splitCells.paste (h : splitCells D) (f : ∀ i, D i → ℝ) (M : ℝ) :
    ∃ A : I → ℝ, (∀ i (x : D i), A x.val = f i x) ∧
      ∀ x, (∀ i, x ∉ D i) → A x = M := by
  classical
  let A (x : I) := if hx : ∃ i, x ∈ D i then f hx.choose ⟨x,hx.choose_spec⟩ else M
  refine ⟨A,?_,?_⟩
  · rintro i ⟨x,hx⟩
    unfold A
    split
    · next hh =>
      have he := h hh.choose i x hh.choose_spec hx
      have heq (a b : α) (k : D a) (l : D b) (eq : a = b) (hk : k.val = l.val) :
          f a k = f b l := by
        subst b
        rw [Subtype.ext hk]
      exact heq _ _ _ _ he rfl
    · next hh => exact (hh ⟨i,hx⟩).elim
  intro x hx
  exact dite_eq_right (fun hh => hx _ hh.choose_spec)

end DirtyBH.Res
