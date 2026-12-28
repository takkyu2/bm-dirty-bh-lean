module

public import DirtyBH.Room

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
variable {k : P → Fin (R+1)} {j' : Fin (Fintype.card I+1)}

theorem stepField.fence (h : Interior W μ t τ)
    (r : WellScale W t τ d N b c K σ) (u : Grounds g D P pt τ n d N)
    (w : Pattern g D pt o W μ τ b σ n d N A)
    (hc : ∀ i ∈ P, |(v+tileShift W σ P k) i-A i| ≤ σ) (j : Fin (Fintype.card I+1)) :
    fenced dist D J (v + stepField W b σ D P k j) μ t n := by
  intro x y he i hi
  have hh : collarSite dist D J n i := ⟨x,y,he,hi⟩
  have hb := (background_range D r.gap j i).1
  rw [stepField,← add_assoc,Pi.add_apply]
  linarith only [(abs_le.mp (hc i (u.buffer _ hh))).1,hb,w.fence i hh,
    h.ht,h.small,r.fine,r.small,r.gap]

theorem Grounds.prepare (u : Grounds g D P pt τ n d N)
    (h : Interior W μ t τ) (r : WellScale W t τ d N b c K σ)
    (hR : 4*W ≤ R*σ) (hv : ∀ i, |v i| ≤ W-allowance I b)
    (hτ : allowance I b ≤ τ)
    (hx : ∃ l, (∀ x ∈ D o, X x ≤ l) ∧ ∀ i, i ≠ o → ∀ x ∈ D i, l+1 ≤ X x) :
    ∃ (k : P → Fin (R+1)) (j : Fin (Fintype.card I+1)) (q : ℝ),
      Room (v + stepField W b σ D P k j) P W τ b ∧
      Prepared g (v + stepField W b σ D P k j) X D o pt W μ τ b σ q n d N := by
  obtain ⟨A,w⟩ := u.draw h r o
  obtain ⟨k,hk⟩ := tile_exists P r.width hR
    (fun i => (hv i).trans (sub_le_self _ (by unfold allowance; have := r.gap; positivity)))
    (fun i => (w.limit i).trans (sub_le_self _ (by linarith only [h.pos])))
  obtain ⟨j,q,hq⟩ := background_gap g D (v+tileShift W σ P k) μ r.gap
  refine ⟨k,j,q,stepField.fits r D w hv hk hτ j,u.cut,u.hop,
    stepField.fence h r u w hk j,?_,fun i => w.stock h r i ?_,hx⟩
  · rwa [stepField,← add_assoc]
  intro x he
  rw [stepField.direct v he]
  exact hk x (u.cover i he)

end DirtyBH.Res
