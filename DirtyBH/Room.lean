module

public import DirtyBH.TileShift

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

def allowance (I : Type) [Fintype I] (b : ℝ) := 128*Fintype.card I*b + 4*b

def Room (v : I → ℝ) (P : Finset I) (W τ b : ℝ) :=
  (∀ i, |v i| ≤ W-3*b) ∧ ∀ i ∈ P, |v i| ≤ W-4*τ

def stepField (W b σ : ℝ) (D : α → Finset I) (P : Finset I) {R : ℕ}
    (k : P → Fin (R+1)) (j : Fin (Fintype.card I+1)) :=
  tileShift W σ P k + backgroundShift D b j

theorem stepField.direct {i : I} (v : I → ℝ) (h : i ∈ D j) :
    (v + stepField W b σ D P k j') i = (v + tileShift W σ P k) i := by
  have hn : i ∉ zone D ∅ := fun hh => notMem_empty j (mem_zone.mp hh j h)
  simp [stepField,backgroundShift,hn]

theorem stepField.fits
    (r : WellScale W t τ d N b c K σ) (D : α → Finset I)
    (w : Pattern g D pt o W μ τ b σ n d N A)
    (hv : ∀ i, |v i| ≤ W-allowance I b)
    (hc : ∀ i ∈ P, |(v+tileShift W σ P k) i-A i| ≤ σ)
    (hτ : allowance I b ≤ τ) (j : Fin (Fintype.card I+1)) :
    Room (v + stepField W b σ D P k j) P W τ b := by
  have hf (i) : |(v + stepField W b σ D P k j) i| ≤
      |(v+tileShift W σ P k) i| + 128*Fintype.card I*b := by
    rw [stepField,← add_assoc,Pi.add_apply]
    have he := background_range D r.gap j i
    exact (abs_add_le _ _).trans (add_le_add_right (by rw [abs_of_nonneg he.1]; exact he.2) _)
  have hh (i) (hi : i ∈ P) : |(v+stepField W b σ D P k j) i| ≤ W-4*τ := by
    unfold allowance at hτ
    linarith only [hf i,hc i hi,w.limit i,r.fine,r.small,r.gap,hτ,
      abs_sub_abs_le_abs_sub ((v+tileShift W σ P k) i) (A i)]
  refine ⟨fun i => ?_,hh⟩
  by_cases he : i ∈ P
  · linarith only [hh i he,r.small,r.gap]
  have ha := hf i
  simp only [Pi.add_apply,tileShift,dite_eq_right he,add_zero] at ha
  have hb := hv i
  unfold allowance at hb
  simp only [Pi.add_apply]
  linarith only [ha,hb,r.gap]

end DirtyBH.Res
