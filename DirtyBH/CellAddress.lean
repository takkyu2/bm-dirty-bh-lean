module

public import DirtyBH.CellRoute

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {dist : I → I → ℕ} {n m d a N M L H₀ : ℕ} {x : I}
    {v X : I → ℝ} {τ b c w u K σ δ p C r : ℝ}
    {path : ℕ → I} {D : Fin (L+1) → Finset I} {P : Finset I}
    {g : Layout dist J t}

variable {F U : ℕ} {h : ℝ}

abbrev Address (P : Finset I) (F L U : ℕ) :=
  (P → Fin (F+1)) × Fin (Fintype.card I+1) × Fin L × Fin (U+1) × Fin (U+1)

def keyShift (W b σ h : ℝ) (D : Fin (L+1) → Finset I) (P : Finset I) (path : ℕ → I)
    (M : ℕ) (key : Address P F L U) :=
  stepField W b σ D P key.1 key.2.1 +
    (down h key.2.2.2.1 • Optics.atom (path ((key.2.2.1.val+1)*M)) +
      (fun _ : I => -up (2*b) h key.2.2.2.2))

theorem address_size (P : Finset I) (F L U : ℕ) :
    (Fintype.card (Address P F L U):ℝ) =
      (F+1:ℝ)^P.card * (Fintype.card I+1:ℝ)*L*((U:ℝ)+1)^2 := by
  simp [Address]
  ring

theorem keyShift_eq (W b σ h : ℝ) (D : Fin (L+1) → Finset I) (P : Finset I) (path : ℕ → I)
    (M : ℕ) (v : I → ℝ) (k : P → Fin (F+1)) (j : Fin (Fintype.card I+1))
    (i : Fin L) (y z : Fin (U+1)) :
    v + keyShift W b σ h D P path M (k,j,i,y,z) =
      adjust (v + stepField W b σ D P k j) (path ((i.val+1)*M)) (down h y) +
        (fun _ => -up (2*b) h z) := by
  simp [keyShift,adjust,add_assoc]

end DirtyBH.Res
