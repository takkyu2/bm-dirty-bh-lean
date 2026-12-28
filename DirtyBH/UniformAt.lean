module

public import DirtyBH.PrepareCells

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

def uniformAt (dist : I → I → ℕ) (J : I → I → ℝ) (t μ β b : ℝ) (m : ℕ) (v : I → ℝ) :=
  ∀ j : Fin (Fintype.card I+1), ∀ x, near dist J t (μ-2*(j.val:ℝ)*(64*b)) β
    (len m) (Scale.rate m) v x

variable {m : ℕ}

theorem uniformAt.apply (h : uniformAt dist J t μ β b m v)
    (u : Grounds g D P pt τ n d N) (W σ : ℝ) (k : P → Fin (R+1))
    (j : Fin (Fintype.card I+1)) (x : I)
    (he : ∀ y ∈ ball dist x (len m), y ∉ P) :
    near dist J t μ β (len m) (Scale.rate m) (v + stepField W b σ D P k j) x := by
  let U := ball dist x (len m)
  have hv : draw U (v + stepField W b σ D P k j) = draw U v + fun _ => 2*(j.val:ℝ)*(64*b) := by
    funext y
    have hn := he y.val y.property
    have hm : y.val ∈ zone D ∅ := mem_zone.mpr fun i hi => (hn (u.cover i hi)).elim
    simp [draw,stepField,tileShift,backgroundShift,hn,hm]
  have hh := h j x
  unfold near tight at hh ⊢
  dsimp only
  rw [hv,shift_pot]
  exact hh

omit [DecidableEq I] [Fintype I] in
theorem Room.bound (h : Room v P W τ b) (hb : 0 < b) (i : I) : |v i| ≤ W :=
  (h.1 i).trans (by linarith)

omit [Fintype I] in
theorem Room.boxed (h : Room v P W τ b) (hτ : 3*b ≤ τ)
    (hx : x ∈ P) {u s : ℝ} (hu : |u| ≤ τ) (hs : |s| ≤ 3*b) :
    adjust v x u + (fun _ => -s) ∈ box I (-W) W := by
  have hh (i) : |(adjust v x u + (fun _ : I => -s)) i| ≤ W := by
    rw [Pi.add_apply,adjust_site,abs_le]
    by_cases he : i = x
    · rw [ite_eq_left he,he]
      constructor <;> linarith only [(abs_le.mp (h.2 x hx)).1,(abs_le.mp (h.2 x hx)).2,
        (abs_le.mp hs).1,(abs_le.mp hs).2,(abs_le.mp hu).1,(abs_le.mp hu).2,hτ]
    rw [ite_eq_right he]
    constructor <;> linarith only [(abs_le.mp (h.1 i)).1,(abs_le.mp (h.1 i)).2,
      (abs_le.mp hs).1,(abs_le.mp hs).2]
  exact ⟨fun i => (abs_le.mp (hh i)).1,fun i => (abs_le.mp (hh i)).2⟩

end DirtyBH.Res
