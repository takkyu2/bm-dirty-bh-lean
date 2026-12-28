module

public import DirtyBH.CellChart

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

theorem splitCells.adjoin (h : splitCells D) (hi : i ∉ s)
    (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) :
    ∃ e : (D i) ⊕ (zone D s) ≃ zone D (insert i s),
      (∀ k, (L e k).val = k.val) ∧ (∀ k, (R e k).val = k.val) ∧
      decomposed e (slab v μ (separate D J) (zone D (insert i s)))
        (slab v μ J (D i)) (slab v μ (separate D J) (zone D s)) := by
  apply h.divide hi (p := fun k : zone D (insert i s) => k.val) Subtype.val_injective
  intro k
  rw [← h.partition]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.property,fun hk => ⟨⟨_,hk⟩,rfl⟩⟩

theorem splitCells.last (h : splitCells D) (i : α)
    (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) :
    ∃ e : (D i) ⊕ (zone D (univ.erase i)) ≃ I,
      (∀ k, L e k = k.val) ∧ (∀ k, R e k = k.val) ∧
      decomposed e (ham v μ (separate D J))
        (slab v μ J (D i)) (slab v μ (separate D J) (zone D (univ.erase i))) := by
  apply h.divide (notMem_erase _ _) (p := id) Function.injective_id
  intro k
  rw [last_zone]
  exact ⟨fun _ => em _,fun _ => ⟨_,rfl⟩⟩

def reservoir (H : Mat I) (q b : ℝ) := ∃ B : Basis H, Nonempty (Frozen B q b)

theorem reservoir.grow (h : splitCells D) (hb : 0 ≤ b)
    (h₀ : reservoir (slab v μ (separate D J) (zone D ∅)) q b)
    (hs : ∀ i ∈ s, reservoir (slab v μ J (D i)) 0 b) :
    reservoir (slab v μ (separate D J) (zone D s)) q b := by
  induction s using Finset.induction_on with
  | empty => exact h₀
  | @insert i s hi ih =>
    obtain ⟨B,⟨w⟩⟩ := hs i (mem_insert_self _ _)
    obtain ⟨C,⟨u⟩⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    obtain ⟨e,-,-,d⟩ := h.adjoin hi v μ J
    have hw : Nonempty (Frozen (joinBasis d B C) (0+q) b) := ⟨w.join u d hb⟩
    rw [zero_add] at hw
    exact ⟨_,hw⟩

end DirtyBH.Res
