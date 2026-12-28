module

public import DirtyBH.GrowZones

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

theorem splitCells.light (h : splitCells D) (hj : j ∈ s) (hy : y ∈ D j)
    (hb : 0 ≤ b) (ha : 0 ≤ a)
    (u : supplied (slab v μ J (D j)) b a c ⟨y,hy⟩)
    (hr : reservoir (slab v μ (separate D J) (zone D (s.erase j))) q b)
    (hx : ∀ k ∈ D j, X k ≤ l) :
    ∃ (B : Basis (slab v μ (separate D J) (zone D s))) (g : Central B q b a),
      Lit g ⟨y,h.left hj hy⟩ (fun k => X k.val) c l := by
  have hm : insert j (s.erase j) = s := insert_erase hj
  have hn : j ∉ s.erase j := notMem_erase _ _
  generalize ht : s.erase j = t at hr hm hn
  subst s
  obtain ⟨e,he,-,d⟩ := h.adjoin hn v μ J
  obtain ⟨A,w,hw⟩ := u
  obtain ⟨C,⟨k⟩⟩ := hr
  have he' : L e ⟨y,hy⟩ = (⟨y,h.left hj hy⟩ : zone D (insert j t)) := Subtype.ext (he _)
  rw [← he']
  refine ⟨_,w.central k d hb ha,w.lit k d hb ha hw (single_upper w.qu ?_)⟩
  intro i
  change X (L e i).val ≤ l
  rw [he]
  exact hx _ i.property

end DirtyBH.Res
