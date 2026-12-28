module

public import DirtyBH.EquipCells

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

variable {P : Finset I}

omit [Fintype I] in
theorem slab.outside (μ : ℝ) (J : I → I → ℝ) (v : I → ℝ) (z : ℝ) (hx : x ∉ P) :
    slab (adjust v x z) μ J P = slab v μ J P := by
  have h (i : P) : adjust v x z i.val = v i.val := by
    rw [adjust_site,ite_eq_right (show i.val ≠ x from fun e => hx (e ▸ i.property)),add_zero]
  rw [slab,slab,funext h]

omit [Fintype I] in
theorem slab.inside (μ : ℝ) (J : I → I → ℝ) (v : I → ℝ) (z : ℝ) (hx : x ∈ P) :
    slab (adjust v x z) μ J P =
      ham (adjust (fun i : P => v i.val) ⟨x,hx⟩ z) μ (Scale.sub J P) := by
  have h (i : P) : adjust v x z i.val = adjust (fun i : P => v i.val) ⟨x,hx⟩ z i := by
    simp only [adjust_site,Subtype.ext_iff]
  rw [slab,funext h]

theorem splitCells.moved (h : splitCells D) (hne : j ≠ i) (hx : x ∈ D i) (hy : y ∈ D j)
    (hb : 0 < b) (ha : 0 ≤ a) (ha' : a ≤ b/100) (hz : -b ≤ z) (r : ℝ)
    (u : supplied (ham (adjust (fun m : D i => v m.val) ⟨x,hx⟩ r) μ (Scale.sub J (D i)))
      b z c ⟨x,hx⟩)
    (w : supplied (slab v μ J (D j)) b a c ⟨y,hy⟩)
    (hr : reservoir (slab v μ (separate D J) (zone D ∅)) q b)
    (hp : ∀ k, k ≠ i → k ≠ j → reservoir (slab v μ J (D k)) 0 b)
    (hm : ∀ k ∈ D j, X k ≤ l) (hm' : ∀ k ∈ D i, l+1 ≤ X k) :
    equipped (ham (adjust v x r) μ (separate D J)) x y X q b a z c := by
  have he (k) (hk : k ≠ i) : x ∉ D k := fun ht => hk (h k i x ht hx)
  have he' : x ∉ zone D ∅ := fun ht => notMem_empty i (mem_zone.mp ht i hx)
  refine h.equip hne hx hy hb ha ha' hz ?_ ?_ ?_ ?_ hm hm'
  · rwa [slab.inside _ _ _ _ hx]
  · rwa [slab.outside _ _ _ _ (he j hne)]
  · rwa [slab.outside _ _ _ _ he']
  · intro k hk hk'
    rw [slab.outside _ _ _ _ (he k hk)]
    exact hp k hk hk'

end DirtyBH.Res
