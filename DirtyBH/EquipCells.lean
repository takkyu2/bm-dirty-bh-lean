module

public import DirtyBH.CentralZone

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

theorem splitCells.equip (h : splitCells D) (hne : j ≠ i) (hx : x ∈ D i) (hy : y ∈ D j)
    (hb : 0 < b) (ha : 0 ≤ a) (ha' : a ≤ b/100) (hz : -b ≤ z)
    (u : supplied (slab v μ J (D i)) b z c ⟨x,hx⟩)
    (w : supplied (slab v μ J (D j)) b a c ⟨y,hy⟩)
    (hr : reservoir (slab v μ (separate D J) (zone D ∅)) q b)
    (hp : ∀ k, k ≠ i → k ≠ j → reservoir (slab v μ J (D k)) 0 b)
    (hm : ∀ k ∈ D j, X k ≤ l) (hm' : ∀ k ∈ D i, l+1 ≤ X k) :
    equipped (ham v μ (separate D J)) x y X q b a z c := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne,mem_univ _⟩
  have hh := reservoir.grow (s := (univ.erase i).erase j) h hb.le hr
    (fun k hk => hp k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1)
  obtain ⟨C,g,hg⟩ := h.light hj hy hb.le ha w hh hm
  obtain ⟨B,p,hs⟩ := u
  obtain ⟨e,he,hf,d⟩ := h.last i v μ J
  have hf' : X ∘ R e = fun k => X k.val := funext fun k => congrArg X (hf k)
  have hl : Lit g ⟨y,h.left hj hy⟩ (X ∘ R e) c l := by rwa [hf']
  have hw : l+1 ≤ moment B (X ∘ L e) p.u := single_lower p.qu fun k => by
    change l+1 ≤ X (L e k)
    rw [he]
    exact hm' _ k.property
  have h' := p.equip g d hb ha ha' hz hl hs hw
  rwa [he,hf] at h'

end DirtyBH.Res
