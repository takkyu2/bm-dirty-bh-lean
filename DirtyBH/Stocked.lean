module

public import DirtyBH.Fenced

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

/-- A rounded well in a subset of a larger graph. -/
def stocked (g : Layout dist J t) (v : I → ℝ) (P : Finset I) (x : I)
    (W μ τ : ℝ) (d N : ℕ) (s σ : ℝ) :=
  ∃ (hx : x ∈ P) (S : Finset P), Chamber (Scale.sub J P) ⟨x,hx⟩ S t τ d N ∧
    Tuned (fun i : P => v i.val) S W μ t (g.subgraph P).symm ⟨x,hx⟩ s σ τ

variable {g : Layout dist J t}

theorem stocked.reserve (u : stocked g v P x W μ τ d N (100*b) σ)
    (h : Interior W μ t τ) (r : WellScale W t τ d N b c K σ) :
    reservoir (slab v μ J P) 0 b := by
  obtain ⟨_,_,hc,ht⟩ := u
  exact ht.reserve h (g.subgraph P) r hc

theorem stocked.centre (u : stocked g v P x W μ τ d N (3*σ) σ)
    (h : Interior W μ t τ) (r : WellScale W t τ d N b c K σ) :
    ∃ hx : x ∈ P, ∃ a ∈ Set.Icc (2*σ) (4*σ), supplied (slab v μ J P) b a c ⟨x,hx⟩ := by
  obtain ⟨hx,_,hc,ht⟩ := u
  exact ⟨hx,_,ht.central h (g.subgraph P) r hc⟩

theorem stocked.mobile (u : stocked g v P x W μ τ d N (100*b) σ)
    (h : Interior W μ t τ) (r : WellScale W t τ d N b c K σ) :
    ∃ (hx : x ∈ P) (f : ℝ → ℝ), ∃ L ∈ Set.Icc (-(K*b)) 0, f L ≤ -b/2 ∧ 2*b ≤ f 0 ∧
      ∀ z ∈ Set.Icc L 0, -b ≤ f z ∧ supplied
        (ham (adjust (fun i : P => v i.val) ⟨x,hx⟩ z) μ (Scale.sub J P)) b (f z) c ⟨x,hx⟩ := by
  obtain ⟨hx,_,hc,ht⟩ := u
  exact ⟨hx,_,ht.interval h (g.subgraph P) r hc⟩

theorem stocked.high {A : ℝ} (u : stocked g v P x W μ τ d N A σ)
    (i : P) : |v i.val| ≤ W-5*τ := by
  obtain ⟨_,_,_,ht⟩ := u
  exact ht.inside i

end DirtyBH.Res
