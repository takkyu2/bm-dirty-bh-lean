module

public import DirtyBH.Stocked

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

variable {g : Layout dist J t} {o : α} {pt : α → I}

def target (o : α) (b σ : ℝ) (i : α) := if i = o then 3*σ else 100*b

structure Prepared (g : Layout dist J t) (v X : I → ℝ) (D : α → Finset I) (o : α) (pt : α → I)
    (W μ τ b σ q : ℝ) (n d N : ℕ) : Prop where
  cut : splitCells D
  hop : ∀ x y, J x y ≤ t
  fence : fenced dist D J v μ t n
  outer : reservoir (slab v μ (separate D J) (zone D ∅)) q b
  cells : ∀ i, stocked g v (D i) (pt i) W μ τ d N (target o b σ i) σ
  positions : ∃ l, (∀ x ∈ D o, X x ≤ l) ∧ ∀ i, i ≠ o → ∀ x ∈ D i, l+1 ≤ X x

theorem Prepared.ramps (p : Prepared g v X D o pt W μ τ b σ q n d N)
    (h : Interior W μ t τ) (r : WellScale W t τ d N b c K σ) :
    ∃ a ∈ Set.Icc (2*σ) (4*σ), ∀ i, i ≠ o →
      ramp dist J v μ t n (pt i) (pt o) X q b a c K := by
  have hc := p.cells o
  rw [target,ite_eq_left rfl] at hc
  have hm (i : α) (hi : i ≠ o) : stocked g v (D i) (pt i) W μ τ d N (100*b) σ := by
    have hh := p.cells i
    rwa [target,ite_eq_right hi] at hh
  obtain ⟨hy,a,ha,u⟩ := hc.centre h r
  obtain ⟨l,hl,hl'⟩ := p.positions
  refine ⟨a,ha,fun i hi => ?_⟩
  obtain ⟨hx,f,L,hL,hf,he,hz⟩ := (hm i hi).mobile h r
  refine ⟨L,f,separate D J,hL.2,by linarith only [hL.1],hf,he,fun z hs => ?_⟩
  have hh := p.fence.shield g h.ht p.hop (pt i) (show -t ≤ z by
    linarith only [hs.1,hL.1,r.gentle,h.small])
  obtain ⟨hn,ho⟩ := hz z hs
  exact ⟨hh,p.cut.moved hi.symm hx hy r.gap (by linarith only [ha.1,r.width])
    (by linarith only [ha.2,r.fine]) hn z ho u p.outer
    (fun k _ hk => (hm k hk).reserve h r) hl (hl' i hi)⟩

end DirtyBH.Res
