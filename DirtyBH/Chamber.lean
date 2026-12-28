module

public import DirtyBH.SlideWell

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {τ b c K σ : ℝ} {d N : ℕ} {dist : I → I → ℕ} {x : I} {S : Finset I}
    {v : I → ℝ} {s z : ℝ}

/-- The lower half of the open band, with positive clearance at its lower edge. -/
structure Interior (W μ t τ : ℝ) : Prop where
  ht : 0 < t
  weak : t ≤ W/850
  sign : μ ≤ 0
  left : -W+8*τ ≤ μ+4*t
  pos : 0 < τ
  small : τ ≤ t

theorem Interior.width (h : Interior W μ t τ) : 0 < W := by linarith only [h.ht,h.weak]

theorem Interior.depth (h : Interior W μ t τ) : |μ| ≤ 2*W := by
  rw [abs_le]
  constructor <;> linarith only [h.sign,h.left,h.ht,h.pos,h.weak]

theorem interior_exists (ht : 0 < t) (hw : t ≤ W/850) (hs : μ ≤ 0)
    (hl : -W-4*t < μ) : ∃ τ, Interior W μ t τ := by
  refine ⟨min t ((μ+4*t+W)/8),ht,hw,hs,?_,lt_min ht ?_,min_le_left _ _⟩
  · linarith only [min_le_right t ((μ+4*t+W)/8)]
  · linarith

structure Chamber (J : I → I → ℝ) (x : I) (S : Finset I) (t τ : ℝ) (d N : ℕ) : Prop where
  centre : x ∈ S
  size : S.card ≤ N
  path : ∀ i ∈ S, Reached J t x d i
  bulk : ∃ T ⊆ S, (∀ i ∈ T, 4*t ≤ ∑ j ∈ S, J i j) ∧
    S.card*(4*t-τ) ≤ T.card*(4*t)

structure WellScale (W t τ : ℝ) (d N : ℕ) (b c K σ : ℝ) : Prop where
  gap : 0 < b
  width : 0 < σ
  fine : 400*σ ≤ b
  small : 110*b ≤ τ
  reach : 3 ≤ K
  gentle : K*b ≤ τ
  clear : 160*b*(coreCost t (4*W) d N*(coreCost t (4*W) d N+1)) ≤ 1
  visible : 32*c*coreCost t (4*W) d N ≤ 1
  shift : 110 ≤ K*(32*c)

theorem WellScale.positive (h : WellScale W t τ d N b c K σ) : 0 < K := by
  linarith only [h.reach]

def baseV (W μ t : ℝ) (S : Finset I) (i : I) := if i ∈ S then μ+4*t else W/2

theorem Chamber.base (u : Chamber J x S t τ d N) (h : Interior W μ t τ)
    (g : Layout dist J t) :
    siteEnergy μ g.symm x (baseV W μ t S) ∈ Set.Icc (0:ℝ) τ := by
  obtain ⟨T,hT,ht,hτ⟩ := u.bulk
  refine ⟨siteEnergy.lower _ g _ ?_,siteEnergy.upper g _
    (card_pos.mpr ⟨x,u.centre⟩) hT ht (fun i hi => by simp [baseV,hi]) hτ⟩
  intro y
  unfold baseV
  split <;> linarith only [h.ht,h.weak,h.sign]

end DirtyBH.Res
