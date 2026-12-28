module

public import DirtyBH.AimCell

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

theorem Chamber.anchor (u : Chamber J x S t τ d N)
    (h : Interior W μ t τ) (g : Layout dist J t)
    (hv : ∀ i, |v i| ≤ W) (hu : ∀ i, i ∉ S → 11*t ≤ v i-μ)
    {B : Basis (ham v μ J)} {j : Conf I} (hi : First B 1 j) (hz : |B.e j| ≤ τ) :
    Anchored (detune v μ (B.e j)) J x (coreCost t (4*W) d N) := by
  have hD : 0 < 4*W := by linarith only [h.width]
  apply Res.anchor g h.ht hD _ _ u.size u.path hi.variational
  · intro i
    rw [detune,abs_le]
    constructor <;> linarith only [(abs_le.mp (hv i)).1,(abs_le.mp (hv i)).2,h.weak,h.small,
      (abs_le.mp hz).1,(abs_le.mp hz).2,(abs_le.mp h.depth).1,(abs_le.mp h.depth).2,h.ht]
  · intro i he
    rw [detune]
    linarith only [hu i he,h.small,h.ht,(abs_le.mp hz).2]

def supplied (H : Mat I) (b z c : ℝ) (x : I) :=
  ∃ (B : Basis H) (w : Well B b z), 32*c ≤ density B x w.u

theorem Chamber.supply (u : Chamber J x S t τ d N)
    (h : Interior W μ t τ) (g : Layout dist J t)
    (r : WellScale W t τ d N b c K σ) (hv : ∀ i, |v i| ≤ W)
    (hu : ∀ i, i ∉ S → 11*t ≤ v i-μ) (he : siteEnergy μ g.symm x v ∈ Set.Icc (-b) τ) :
    supplied (ham v μ J) b (siteEnergy μ g.symm x v) c x := by
  obtain ⟨B,j,hi,hj⟩ := siteEnergy.get μ g.symm x v
  rw [← hj] at he ⊢
  have he' : |B.e j| ≤ τ := by
    rw [abs_le]
    exact ⟨by linarith only [he.1,r.small,r.gap],he.2⟩
  obtain ⟨w,-,hw⟩ := (u.anchor h g hv hu hi he').well hi.sector r.gap.le he.1 r.clear r.visible
  exact ⟨B,w,hw⟩

theorem Tuned.supply (h : Interior W μ t τ) (g : Layout dist J t)
    (r : WellScale W t τ d N b c K σ) (u : Chamber J x S t τ d N)
    (hv : Tuned v S W μ t g.symm x s σ τ) (hs : 0 ≤ s) (hs' : s ≤ 100*b) :
    supplied (ham v μ J) b (siteEnergy μ g.symm x v) c x :=
  u.supply h g r (fun i => (hv.inside i).trans (by linarith only [h.pos]))
    (fun i hi => by linarith only [h.ht,hv.outer i hi])
    (by constructor <;> linarith only [hv.energy.1,hv.energy.2,hs,hs',r.small,r.fine,r.gap])

theorem Tuned.reserve (h : Interior W μ t τ) (g : Layout dist J t)
    (r : WellScale W t τ d N b c K σ) (u : Chamber J x S t τ d N)
    (hv : Tuned v S W μ t g.symm x (100*b) σ τ) :
    ∃ B : Basis (ham v μ J), Nonempty (Frozen B 0 b) := by
  obtain ⟨B,w,-⟩ := hv.supply h g r u (by linarith only [r.gap]) le_rfl
  exact ⟨B,⟨w.frozen r.gap.le (by linarith only [hv.energy.1,r.fine,r.gap])⟩⟩

end DirtyBH.Res
