module

public import DirtyBH.Supply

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

open Set

theorem Tuned.falls (h : Interior W μ t τ) (g : Layout dist J t)
    (r : WellScale W t τ d N b c K σ) (u : Chamber J x S t τ d N)
    (hv : Tuned v S W μ t g.symm x (100*b) σ τ) : slide μ g.symm x v (-(K*b)) ≤ -b := by
  obtain ⟨B,i,hi,he⟩ := siteEnergy.get μ g.symm x v
  have hf : |B.e i| ≤ τ := by
    rw [he,abs_le]
    constructor <;> linarith only [hv.energy.1,hv.energy.2,r.small,r.gap,r.fine]
  have hh := u.anchor h g (fun i => (hv.inside i).trans (by linarith only [h.pos]))
    (fun i hi => by linarith only [h.ht,hv.outer i hi]) hi hf
  have hm := hh.mass B i
  rw [hi.sector] at hm
  have hc : 32*c ≤ density B x i := le_of_mul_le_mul_right
    (by linarith only [hm,r.visible]) hh.positive
  have hp : 0 < K*b := mul_pos r.positive r.gap
  have hs := slide_affine hi g.symm x (-(K*b))
  linarith only [hs,hv.energy.2,he,mul_le_mul_of_nonneg_left hc hp.le,
    mul_le_mul_of_nonneg_right r.shift r.gap.le,r.fine,r.gap]

theorem Tuned.interval (h : Interior W μ t τ) (g : Layout dist J t)
    (r : WellScale W t τ d N b c K σ) (u : Chamber J x S t τ d N)
    (hv : Tuned v S W μ t g.symm x (100*b) σ τ) :
    ∃ L ∈ Icc (-(K*b)) 0, slide μ g.symm x v L ≤ -b/2 ∧ 2*b ≤ slide μ g.symm x v 0 ∧
      ∀ z ∈ Icc L 0, -b ≤ slide μ g.symm x v z ∧
        supplied (ham (adjust v x z) μ J) b (slide μ g.symm x v z) c x := by
  have hf := hv.falls h g r u
  have hp : -(K*b) ≤ 0 := neg_nonpos.mpr (mul_pos r.positive r.gap).le
  have hu : 2*b ≤ slide μ g.symm x v 0 := by
    rw [slide_zero]
    linarith only [hv.energy.1,r.fine,r.gap]
  have he : -b ∈ Icc (slide μ g.symm x v (-(K*b))) (slide μ g.symm x v 0) :=
    ⟨hf,by linarith only [hu,r.gap]⟩
  obtain ⟨L,hL,hb⟩ := intermediate_value_Icc hp (slide_cont v μ g.symm x).continuousOn he
  refine ⟨L,hL,by linarith only [hb,r.gap],hu,fun z hz => ?_⟩
  have hz' : |z| ≤ τ := by
    rw [abs_le]; constructor <;> linarith only [hz.1,hz.2,hL.1,r.gentle,h.pos]
  have hh := hv.margin h hz'
  refine ⟨hb.ge.trans (slide_mono v μ g.symm x hz.1),?_⟩
  apply u.supply h g r (fun i => (hh.1 i).trans (by linarith only [h.pos])) hh.2
  have hm := slide_mono v μ g.symm x
  have hv' := hm hz.2
  rw [slide_zero] at hv'
  exact ⟨hb.ge.trans (hm hz.1),hv'.trans (by
    linarith only [hv.energy.2,r.fine,r.gap,r.small])⟩

end DirtyBH.Res
