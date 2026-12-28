module

public import DirtyBH.Chamber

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

def aim (W μ t : ℝ) (S : Finset I) (hs : ∀ i j, J i j = J j i) (x : I) (s : ℝ) :=
  fun i => baseV W μ t S i + s - siteEnergy μ hs x (baseV W μ t S)

/-- A cell may be rounded independently in every coordinate. -/
structure Tuned (v : I → ℝ) (S : Finset I) (W μ t : ℝ) (hs : ∀ i j, J i j = J j i)
    (x : I) (s σ τ : ℝ) : Prop where
  close : ∀ i, |v i-aim W μ t S hs x s i| ≤ σ
  inside : ∀ i, |v i| ≤ W-5*τ
  outer : ∀ i, i ∉ S → 12*t ≤ v i-μ

theorem Chamber.safe (u : Chamber J x S t τ d N) (h : Interior W μ t τ)
    (g : Layout dist J t) (hs : 0 ≤ s) (hs' : s ≤ τ) (i : I) :
    |aim W μ t S g.symm x s i| ≤ W-6*τ := by
  have hh := u.base h g
  rw [aim,baseV,abs_le]
  split <;> constructor <;>
    linarith only [h.ht,h.weak,h.sign,h.left,h.pos,h.small,hs,hs',hh.1,hh.2]

theorem Chamber.tune (u : Chamber J x S t τ d N) (h : Interior W μ t τ)
    (g : Layout dist J t) (hs : 0 ≤ s) (hs' : s ≤ τ) (hσ : σ ≤ τ)
    (hv : ∀ i, |v i-aim W μ t S g.symm x s i| ≤ σ) :
    Tuned v S W μ t g.symm x s σ τ := by
  refine ⟨hv,fun i => ?_,fun i hi => ?_⟩
  · linarith only [abs_sub_abs_le_abs_sub (v i) (aim W μ t S g.symm x s i),
      hv i,u.safe h g hs hs' i,hσ]
  · have hh := (abs_le.mp (hv i)).1
    rw [aim,baseV,ite_eq_right hi] at hh
    linarith only [hh,hσ,hs,(u.base h g).2,h.ht,h.sign,h.weak,h.small]

variable {hs : ∀ i j, J i j = J j i}

theorem Tuned.energy (h : Tuned v S W μ t hs x s σ τ) :
    siteEnergy μ hs x v ∈ Set.Icc (s-σ) (s+σ) := by
  let e := siteEnergy μ hs x (baseV W μ t S)
  have hl (i) : baseV W μ t S i ≤ v i + (e-s+σ) := by
    have hh := (abs_le.mp (h.close i)).1
    unfold aim at hh
    unfold e; linarith only [hh]
  have hu (i) : v i ≤ baseV W μ t S i + (s-e+σ) := by
    have hh := (abs_le.mp (h.close i)).2
    unfold aim at hh
    unfold e; linarith only [hh]
  have hh := siteEnergy.compare μ hs x hl
  have he := siteEnergy.compare μ hs x hu
  unfold e at hh he
  constructor <;> linarith only [hh,he]

theorem Tuned.margin (u : Tuned v S W μ t hs x s σ τ) (h : Interior W μ t τ)
    (hz : |z| ≤ τ) :
    (∀ i, |adjust v x z i| ≤ W-4*τ) ∧ (∀ i, i ∉ S → 11*t ≤ adjust v x z i-μ) := by
  constructor
  · intro i
    rw [adjust_site,abs_le]
    have hi := abs_le.mp (u.inside i)
    split <;> constructor <;> linarith only [hi.1,hi.2,h.pos,(abs_le.mp hz).1,(abs_le.mp hz).2]
  · intro i hi
    rw [adjust_site]
    split <;> linarith only [u.outer i hi,h.ht,h.small,(abs_le.mp hz).1]

end DirtyBH.Res
