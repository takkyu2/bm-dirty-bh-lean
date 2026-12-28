module

public import DirtyBH.EmptySector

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
variable {O K : Type} [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
    {G : Mat O} {A : Mat K}


variable {e : I ⊕ O ≃ K} {B : Basis H} {C : Basis G}
    {b q r z a c : ℝ}

structure Lit (h : Central B q b a) (x : I) (v : I → ℝ) (c D : ℝ) : Prop where
  empty : density B x h.o = 0
  signal : 32*c ≤ source B x h.o h.u^2
  root : 32*c ≤ density B x h.u
  upper : moment B v h.u-moment B v h.o ≤ D

theorem Well.lit (h : Well B b a) (g : Frozen C q b) (d : decomposed e A H G)
    (hb : 0 ≤ b) (ha : 0 ≤ a) {x : I} {v : K → ℝ} {D : ℝ}
    (hs : 32*c ≤ density B x h.u) (hm : moment B (v ∘ L e) h.u ≤ D) :
    Lit (h.central g d hb ha) (L e x) v c D := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Well.central,joinBasis.densityL,empty_site h.qo]
  · simpa only [Well.central,joinBasis.sourceL,← single_site h.qo h.qu] using hs
  · simpa only [Well.central,joinBasis.densityL] using hs
  · simpa only [Well.central,joinBasis.moment_eq,moment_empty h.qo,zero_add,
      add_sub_cancel_right] using hm

variable {x : I} {y : O} {v : K → ℝ} {D : ℝ}

theorem Well.marked (h : Well B b z) (g : Central C q b a) (d : decomposed e A H G)
    (hb : 0 < b) (ha : 0 ≤ a) (ha' : a ≤ b/100) (hz : -b ≤ z)
    (hl : Lit g y (v ∘ R e) c D)
    (hs : 32*c ≤ density B x h.u) (hm : D+1 ≤ moment B (v ∘ L e) h.u) :
    Marked (h.quartet g d hb ha ha' hz) (L e x) (R e y) (chargeTest v) c := by
  have he := single_site h.qo h.qu x
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [Well.quartet,joinBasis.densityL,empty_site h.qo]
  · simp only [Well.quartet,joinBasis.densityL,empty_site h.qo]
  · simp only [Well.quartet,joinBasis.densityR,hl.empty]
  · simp only [Well.quartet,joinBasis.densityL,joinBasis.sourceL,he]
  · simpa only [Well.quartet,joinBasis.sourceL,← he] using hs
  · simpa only [Well.quartet,joinBasis.sourceL,← he] using hs
  · simpa only [Well.quartet,joinBasis.densityR] using hl.root
  · rw [rotate_charge,rotate_charge]
    simp only [Well.quartet,joinBasis.moment_eq,moment_empty h.qo,zero_add]
    exact le_trans (by linarith only [hl.upper,hm]) (le_abs_self _)

end DirtyBH.Res
