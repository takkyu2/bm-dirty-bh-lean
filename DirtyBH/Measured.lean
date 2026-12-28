module

public import DirtyBH.AlignedModes

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {K : Mat I} {B : Basis H} {C : Basis K} {i j k l : Conf I}
    {δ p : ℝ} {Q : Quartet C}
variable {T c ζ ε a L : ℝ} {x y : I} {F : Vec I}

theorem Accurate.gain (h : Accurate Q B δ p) (m : Marked Q x y F c)
    (s : Precision p T c ζ ε) (hi : First B Q.N i) (hj : Next B (Q.N+1) j k)
    (hl : First B (Q.N+2) l) (hr : |source B x i j| ≤ T) (hd : B.e k-B.e j ≤ Q.b) :
    10*c ≤ source B x j l ^ 2 ∧
    c ≤ density B x k-density B x j ∧
    |density B x k-density B x j-source B x i k ^ 2| ≤ 8*ε ∧
    8*c ≤ source B x i k ^ 2 ∧
    c ≤ |density B y k-density B y j| := by
  have hu := h.aligned₁ m s hi hj.toFirst hr
  have hw := h.aligned' m s hi hj hr hd
  have ho := abs_le.mp ((h.aligned₀ s hi).source_error hw s.nn x)
  have hx := abs_le.mp (hw.density_error s.nn x)
  have hx' := abs_le.mp (hu.density_error s.nn x)
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [s.narrow,s.pos,m.both,
      (abs_le.mp (hu.source_error (h.aligned₂ s hj hl hd) s.nn x)).1]
  · linarith only [hx.1,hx'.2,s.pos,s.narrow,m.left,m.same,m.loaded]
  · rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hx'.1,hx'.2,m.left,m.same,ho.1,ho.2]
  · linarith only [s.narrow,s.pos,ho.1,m.loaded]
  · refine le_trans ?_ (neg_le_abs _)
    linarith only [(abs_le.mp (hw.density_error s.nn y)).2,
      (abs_le.mp (hu.density_error s.nn y)).1,s.narrow,s.pos,m.root,m.right]

theorem Accurate.separated (h : Accurate Q B δ p) (m : Marked Q x y F c)
    (s : Precision p T c ζ ε) (hi : First B Q.N i) (hj : Next B (Q.N+1) j k)
    (hr : |source B x i j| ≤ T) (hd : B.e k-B.e j ≤ Q.b)
    (hf : ∀ t, |F t| ≤ a) (ha : 0 ≤ a) (he : 4*ε*a ≤ 1/2) :
    1/2 ≤ |rotate B.U (diagonal F) k k-rotate B.U (diagonal F) j j| := by
  have hu := abs_le.mp ((h.aligned₁ m s hi hj.toFirst hr).diagonal hf ha s.nn)
  have hw := abs_le.mp ((h.aligned' m s hi hj hr hd).diagonal hf ha s.nn)
  rcases le_abs.mp m.moment with hm | hm
  · exact le_trans (by linarith only [hw.1,hu.2,hm,he]) (le_abs_self _)
  · exact le_trans (by linarith only [hw.2,hu.1,hm,he]) (neg_le_abs _)

end DirtyBH.Res
