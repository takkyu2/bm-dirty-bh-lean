module

public import DirtyBH.Marked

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

theorem Accurate.aligned₀ (h : Accurate Q B δ p) (s : Precision p T c ζ ε)
    (hi : First B Q.N i) : aligned (B.ket i) (C.ket Q.o) ε :=
  align (B.normal i) (C.normal Q.o) (h.zero_mode hi)
    (by linarith only [s.radius,h.floor,s.nonneg])

theorem Accurate.aligned₁ (h : Accurate Q B δ p) (m : Marked Q x y F c)
    (s : Precision p T c ζ ε) (hi : First B Q.N i) (hj : First B (Q.N+1) j)
    (hr : |source B x i j| ≤ T) : aligned (B.ket j) (C.ket Q.u) ε := by
  have hu := h.in_plane (by linarith only [Q.pos,h.j_high hj]) hj.sector
  exact align (p := p+ζ) (B.normal j) (C.normal Q.u)
    (by change 1-(p+ζ) ≤ mode C (B.ket j) Q.u^2; linarith only [hu,h.mixed m s hi hj hr]) (by linarith only [s.radius,h.floor])

theorem Accurate.aligned' (h : Accurate Q B δ p) (m : Marked Q x y F c)
    (s : Precision p T c ζ ε) (hi : First B Q.N i) (hj : Next B (Q.N+1) j k)
    (hr : |source B x i j| ≤ T) (hd : B.e k-B.e j ≤ Q.b) :
    aligned (B.ket k) (C.ket Q.w) ε := by
  have hu := h.in_plane (by linarith only [Q.pos,h.j_high hj.toFirst]) hj.sector
  have hw := h.in_plane (by linarith only [Q.pos,h.j_high hj.toFirst,hd]) hj.same
  exact align (p := 2*p+ζ) (B.normal k) (C.normal Q.w) (by
    change 1-(2*p+ζ) ≤ mode C (B.ket k) Q.w^2
    linarith only [hu,hw,h.mixed m s hi hj.toFirst hr,row_two C B Q.u hj.diff])
    (by linarith only [s.radius])

theorem Accurate.aligned₂ (h : Accurate Q B δ p) (s : Precision p T c ζ ε)
    (hj : Next B (Q.N+1) j k) (hl : First B (Q.N+2) l)
    (hd : B.e k-B.e j ≤ Q.b) : aligned (B.ket l) (C.ket Q.r) ε := by
  have hf : Q.F ≤ 2*Q.b := le_of_not_gt fun hh => (h.far_gap hj hh.le).not_ge hd
  exact align (B.normal l) (C.normal Q.r) (h.l_mode hl hf)
    (by linarith only [s.radius,h.floor,s.nonneg])

theorem Accurate.scarce (h : Accurate Q B δ p) (m : Marked Q x y F c)
    (s : Precision p T c ζ ε) (hi : First B Q.N i) (hj : First B (Q.N+1) j)
    (hr : |source B x i j| ≤ T) : density B x i + density B x j ≤ 4*ε := by
  have ho := (abs_le.mp ((h.aligned₀ s hi).density_error s.nn x)).2
  have hu := (abs_le.mp ((h.aligned₁ m s hi hj hr).density_error s.nn x)).2
  linarith only [ho,hu,m.empty,m.left]

end DirtyBH.Res
