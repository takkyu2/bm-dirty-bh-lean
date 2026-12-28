module

public import DirtyBH.OutsideSectors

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

theorem Quartet.far_side (Q : Quartet C) (h : 2*Q.b ≤ Q.F)
    (t : Conf I) (hq : C.q t = Q.N+1) (ht : t ≠ Q.u) :
    Q.E + 2*Q.b ≤ C.e t := by
  by_cases he : t = Q.w
  · rw [he,Q.ew]; linarith only [h]
  linarith only [Q.single t hq ht he,Q.pos]

theorem Quartet.far_filled (Q : Quartet C) (h : 2*Q.b ≤ Q.F)
    (t : Conf I) (hq : C.q t = Q.N+2) : Q.E + 2*Q.b ≤ C.e t := by
  by_cases he : t = Q.r
  · rw [he,Q.er]; linarith only [h,Q.a₀]
  linarith only [Q.filled t hq he,Q.pos]

theorem Accurate.j_high (h : Accurate Q B δ p) (hj : First B (Q.N+1) j) :
    B.e j ≤ Q.E + Q.b/10 := by
  linarith only [(abs_le.mp (h.one hj)).2,min_le_left Q.A Q.F,Q.a₁,h.small,Q.pos]

theorem Accurate.far_mode (h : Accurate Q B δ p) (hj : First B (Q.N+1) j)
    (hf : 2*Q.b ≤ Q.F) : 1-p ≤ mode C (B.ket j) Q.u^2 := by
  have hb := Q.pos
  have he := h.j_high hj
  apply h.into.single (by linarith [Q.high]) (by positivity) h.projection
  intro m hm hn
  linarith only [Q.far_side hf m (hm.trans hj.sector) hn,he,hb]

theorem Accurate.far_gap (h : Accurate Q B δ p) (hj : Next B (Q.N+1) j k)
    (hf : 2*Q.b ≤ Q.F) : Q.b < B.e k - B.e j := by
  have hb := Q.pos
  have he := h.j_high hj.toFirst
  have ha : B.e j ≤ Q.E+3*Q.b/2 := by linarith only [he,hb]
  have hh := h.into.one_gap (ha := h.projection) (r := Q.u)
    (by linarith [Q.high]) (by positivity) (by linarith [h.tiny]) ha
    (fun t ht hn => by linarith only [hb,Q.far_side hf t (ht.trans hj.sector) hn])
  linarith only [hh k hj.diff (hj.same.trans hj.sector.symm),he,hb]

theorem Accurate.end_mode (h : Accurate Q B δ p) (hj : First B (Q.N+1) j)
    (hf : Q.F ≤ -Q.b/2) : 1-p ≤ mode C (B.ket j) Q.w^2 := by
  have hb := Q.pos
  have he := (abs_le.mp (h.one hj)).2
  have ha := min_le_right Q.A Q.F
  apply h.into.single (by linarith [Q.high,h.small]) (by positivity) h.projection
  intro m hm hn
  by_cases hu : m = Q.u
  · rw [hu,Q.eu]; linarith only [he,hb,h.small,hf,ha,Q.a₀]
  linarith only [Q.single m (hm.trans hj.sector) hu hn,he,hb,h.small,hf,ha]

end DirtyBH.Res
