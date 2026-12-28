module

public import DirtyBH.FarModes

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

theorem Accurate.k_high (h : Accurate Q B δ p) (hj : Next B (Q.N+1) j k)
    (hf : Q.F ≤ 2*Q.b) : B.e k < Q.E+max Q.A Q.F + Q.b/8 := by
  have hb := Q.pos
  have he : max Q.A Q.F ≤ 2*Q.b := max_le (by linarith [Q.a₁]) hf
  exact h.back.second_upper (r := Q.u) (s := Q.w)
    (by linarith [Q.high]) (by positivity) h.projection (by linarith [h.tiny]) hj
    (by rw [Q.eu]; exact add_le_add_right (le_max_left _ _) _)
    (by rw [Q.ew]; exact add_le_add_right (le_max_right _ _) _)
    Q.diff (Q.qw.trans Q.qu.symm) Q.qu

theorem Accurate.l_range (h : Accurate Q B δ p) (hl : First B (Q.N+2) l)
    (hf : Q.F ≤ 2*Q.b) : |B.e l-(Q.E+Q.A+Q.F)| ≤ δ := by
  have hb := Q.pos
  have hL : Q.E+Q.A+Q.F ≤ Q.limit := by linarith [Q.a₁,Q.high]
  have hu := first_upper h.back h.nn hl Q.qr (by rw [Q.er]; exact hL)
  rw [Q.er] at hu
  have ho := first_lower h.into h.nn hl.sector (l := Q.E+Q.A+Q.F) (by
    intro t ht
    by_cases he : t = Q.r
    · rw [he,Q.er]
    linarith only [Q.filled t ht he,Q.a₁,hf,hb]) hL
  rw [abs_le]
  constructor <;> linarith only [hu,ho]

theorem Accurate.l_mode (h : Accurate Q B δ p) (hl : First B (Q.N+2) l)
    (hf : Q.F ≤ 2*Q.b) : 1-p ≤ mode C (B.ket l) Q.r^2 := by
  have hb := Q.pos
  have he : B.e l ≤ Q.E+3*Q.b := by
    linarith only [(abs_le.mp (h.l_range hl hf)).2,h.small,Q.a₁,hf,hb]
  apply h.into.single (by linarith [Q.high]) (by positivity) h.projection
  intro t ht hn
  linarith only [Q.filled t (ht.trans hl.sector) hn,he,hb]

theorem Accurate.in_plane (h : Accurate Q B δ p)
    (he : B.e j ≤ Q.E+3*Q.b) (hq : B.q j = Q.N+1) :
    1-p ≤ mode C (B.ket j) Q.u^2 + mode C (B.ket j) Q.w^2 := by
  have hb := Q.pos
  apply h.into.two (by linarith [Q.high]) (by positivity) h.projection _ _ Q.diff
  intro t ht hn hn'
  linarith only [Q.single t (ht.trans hq) hn hn',he,hb]

theorem Accurate.near_gap (h : Accurate Q B δ p) (hj : Next B (Q.N+1) j k)
    (hd : B.e j < B.e k) (he : B.e k-B.e j ≤ Q.b) : Second B j k (4*Q.b) := by
  have hb := Q.pos
  have ha := h.j_high hj.toFirst
  have hq := hj.same.trans hj.sector.symm
  refine ⟨hj.diff,hq,hd,?_⟩
  have hw := h.into.two_gap (i := j) (j := k) (L := Q.E+6*Q.b)
    (by linarith [Q.high]) (by positivity) h.projection (by linarith [h.tiny])
    (by linarith) (by linarith) hj.diff hq Q.diff
    (fun t ht hn hn' => by linarith only [hb,Q.single t (ht.trans hj.sector) hn hn'])
  intro t hn hn' ht
  linarith only [hw t hn hn' ht,ha,hb]

end DirtyBH.Res
