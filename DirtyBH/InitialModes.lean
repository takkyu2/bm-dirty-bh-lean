module

public import DirtyBH.NearModes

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

theorem Accurate.margin (h : Accurate Q B δ p) (hi : First B Q.N i)
    (hj : Next B (Q.N+1) j k) (hl : First B (Q.N+2) l)
    (hd : Q.b < B.e k - B.e j) : Q.b/2 < B.e l + B.e i - 2*B.e j := by
  have hb := Q.pos
  have h₀ := (abs_le.mp (h.zero hi)).1
  rcases le_total Q.F (2*Q.b) with hf|hf
  · have ha := h.k_high hj hf
    have he := (abs_le.mp (h.l_range hl hf)).1
    have hu := (abs_le.mp (h.one hj.toFirst)).2
    rcases le_total Q.A Q.F with hm|hm
    · rw [max_eq_right hm] at ha
      rw [min_eq_left hm] at hu
      linarith only [hb,h₀,hd,ha,he,hu,h.small]
    · rw [max_eq_left hm] at ha
      rw [min_eq_right hm] at hu
      linarith only [hb,h₀,hd,ha,he,hu,h.small]
  have he := first_lower h.into h.nn hl.sector (Q.far_filled hf) (by linarith [Q.high])
  linarith only [h.j_high hj.toFirst,he,hb,h₀,h.small]

theorem Accurate.start (h : Accurate Q B δ p) (hi : First B Q.N i)
    (hj : Next B (Q.N+1) j k) (hf : 2*Q.b ≤ Q.F) (ha : 2*δ ≤ Q.A) :
    Initial B i j Q.b ∧ B.e j - B.e i ≤ Q.A + 2*δ := by
  have hb := Q.pos
  have ho := abs_le.mp (h.zero hi)
  have hu := abs_le.mp (h.one hj.toFirst)
  rw [min_eq_left (by linarith [Q.a₁] : Q.A ≤ Q.F)] at hu
  have he : B.e i ≤ B.e j := by linarith only [ho.2,hu.1,ha]
  have hh (t) (ht : t ≠ i) (ht' : t ≠ j) : B.e i+Q.b ≤ B.e t := by
    by_cases hq : B.q t = Q.N
    · exact h.zero_gap hi t ht (hq.trans hi.sector.symm)
    by_cases hq' : B.q t = Q.N+1
    · linarith only [he,hj.high t ht' hq',h.far_gap hj hf]
    by_cases hq'' : B.q t = Q.N+2
    · have he' := first_lower h.into h.nn hq'' (Q.far_filled hf) (by linarith [Q.high])
      linarith only [he',ho.2,h.small,hb]
    linarith only [h.outside t hq hq' hq'',ho.2,h.small,hb,
      mul_nonneg hb.le (abs_nonneg (B.q t-Q.N))]
  refine ⟨⟨hj.sector.trans (congrArg (· + 1) hi.sector.symm),?_,hh⟩,
    by linarith only [ho.1,hu.2]⟩
  intro t
  by_cases hn : t = i
  · rw [hn]
  by_cases hn' : t = j
  · rwa [hn']
  linarith only [hh t hn hn',hb]

end DirtyBH.Res
