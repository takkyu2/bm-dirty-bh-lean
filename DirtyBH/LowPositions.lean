module

public import DirtyBH.Quartet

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

theorem Accurate.zero (h : Accurate Q B δ p) (hi : First B Q.N i) :
    |B.e i-Q.E| ≤ δ := by
  have hu := first_upper h.back h.nn hi Q.qo (by rw [Q.eo]; linarith [Q.high,Q.pos])
  rw [Q.eo] at hu
  have hl := first_lower h.into h.nn hi.sector (l := Q.E) (by
    intro m hm
    by_cases he : m = Q.o
    · rw [he,Q.eo]
    linarith only [Q.empty m hm he,Q.pos]) (by linarith [Q.high,Q.pos])
  rw [abs_le]
  constructor <;> linarith only [hu,hl]

theorem Accurate.one (h : Accurate Q B δ p) (hj : First B (Q.N+1) j) :
    |B.e j-(Q.E+min Q.A Q.F)| ≤ δ := by
  have hL : Q.E+min Q.A Q.F ≤ Q.limit := by linarith [Q.high,Q.a₁,Q.pos,min_le_left Q.A Q.F]
  have hl := first_lower h.into h.nn hj.sector Q.minimum hL
  have hu : B.e j ≤ Q.E+min Q.A Q.F+δ := by
    rcases le_total Q.A Q.F with he|he
    · rw [min_eq_left he,← Q.eu] at hL ⊢
      exact first_upper h.back h.nn hj Q.qu hL
    · rw [min_eq_right he,← Q.ew] at hL ⊢
      exact first_upper h.back h.nn hj Q.qw hL
  rw [abs_le]
  constructor <;> linarith only [hu,hl]

theorem Accurate.zero_mode (h : Accurate Q B δ p) (hi : First B Q.N i) :
    1-p ≤ mode C (B.ket i) Q.o^2 := by
  have he := (abs_le.mp (h.zero hi)).2
  have hb := Q.pos
  apply h.into.single (by linarith [Q.high,h.small]) (by positivity) h.projection
  intro k hk hn
  linarith only [Q.empty k (hk.trans hi.sector) hn,hb,he,h.small]

theorem Accurate.zero_gap (h : Accurate Q B δ p) (hi : First B Q.N i) :
    stays B i Q.b := by
  have he := (abs_le.mp (h.zero hi)).2
  have hb := Q.pos
  have ha : B.e i ≤ Q.E+4*Q.b := by linarith only [he,h.small,hb]
  have hh := h.into.one_gap (ha := h.projection) (r := Q.o)
    (by linarith [Q.high]) (by positivity) (by linarith [h.tiny]) ha
    (fun k hk hn => by linarith only [hb,Q.empty k (hk.trans hi.sector) hn])
  exact fun k hn hk => by linarith only [hh k hn hk,he,h.small,hb]

theorem Accurate.beta_range (h : Accurate Q B δ p) (hi : First B Q.N i)
    (hj : First B (Q.N+1) j) :
    -2*Q.b ≤ B.e j-B.e i ∧ B.e j-B.e i ≤ Q.b/10 := by
  have ho := abs_le.mp (h.zero hi)
  have hu := abs_le.mp (h.one hj)
  have hm : -Q.b ≤ min Q.A Q.F := le_min (by linarith [Q.a₀,Q.pos]) Q.f₀
  constructor <;> linarith only [ho.1,ho.2,hu.1,hu.2,hm,min_le_left Q.A Q.F,Q.a₁,h.small,Q.pos]

end DirtyBH.Res
