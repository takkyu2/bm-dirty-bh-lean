module

public import DirtyBH.LowerChange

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

/-- Measurements in the four reference states. -/
structure Marked (Q : Quartet C) (x y : I) (F : Vec I) (c : ℝ) : Prop where
  empty : density C x Q.o = 0
  left : density C x Q.u = 0
  right : density C y Q.w = 0
  same : density C x Q.w = source C x Q.o Q.w ^ 2
  loaded : 32*c ≤ source C x Q.o Q.w ^ 2
  both : 32*c ≤ source C x Q.u Q.r ^ 2
  root : 32*c ≤ density C y Q.u
  moment : 1 ≤ |rotate C.U (diagonal F) Q.w Q.w-rotate C.U (diagonal F) Q.u Q.u|

structure Precision (p T c ζ ε : ℝ) : Prop where
  pos : 0 < c
  tiny : 0 ≤ T
  threshold : T ≤ c
  toll : T^2 ≤ c
  projection : 2*p ≤ T^2
  mixing : 9*T^2 ≤ 32*c*ζ
  radius : 4*p+2*ζ ≤ ε^2
  nn : 0 ≤ ε
  narrow : 4*ε ≤ c

theorem Precision.nonneg (h : Precision p T c ζ ε) : 0 ≤ ζ :=
  nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 9*T^2).trans h.mixing)
    (by have := h.pos; positivity)

theorem Marked.unloaded (m : Marked Q x y F c) : source C x Q.o Q.u = 0 := by
  have hh := source_sq C x Q.o Q.u
  rw [m.left] at hh
  nlinarith only [hh]

theorem Accurate.excludes (h : Accurate Q B δ p) (m : Marked Q x y F c)
    (s : Precision p T c ζ ε) (hi : First B Q.N i) (hj : First B (Q.N+1) j)
    (he : Q.F ≤ -Q.b/2) : T < |source B x i j| := by
  have ha := align (B.normal i) (C.normal Q.o) (h.zero_mode hi) s.projection
  have hb := align (B.normal j) (C.normal Q.w) (h.end_mode hj he) s.projection
  have hw := (abs_le.mp (ha.source_error hb s.tiny x)).1
  by_contra! hh
  have hn := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hn
  linarith only [hw,hn,m.loaded,s.toll,s.threshold,s.pos]

theorem Accurate.mixed (h : Accurate Q B δ p) (m : Marked Q x y F c)
    (s : Precision p T c ζ ε) (hi : First B Q.N i) (hj : First B (Q.N+1) j)
    (hr : |source B x i j| ≤ T) : mode C (B.ket j) Q.w^2 ≤ ζ := by
  have ha := align (B.normal i) (C.normal Q.o) (h.zero_mode hi) s.projection
  obtain ⟨σ,hσ,hd⟩ := ha
  have hu := h.in_plane (by linarith only [Q.pos,h.j_high hj]) hj.sector
  have hb : (B.ket j-plane C Q.u Q.w (B.ket j)) ⬝ᵥ
      (B.ket j-plane C Q.u Q.w (B.ket j)) ≤ T^2 := by
    rw [plane_err C Q.diff,B.normal]
    linarith only [s.projection,hu,h.floor]
  have he := lower_change x ((sign_norm hσ _).trans (C.normal Q.o)) (B.normal j) s.tiny hd hb
  rw [plane,Matrix.mulVec_add,mulVec_smul,mulVec_smul,smul_dotProduct,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,← C.element,← C.element,
    ← B.element] at he
  change |source B x i j - σ*(mode C (B.ket j) Q.u * source C x Q.o Q.u +
    mode C (B.ket j) Q.w * source C x Q.o Q.w)| ≤ _ at he
  rw [m.unloaded,mul_zero,zero_add] at he
  have hw := abs_sub_abs_le_abs_sub (σ*(mode C (B.ket j) Q.w*source C x Q.o Q.w)) (source B x i j)
  rw [abs_sub_comm] at hw
  have hl : |σ*(mode C (B.ket j) Q.w*source C x Q.o Q.w)| ≤ 3*T := by
    linarith only [hw,he,hr]
  have ht := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs,mul_pow,hσ,one_mul,mul_pow] at ht
  apply le_of_mul_le_mul_left _ (show 0 < 32*c by linarith [s.pos])
  linarith only [mul_le_mul_of_nonneg_left m.loaded (sq_nonneg (mode C (B.ket j) Q.w)),
    ht,s.mixing]

end DirtyBH.Res
