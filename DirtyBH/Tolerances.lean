module

public import DirtyBH.Picture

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

variable {q b f : ℝ}

theorem picture.near (u : picture B x y F q b f δ p c)
    (s : Precision p T c ζ ε) (hi : First B q i) (hj : Next B (q+1) j k)
    (hl : First B (q+2) l) (hr : |source B x i j| ≤ T) (hd : 0 < B.e k-B.e j)
    (hd' : B.e k-B.e j ≤ b) :
    Second B j k (4*b) ∧ 10*c ≤ source B x j l ^ 2 ∧
    c ≤ density B x k-density B x j ∧
    |density B x k-density B x j-source B x i k ^ 2| ≤ 8*ε ∧
    8*c ≤ source B x i k ^ 2 ∧
    c ≤ |density B y k-density B y j| ∧
    (∀ A, (∀ t, |F t| ≤ A) → 0 ≤ A → 4*ε*A ≤ 1/2 →
      1/2 ≤ |rotate B.U (diagonal F) k k-rotate B.U (diagonal F) j j|) := by
  obtain ⟨_,_,_,rfl,rfl,-,h,m⟩ := u
  have ⟨ha,hb,hc,he,hy⟩ := h.gain m s hi hj hl hr hd'
  exact ⟨h.near_gap hj (sub_pos.mp hd) hd',ha,hb,hc,he,hy,fun _ => h.separated m s hi hj hr hd'⟩

/-- Scalar tolerances for continuation. The initial modulus lies between
r*w and r. The two rounding grids have step d. -/
structure Tolerances (b p c K r w d η : ℝ) where
  T : ℝ
  ε : ℝ
  ζ : ℝ
  L : ℝ
  M : ℝ
  a : ℝ
  e : ℝ
  α : ℝ
  m : ℝ
  u : ℝ
  prec : Precision p T c ζ ε
  positive : 0 < r
  width : 0 < d
  fine : d < m
  small : m ≤ b/2
  band : r+2*d ≤ b
  twice : 2*d ≤ r
  time : 0 ≤ L
  absErr : 0 ≤ a
  half : 2*a ≤ 1
  relative : 0 ≤ e
  shift : 3*a ≤ e*c
  floor : 0 < α
  tail : 3*Real.exp (-L) ≤ a*α
  contact : 6*L*(4*ε) ≤ a
  transfer : 8*ε ≤ a
  reserve : 0 ≤ u
  loss : Real.exp (-u) ≤ c
  margin : 2*u*m ≤ r
  exponent : 0 ≤ M
  total : 2*K+e*(Real.log b-Real.log r) ≤ M
  initial : α < r*w/Real.exp M
  final : b*Real.exp M < T
  gain : η*2*Real.exp M ≤ w*b*c

section
variable {K' r w d : ℝ} (h : Tolerances b p c K' r w d η)
include h

theorem Tolerances.lower : r ≤ b := by linarith only [h.width,h.band]
theorem Tolerances.pos : 0 < b := h.positive.trans_le h.lower
theorem Tolerances.exp : 1 ≤ Real.exp h.M := Real.one_le_exp_iff.mpr h.exponent

theorem Tolerances.init {x : ℝ} (hl : r*w ≤ x) (hu : x ≤ r) :
    h.α < x ∧ x < h.T ∧ h.α*b < x*b/Real.exp h.M ∧ x*b*Real.exp h.M < h.T*r := by
  have he : 0 < Real.exp h.M := Real.exp_pos _
  have ha := h.initial.trans_le (div_le_div_of_nonneg_right hl he.le)
  have ha' := (lt_div_iff₀ he).mp ha
  have hb := mul_le_mul_of_nonneg_left h.exp h.pos.le
  have ht := mul_lt_mul_of_pos_left h.final h.positive
  have hn := mul_le_mul_of_nonneg_right hu (mul_pos h.pos he).le
  refine ⟨?_,?_,?_,?_⟩
  · exact lt_of_le_of_lt (le_mul_of_one_le_right h.floor.le h.exp) ha'
  · linarith only [hb,h.final,h.lower,hu]
  · rw [lt_div_iff₀ he]
    linarith only [mul_lt_mul_of_pos_right ha' h.pos]
  · linarith only [ht,hn]

theorem Tolerances.result {x y D : ℝ} (hl : r*w ≤ x) (hy : 0 ≤ y)
    (hd : D ≤ r+2*d) (hh : x*b/Real.exp h.M ≤ y * min D b) : η ≤ y*c := by
  have hn := mul_le_mul_of_nonneg_left ((min_le_left D b).trans
    (hd.trans (show r+2*d ≤ 2*r by linarith only [h.twice]))) hy
  have hh' := (div_le_iff₀ (Real.exp_pos _)).mp (hh.trans hn)
  apply le_of_mul_le_mul_right _ (show 0 < 2*r*Real.exp h.M from
    mul_pos (mul_pos (by norm_num) h.positive) (Real.exp_pos _))
  linarith only [mul_le_mul_of_nonneg_left h.gain h.positive.le,
    mul_le_mul_of_nonneg_right hl (mul_pos h.pos h.prec.pos).le,
    mul_le_mul_of_nonneg_right hh' h.prec.pos.le]

end

end DirtyBH.Res
