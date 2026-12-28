module

public import DirtyBH.LowCount

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

/-- The four reference products obtained by filling neither well, the
central well, the mobile well, or both. The other columns are controlled
by a gap and a bound on the cost of changing the charge. -/
structure Quartet (C : Basis H) where
  N : ℝ
  E : ℝ
  A : ℝ
  F : ℝ
  b : ℝ
  o : Conf I
  u : Conf I
  w : Conf I
  r : Conf I
  diff : w ≠ u
  qo : C.q o = N
  qu : C.q u = N+1
  qw : C.q w = N+1
  qr : C.q r = N+2
  eo : C.e o = E
  eu : C.e u = E+A
  ew : C.e w = E+F
  er : C.e r = E+A+F
  pos : 0 < b
  a₀ : 0 ≤ A
  a₁ : A ≤ b/100
  f₀ : -b ≤ F
  rest : ∀ k, k ≠ o → k ≠ u → k ≠ w → k ≠ r →
    E + 12*b + 4*b*|C.q k-N| ≤ C.e k

variable {K : Mat I} {B : Basis H} {C : Basis K} {i j k l : Conf I}
    {δ p : ℝ} {Q : Quartet C}

def Quartet.limit (Q : Quartet C) :=
  Q.E + (100 + 5*(Fintype.card I:ℝ))*Q.b

structure Accurate (Q : Quartet C) (B : Basis H) (δ p : ℝ) : Prop where
  into : closeLow B C Q.limit δ
  back : closeLow C B Q.limit δ
  nn : 0 ≤ δ
  small : δ ≤ Q.b/100
  projection : δ^2 ≤ (Q.b/8)^2*p
  tiny : p < 1/4

theorem Quartet.high (Q : Quartet C) : Q.E + 12*Q.b ≤ Q.limit := by
  unfold limit
  linarith only [Q.pos,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) Q.pos.le]

theorem Quartet.floor (Q : Quartet C) (t : Conf I)
    (h₀ : t ≠ Q.o) (h₁ : t ≠ Q.u) (h₂ : t ≠ Q.w) (h₃ : t ≠ Q.r) :
    Q.E + 12*Q.b ≤ C.e t :=
  (le_add_of_nonneg_right (mul_nonneg (by linarith [Q.pos]) (abs_nonneg _))).trans
    (Q.rest t h₀ h₁ h₂ h₃)

theorem Quartet.empty (Q : Quartet C) (t : Conf I) (hq : C.q t = Q.N) (h : t ≠ Q.o) :
    Q.E + 12*Q.b ≤ C.e t := by
  refine Q.floor t h ?_ ?_ ?_ <;> intro e <;> subst t <;>
    linarith only [hq,Q.qu,Q.qw,Q.qr]

theorem Quartet.single (Q : Quartet C) (t : Conf I) (hq : C.q t = Q.N+1)
    (h : t ≠ Q.u) (h' : t ≠ Q.w) : Q.E + 12*Q.b ≤ C.e t := by
  refine Q.floor t ?_ h h' ?_ <;> intro e <;> subst t <;> linarith only [hq,Q.qo,Q.qr]

theorem Quartet.filled (Q : Quartet C) (t : Conf I) (hq : C.q t = Q.N+2) (h : t ≠ Q.r) :
    Q.E + 12*Q.b ≤ C.e t := by
  refine Q.floor t ?_ ?_ ?_ h <;> intro e <;> subst t <;> linarith only [hq,Q.qo,Q.qu,Q.qw]

theorem Quartet.minimum (Q : Quartet C) (t : Conf I) (hq : C.q t = Q.N+1) :
    Q.E + min Q.A Q.F ≤ C.e t := by
  by_cases h : t = Q.u
  · rw [h,Q.eu]; exact add_le_add_right (min_le_left _ _) _
  by_cases h' : t = Q.w
  · rw [h',Q.ew]; exact add_le_add_right (min_le_right _ _) _
  linarith only [Q.single t hq h h',Q.pos,Q.a₁,min_le_left Q.A Q.F]

theorem Accurate.floor (h : Accurate Q B δ p) : 0 ≤ p := by
  have hp : 0 < (Q.b/8)^2 := by have := Q.pos; positivity
  exact nonneg_of_mul_nonneg_right ((sq_nonneg δ).trans h.projection) hp

end DirtyBH.Res
