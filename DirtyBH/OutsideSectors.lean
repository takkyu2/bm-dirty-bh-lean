module

public import DirtyBH.LowPositions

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

theorem Basis.range (B : Basis H) (i : Conf I) : B.q i ∈ Set.Icc (0:ℝ) (Fintype.card I) := by
  obtain ⟨m,hm⟩ := column_ne B.U i
  rw [← B.sector m i hm]
  exact mass_range _

theorem Basis.qdiff (B : Basis H) (i j : Conf I) :
    |B.q j - B.q i| ≤ (Fintype.card I:ℝ) := by
  rw [abs_le]
  constructor <;> linarith only [(B.range i).1,(B.range i).2,(B.range j).1,(B.range j).2]

theorem Accurate.outside (h : Accurate Q B δ p) (t : Conf I)
    (h₀ : B.q t ≠ Q.N) (h₁ : B.q t ≠ Q.N+1) (h₂ : B.q t ≠ Q.N+2) :
    Q.E + 12*Q.b + 4*Q.b*|B.q t-Q.N| - δ ≤ B.e t := by
  have hq : |B.q t-Q.N| ≤ (Fintype.card I:ℝ) := by
    rw [← Q.qo,abs_le]
    constructor <;> linarith only [(B.range t).1,(B.range t).2,(C.range Q.o).1,(C.range Q.o).2]
  refine first_lower h.into h.nn (i := t) rfl ?_ ?_
  · intro k hk
    rw [← hk]
    apply Q.rest
    · exact fun he => h₀ (hk.symm.trans (he ▸ Q.qo))
    · exact fun he => h₁ (hk.symm.trans (he ▸ Q.qu))
    · exact fun he => h₁ (hk.symm.trans (he ▸ Q.qw))
    · exact fun he => h₂ (hk.symm.trans (he ▸ Q.qr))
  unfold Quartet.limit
  linarith only [Q.pos,mul_le_mul_of_nonneg_left hq Q.pos.le,
    mul_nonneg Q.pos.le (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

theorem Accurate.restricted {v : I → ℝ} {B : Basis (ham v μ J)}
    (h : Accurate Q B δ p) (hi : First B Q.N i) {u : ℝ} (hu : |u| ≤ 3*Q.b) :
    restrictedMin (B.move u) Q.N := by
  intro t ht
  change B.q t = _ ∨ B.q t = _ ∨ B.q t = _
  by_contra! hn
  have he := ht i
  change B.e t-u*B.q t ≤ B.e i-u*B.q i at he
  rw [hi.sector] at he
  have hd : u*(B.q t-Q.N) ≤ 3*Q.b*|B.q t-Q.N| := (le_abs_self (u*(B.q t-Q.N))).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  linarith only [h.outside t hn.1 hn.2.1 hn.2.2,he,hd,h.small,(abs_le.mp (h.zero hi)).2,
    Q.pos,mul_nonneg Q.pos.le (abs_nonneg (B.q t-Q.N))]

end DirtyBH.Res
