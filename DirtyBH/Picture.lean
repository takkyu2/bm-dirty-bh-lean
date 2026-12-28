module

public import DirtyBH.Measured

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

/-- Information at one setting of the mobile potential. The cut matrix
and its basis may vary freely as the potential varies. -/
def picture (B : Basis H) (x y : I) (F : Vec I) (q b f δ p c : ℝ) :=
  ∃ (K : Mat I) (C : Basis K) (Q : Quartet C),
    Q.N = q ∧ Q.b = b ∧ Q.F = f ∧ Accurate Q B δ p ∧ Marked Q x y F c

variable {q b f : ℝ}

theorem picture.gap (u : picture B x y F q b f δ p c) (hi : First B q i) :
    stays B i b := by
  obtain ⟨_,_,_,rfl,rfl,-,h,-⟩ := u
  exact h.zero_gap hi

theorem picture.range (u : picture B x y F q b f δ p c) (hi : First B q i)
    (hj : First B (q+1) j) : -2*b ≤ B.e j-B.e i ∧ B.e j-B.e i ≤ b/10 := by
  obtain ⟨_,_,_,rfl,rfl,-,h,-⟩ := u
  exact h.beta_range hi hj

theorem picture.full {v : I → ℝ} {B : Basis (ham v μ J)}
    (u : picture B x y F q b f δ p c) (hi : First B q i) {s : ℝ} (hs : |s| ≤ 3*b) :
    restrictedMin (B.move s) q := by
  obtain ⟨_,_,_,rfl,rfl,-,h,-⟩ := u
  exact h.restricted hi hs

theorem picture.end (u : picture B x y F q b f δ p c)
    (s : Precision p T c ζ ε) (hi : First B q i) (hj : First B (q+1) j)
    (hf : f ≤ -b/2) : T < |source B x i j| := by
  obtain ⟨_,_,_,rfl,rfl,rfl,h,m⟩ := u
  exact h.excludes m s hi hj hf

theorem picture.far (u : picture B x y F q b f δ p c)
    (hj : Next B (q+1) j k) (hf : 2*b ≤ f) : b < B.e k-B.e j := by
  obtain ⟨_,_,_,rfl,rfl,rfl,h,-⟩ := u
  exact h.far_gap hj hf

theorem picture.margin (u : picture B x y F q b f δ p c) (hi : First B q i)
    (hj : Next B (q+1) j k) (hl : First B (q+2) l)
    (hd : b < B.e k-B.e j) : b/2 < B.e l+B.e i-2*B.e j := by
  obtain ⟨_,_,_,rfl,rfl,-,h,-⟩ := u
  exact h.margin hi hj hl hd

theorem picture.scarce (u : picture B x y F q b f δ p c)
    (s : Precision p T c ζ ε) (hi : First B q i) (hj : First B (q+1) j)
    (hr : |source B x i j| ≤ T) : density B x i + density B x j ≤ 4*ε := by
  obtain ⟨_,_,_,rfl,-,-,h,m⟩ := u
  exact h.scarce m s hi hj hr

end DirtyBH.Res
