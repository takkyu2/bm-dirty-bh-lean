module

public import DirtyBH.Pencil

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : ℝ → I → ℝ} {D : ∀ z, Basis (ham (v z) μ J)} {i j k l : ℝ → Conf I}
    {q a b z : ℝ} {x : I}

theorem transfer_ct (h : shiftAt (fun z => ham (v z) μ J) x a)
    (hi : Branch D i a) (hj : Branch D j a) :
    ContinuousAt (transfer D i j x) a := by
  have hh : transfer D i j x = fun z => |signed D i j x a z| := by
    funext z
    rw [signed_eq,transfer,abs_mul,abs_mul]
    unfold phase
    split <;> split <;> simp
  rw [hh]
  exact (derive_signed h hi hj).continuousAt.abs

def spacing {F : ℝ → Mat I} (D : ∀ z, Basis (F z)) (i j l : ℝ → Conf I) :=
  fun z => level D l z + level D i z - 2*level D j z

/-- Choose sector representatives afresh at every potential. Degeneracies are allowed. -/
structure Series (D : ∀ z, Basis (ham (v z) μ J)) (q : ℝ)
    (i j k l : ℝ → Conf I) : Prop where
  zero : ∀ z, First (D z) q (i z)
  one : ∀ z, Next (D z) (q+1) (j z) (k z)
  two : ∀ z, First (D z) (q+2) (l z)

theorem make_series (D : ∀ z, Basis (ham (v z) μ J))
    {H₀ : Mat I} {B : Basis H₀} {i₀ j₀ k₀ l₀ : Conf I}
    (hi : First B q i₀) (hj : Next B (q+1) j₀ k₀) (hl : First B (q+2) l₀) :
    ∃ i j k l, Series D q i j k l := by
  choose i hi' using fun z => hi.copy (D z)
  choose j k hj' using fun z => hj.copy (D z)
  choose l hl' using fun z => hl.copy (D z)
  exact ⟨i,j,k,l,hi',hj',hl'⟩

theorem Series.delta (s : Series D q i j k l) (h : pencil (fun z => ham (v z) μ J) x) :
    Continuous (splitting D j k) :=
  (h.next s.one).sub (h.first (fun z => (s.one z).toFirst))

theorem Series.space (s : Series D q i j k l) (h : pencil (fun z => ham (v z) μ J) x) :
    Continuous (spacing D i j l) :=
  ((h.first s.two).add (h.first s.zero)).sub (continuous_const.mul
    (h.first (fun z => (s.one z).toFirst)))

theorem Series.transfer (s : Series D q i j k l) (h : pencil (fun z => ham (v z) μ J) x)
    (h₀ : stays (D a) (i a) b) (hb : 0 < b) (hd : 0 < splitting D j k a) :
    ContinuousAt (Res.transfer D i j x) a :=
  transfer_ct (h.atPoint a) (h.first_branch s.zero h₀ hb)
    (h.first_branch (fun z => (s.one z).toFirst) (s.one a).stays hd)

end DirtyBH.Res
