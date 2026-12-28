module

public import DirtyBH.Family

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : I → ℝ} {B : Basis (ham v μ J)} {i j k l p : Conf I} {q a b z u d : ℝ}

def restrictedMin (B : Basis H) (q : ℝ) :=
  ∀ p, (∀ m, B.e p ≤ B.e m) → B.q p = q ∨ B.q p = q+1 ∨ B.q p = q+2

theorem First.move (h : First B q i) (u : ℝ) : First (B.move u) q i := by
  refine ⟨h.sector,?_⟩
  intro k hk
  change B.q k = q at hk
  change B.e i-u*B.q i ≤ B.e k-u*B.q k
  rw [h.sector,hk]
  linarith only [h.low k hk]

theorem First.minimal (h : First B q i) (hg : stays B i d) (hd : 0 < d)
    (hp : B.q p = q) (he : B.e p ≤ B.e i) : p = i := by
  by_contra hn
  linarith only [hg p hn (hp.trans h.sector.symm),hd,he]

theorem hard_cross (h₀ : First B q i) (h₁ : First B (q+1) j) (h₂ : First B (q+2) l)
    (hi : stays B i a) (hj : stays B j b) (ha : 0 < a) (hb : 0 < b)
    (hw : 0 < B.e l+B.e i-2*B.e j) (hu : u = B.e j-B.e i)
    (hr : restrictedMin (B.move u) q) : Cross (B.move u) i j := by
  let C := B.move u
  have he : C.e j = C.e i := by
    change B.e j-u*B.q j = B.e i-u*B.q i
    rw [h₀.sector,h₁.sector,hu]; ring
  have hl : C.e i < C.e l := by
    change B.e i-u*B.q i < B.e l-u*B.q l
    rw [h₀.sector,h₂.sector,hu]; linarith only [hw]
  have hmin (p) (hp : ∀ m, C.e p ≤ C.e m) : p = i ∨ p = j := by
    rcases hr p hp with h|h|h
    · exact Or.inl ((h₀.move u).minimal (moved_stays hi u) ha h (hp i))
    · exact Or.inr ((h₁.move u).minimal (moved_stays hj u) hb h (hp j))
    · exact False.elim (hl.not_ge (((h₂.move u).low p h).trans (hp i)))
  have hh (m) : C.e i ≤ C.e m := by
    obtain ⟨p,_,hp⟩ := exists_min_image univ C.e univ_nonempty
    have hp' := fun m => hp m (mem_univ m)
    rcases hmin p hp' with h|h
    · rw [← h]; exact hp' m
    · rw [← he,← h]; exact hp' m
  refine ⟨h₁.sector.trans (congrArg (· + 1) h₀.sector.symm),he,hh,?_⟩
  exact fun p h => hmin p fun m => h.le.trans (hh m)

theorem hard_low (h₀ : First B q i) (h₁ : First B (q+1) j) (h₂ : First B (q+2) l)
    (hj : stays B j b) (hb : 0 < b) (hu : B.e j-B.e i < u) (hv : u < B.e l-B.e j)
    (hr : restrictedMin (B.move u) q) : uniqueLow (B.move u) j := by
  let C := B.move u
  have hi : C.e j < C.e i := by
    change B.e j-u*B.q j < B.e i-u*B.q i
    rw [h₀.sector,h₁.sector]; linarith only [hu]
  have hl : C.e j < C.e l := by
    change B.e j-u*B.q j < B.e l-u*B.q l
    rw [h₁.sector,h₂.sector]; linarith only [hv]
  have hmin (p) (hp : ∀ m, C.e p ≤ C.e m) : p = j := by
    rcases hr p hp with h|h|h
    · exact False.elim (hi.not_ge (((h₀.move u).low p h).trans (hp j)))
    · exact (h₁.move u).minimal (moved_stays hj u) hb h (hp j)
    · exact False.elim (hl.not_ge (((h₂.move u).low p h).trans (hp j)))
  obtain ⟨p,_,hp⟩ := exists_min_image univ C.e univ_nonempty
  have he := hmin p fun m => hp m (mem_univ m)
  subst p
  intro k h
  exact lt_of_not_ge fun he => h (hmin k fun m => he.trans (hp m (mem_univ m)))

end DirtyBH.Res
