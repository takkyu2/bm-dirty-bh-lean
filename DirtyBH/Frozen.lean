module

public import DirtyBH.PairMeasure

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Block
variable {O K : Type} [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
    {G : Mat O} {A : Mat K}


variable {e : I ⊕ O ≃ K} {B : Basis H} {C : Basis G}
    {b q r z : ℝ}

/-- A fixed reservoir with a unique ground column, gap and cost per
unit change in the charge. -/
structure Frozen (B : Basis H) (q b : ℝ) where
  o : Conf I
  qo : B.q o = q
  gap : ∀ k, k ≠ o → B.e o+64*b ≤ B.e k
  cost : ∀ k, B.e o+64*b*|B.q k-q| ≤ B.e k

/-- Vacuum and one-particle column of a single well. -/
structure Well (B : Basis H) (b z : ℝ) where
  o : Conf I
  u : Conf I
  qo : B.q o = 0
  qu : B.q u = 1
  eo : B.e o = 0
  eu : B.e u = z
  rest : ∀ k, k ≠ o → k ≠ u → 64*b*(1+B.q k) ≤ B.e k

theorem Frozen.le (h : Frozen B q b) (hb : 0 ≤ b) (k) : B.e h.o ≤ B.e k :=
  (le_add_of_nonneg_right (by positivity)).trans (h.cost k)

def Well.frozen (h : Well B b z) (hb : 0 ≤ b) (hz : 64*b ≤ z) : Frozen B 0 b where
  o := h.o
  qo := h.qo
  gap := by
    intro k hn
    rw [h.eo,zero_add]
    by_cases hh : k = h.u
    · rwa [hh,h.eu]
    linarith only [h.rest k hn hh,mul_nonneg hb (B.range k).1]
  cost := by
    intro k
    rw [h.eo,zero_add,sub_zero,abs_of_nonneg (B.range _).1]
    by_cases ho : k = h.o
    · rw [ho,h.qo,h.eo,mul_zero]
    by_cases hu : k = h.u
    · rwa [hu,h.qu,h.eu,mul_one]
    linarith only [h.rest k ho hu,hb]

def Frozen.join (h : Frozen B q b) (g : Frozen C r b) (d : decomposed e A H G)
    (hb : 0 ≤ b) : Frozen (joinBasis d B C) (q+r) b where
  o := pair e h.o g.o
  qo := by simp [h.qo,g.qo]
  gap := by
    intro k hn
    obtain ⟨i,j,rfl⟩ := pair_surj e k
    simp only [joinBasis.energies]
    by_cases hi : i = h.o
    · subst i
      have hj : j ≠ g.o := fun he => hn (by rw [he])
      linarith only [g.gap j hj]
    linarith only [h.gap i hi,g.le hb j]
  cost := by
    intro k
    obtain ⟨i,j,rfl⟩ := pair_surj e k
    simp only [joinBasis.energies,joinBasis.q]
    rw [add_sub_add_comm]
    linarith only [h.cost i,g.cost j,
      mul_le_mul_of_nonneg_left (abs_add_le (B.q i-q) (C.q j-r)) hb]

end DirtyBH.Res
