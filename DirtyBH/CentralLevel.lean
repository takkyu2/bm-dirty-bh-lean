module

public import DirtyBH.Frozen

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
    {b q r z a c : ℝ}

structure Central (B : Basis H) (q b a : ℝ) where
  o : Conf I
  u : Conf I
  qo : B.q o = q
  qu : B.q u = q+1
  eu : B.e u = B.e o+a
  rest : ∀ k, k ≠ o → k ≠ u → B.e o+24*b+8*b*|B.q k-q| ≤ B.e k

theorem Well.cost (h : Well B b z) (hb : 0 ≤ b) (hz : -b ≤ z) (k : Conf I) :
    -9*b+8*b*B.q k ≤ B.e k := by
  by_cases ho : k = h.o
  · rw [ho,h.eo,h.qo]; linarith only [hb]
  by_cases hu : k = h.u
  · rw [hu,h.eu,h.qu]; linarith only [hz]
  linarith only [h.rest k ho hu,hb,mul_nonneg hb (B.range k).1]

theorem Well.cost₀ (h : Well B b z) (hb : 0 ≤ b) (hz : 0 ≤ z) (k : Conf I) :
    -8*b+8*b*B.q k ≤ B.e k := by
  by_cases ho : k = h.o
  · rw [ho,h.eo,h.qo]; linarith only [hb]
  by_cases hu : k = h.u
  · rw [hu,h.eu,h.qu]; linarith only [hz]
  linarith only [h.rest k ho hu,hb,mul_nonneg hb (B.range k).1]

theorem charge_triangle (B : Basis H) (C : Basis G) (i : Conf I) (j : Conf O) (q : ℝ) :
    |B.q i + C.q j-q| ≤ B.q i + |C.q j-q| := by
  rw [add_sub_assoc]
  exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (B.range i).1])

def Well.central (h : Well B b a) (g : Frozen C q b) (d : decomposed e A H G)
    (hb : 0 ≤ b) (ha : 0 ≤ a) : Central (joinBasis d B C) q b a where
  o := pair e h.o g.o
  u := pair e h.u g.o
  qo := by simp [h.qo,g.qo]
  qu := by simp [h.qu,g.qo,add_comm]
  eu := by simp [h.eo,h.eu,add_comm]
  rest := by
    intro k hn hn'
    obtain ⟨i,j,rfl⟩ := pair_surj e k
    simp only [joinBasis.energies,h.eo,zero_add,joinBasis.q]
    have hh := mul_le_mul_of_nonneg_left (charge_triangle B C i j q) hb
    by_cases hj : j = g.o
    · have hi : i ≠ h.o := fun he => hn (by rw [he,hj])
      have hi' : i ≠ h.u := fun he => hn' (by rw [he,hj])
      subst j
      rw [g.qo,add_sub_cancel_right,abs_of_nonneg (B.range i).1]
      linarith only [h.rest i hi hi',hb,mul_nonneg hb (B.range i).1]
    linarith only [g.gap j hj,g.cost j,h.cost₀ hb ha i,hh,hb]

theorem Central.baseline (h : Central B q b a) (hb : 0 ≤ b) (ha : 0 ≤ a) (k : Conf I) :
    B.e h.o-4*b+4*b*|B.q k-q| ≤ B.e k := by
  by_cases ho : k = h.o
  · rw [ho,h.qo,sub_self,abs_zero]; linarith only [hb]
  by_cases hu : k = h.u
  · rw [hu,h.qu,add_sub_cancel_left,abs_one,h.eu]; linarith only [ha]
  linarith only [h.rest k ho hu,hb,mul_nonneg hb (abs_nonneg (B.q k-q))]

end DirtyBH.Res
