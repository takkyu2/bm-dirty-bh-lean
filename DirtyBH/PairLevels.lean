module

public import DirtyBH.CentralLevel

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

theorem Well.diff (h : Well B b z) : h.u ≠ h.o := by
  intro he
  have hq := h.qu
  rw [he,h.qo] at hq
  norm_num at hq

theorem Well.rest_pair (h : Well B b z) (g : Central C q b a) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hz : -b ≤ z) (i : Conf I) (j : Conf O)
    (hr : (i ≠ h.o ∧ i ≠ h.u) ∨ (j ≠ g.o ∧ j ≠ g.u)) :
    C.e g.o+12*b+4*b*|B.q i+C.q j-q| ≤ B.e i+C.e j := by
  have hh := mul_le_mul_of_nonneg_left (charge_triangle B C i j q) hb
  have hi := mul_nonneg hb (B.range i).1
  rcases hr with hi'|hj
  · linarith only [g.baseline hb ha j,h.rest i hi'.1 hi'.2,hh,hi,hb]
  linarith only [g.rest j hj.1 hj.2,h.cost hb hz i,hh,hi,hb,
    mul_nonneg hb (abs_nonneg (C.q j-q))]

def Well.quartet (h : Well B b z) (g : Central C q b a) (d : decomposed e A H G)
    (hb : 0 < b) (ha : 0 ≤ a) (ha' : a ≤ b/100) (hz : -b ≤ z) :
    Quartet (joinBasis d B C) where
  N := q
  E := C.e g.o
  A := a
  F := z
  b := b
  o := pair e h.o g.o
  u := pair e h.o g.u
  w := pair e h.u g.o
  r := pair e h.u g.u
  diff := by simp [h.diff]
  qo := by simp [h.qo,g.qo]
  qu := by simp [h.qo,g.qu]
  qw := by simp [h.qu,g.qo,add_comm]
  qr := by rw [joinBasis.q,h.qu,g.qu]; ring
  eo := by simp [h.eo]
  eu := by simp [h.eo,g.eu]
  ew := by simp [h.eu,add_comm]
  er := by simp [h.eu,g.eu,add_comm]
  pos := hb
  a₀ := ha
  a₁ := ha'
  f₀ := hz
  rest := by
    intro k ho hu hw hr
    obtain ⟨i,j,rfl⟩ := pair_surj e k
    rw [joinBasis.energies,joinBasis.q]
    apply h.rest_pair g hb.le ha hz
    simp only [Ne,pair_eq] at ho hu hw hr
    tauto

end DirtyBH.Res
