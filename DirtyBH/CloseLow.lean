module

public import DirtyBH.AlmostEigen

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {K : Mat I} {B : Basis H} {C : Basis K} {q E d a : ℝ}
    {i j k : Conf I}

def closeLow (B : Basis H) (C : Basis K) (E a : ℝ) :=
  ∀ i, B.e i ≤ E → almost C (B.ket i) (B.e i) a

theorem closeLow.near (h : closeLow B C E a) (ha : 0 ≤ a) (hi : B.e i ≤ E) :
    ∃ k, C.q k = B.q i ∧ |C.e k-B.e i| ≤ a := (h i hi).near (B.fixed i) (B.normal i) ha

theorem closeLow.weight (h : closeLow B C E a) (hi : B.e i ≤ E)
    (hd : 0 < d) {p : ℝ} (ha : a^2 ≤ d^2*p) (S : Finset (Conf I))
    (he : ∀ k, C.q k = B.q i → k ∉ S → B.e i + d ≤ C.e k) :
    1-p ≤ ∑ k ∈ S, mode C (B.ket i) k ^ 2 := by
  apply (h i hi).weight (B.fixed i) (B.normal i) hd ha
  intro k hq hk
  exact (le_sub_iff_add_le'.mpr (he k hq hk)).trans (le_abs_self _)

theorem closeLow.single (h : closeLow B C E a) (hi : B.e i ≤ E)
    (hd : 0 < d) {p : ℝ} (ha : a^2 ≤ d^2*p) (j : Conf I)
    (he : ∀ k, C.q k = B.q i → k ≠ j → B.e i + d ≤ C.e k) :
    1-p ≤ mode C (B.ket i) j ^ 2 := by
  simpa using h.weight hi hd ha {j} (fun k hq hk => he k hq (by simpa using hk))

theorem closeLow.two (h : closeLow B C E a) (hi : B.e i ≤ E)
    (hd : 0 < d) {p : ℝ} (ha : a^2 ≤ d^2*p) (j k : Conf I) (hn : k ≠ j)
    (he : ∀ r, C.q r = B.q i → r ≠ j → r ≠ k → B.e i + d ≤ C.e r) :
    1-p ≤ mode C (B.ket i) j ^ 2 + mode C (B.ket i) k ^ 2 := by
  simpa [Ne.symm hn] using h.weight hi hd ha {j,k} (fun r hq hr => by
    simp only [mem_insert,mem_singleton,not_or] at hr
    exact he r hq hr.1 hr.2)

theorem mode_symm (B : Basis H) (C : Basis K) (i j : Conf I) :
    mode C (B.ket i) j = mode B (C.ket j) i := dotProduct_comm _ _

theorem first_upper {j : Conf I} (h : closeLow C B E a) (ha : 0 ≤ a)
    (hf : First B q i) (hq : C.q j = q) (hj : C.e j ≤ E) :
    B.e i ≤ C.e j + a := by
  obtain ⟨k,hk,he⟩ := h.near ha hj
  linarith only [hf.low k (hk.trans hq),(abs_le.mp he).2]

theorem first_lower {l : ℝ} (h : closeLow B C E a) (ha : 0 ≤ a)
    (hq : B.q i = q) (hl : ∀ j, C.q j = q → l ≤ C.e j) (hE : l ≤ E) :
    l-a ≤ B.e i := by
  rcases le_total (B.e i) E with hi|hi
  · obtain ⟨k,hk,he⟩ := h.near ha hi
    linarith only [hl k (hk.trans hq),(abs_le.mp he).2]
  · linarith

end DirtyBH.Res
