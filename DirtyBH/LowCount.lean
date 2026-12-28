module

public import DirtyBH.CloseLow

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {K : Mat I} {B : Basis H} {C : Basis K} {q E d a p L : ℝ}
    {i j k r s u : Conf I}

theorem row_unit (B : Basis H) (C : Basis K) (i : Conf I) :
    ∑ k, mode B (C.ket k) i ^ 2 = 1 := by
  simp only [mode_symm C B _ i,mode_norm,B.normal]

theorem row_two (B : Basis H) (C : Basis K) (i : Conf I) (h : s ≠ r) :
    mode B (C.ket r) i^2 + mode B (C.ket s) i^2 ≤ 1 := by
  have ha := sum_le_sum_of_subset_of_nonneg (f := fun k => mode B (C.ket k) i^2)
    (subset_univ ({r,s} : Finset _)) (fun _ _ _ => sq_nonneg _)
  simpa [row_unit B C,Ne.symm h] using ha

theorem row_three (B : Basis H) (C : Basis K) (i : Conf I)
    (h : s ≠ r) (h₁ : u ≠ r) (h₂ : u ≠ s) :
    mode B (C.ket r) i^2 + mode B (C.ket s) i^2 + mode B (C.ket u) i^2 ≤ 1 := by
  have ha := sum_le_sum_of_subset_of_nonneg (f := fun k => mode B (C.ket k) i^2)
    (subset_univ ({r,s,u} : Finset _)) (fun _ _ _ => sq_nonneg _)
  simpa [row_unit B C,Ne.symm h,Ne.symm h₁,Ne.symm h₂,add_assoc] using ha

theorem closeLow.one_gap (h : closeLow B C E a) (hL : L ≤ E) (hd : 0 < d)
    (ha : a^2 ≤ d^2*p) (hp : p < 1/2)
    (hi : B.e i ≤ L) (hs : ∀ k, C.q k = B.q i → k ≠ r → L+d ≤ C.e k)
    (j) (hn : j ≠ i) (hq : B.q j = B.q i) : L < B.e j := by
  by_contra! he
  have h₁ := h.single (hi.trans hL) hd ha r (fun k he hk =>
    (add_le_add_left hi _).trans (hs _ he hk))
  have h₂ := h.single (he.trans hL) hd ha r (fun k he' hk =>
    (add_le_add_left he _).trans (hs _ (he'.trans hq) hk))
  linarith only [row_two C B r hn,h₁,h₂,hp]

theorem closeLow.two_gap (h : closeLow B C E a) (hL : L ≤ E) (hd : 0 < d)
    (ha : a^2 ≤ d^2*p) (hp : p < 1/3)
    (hi : B.e i ≤ L) (hj : B.e j ≤ L) (hn : j ≠ i) (hq : B.q j = B.q i)
    (hrs : s ≠ r) (hs : ∀ k, C.q k = B.q i → k ≠ r → k ≠ s → L+d ≤ C.e k)
    (k) (hki : k ≠ i) (hkj : k ≠ j) (hk : B.q k = B.q i) : L < B.e k := by
  by_contra! he
  have hw m (hm : B.e m ≤ L) (hm' : B.q m = B.q i) := h.two (hm.trans hL) hd ha r s hrs
    (fun l hl hl' hl'' => (add_le_add_left hm _).trans (hs l (hl.trans hm') hl' hl''))
  linarith only [row_three C B r hn hki hkj,row_three C B s hn hki hkj,
    hw i hi rfl,hw j hj hq,hw k he hk,hp]

theorem closeLow.second_upper (h : closeLow C B E a) (hL : L ≤ E) (hd : 0 < d)
    (ha : a^2 ≤ d^2*p) (hp : p < 1/2) (hf : Next B q i j)
    (hr : C.e r ≤ L) (hs : C.e s ≤ L) (hn : s ≠ r) (hq : C.q s = C.q r)
    (h₀ : C.q r = q) : B.e j < L+d := by
  by_contra! he
  exact hs.not_gt (h.one_gap hL hd ha hp hr
    (r := i) (fun k hk hn => he.trans (hf.high k hn (hk.trans h₀))) s hn hq)

end DirtyBH.Res
