module

public import DirtyBH.Bridge
public import DirtyBH.Constants

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {d : I → I → ℕ}

theorem cap_exp (n : ℕ) : cap (len n) = 2^(2+8*n) := by
  exact_mod_cast cap_len n

theorem closed_of_lacks (ht : 0 < t) (μ β : ℝ) (n : ℕ) {l k a : ℕ}
    (hl : len n = l) (hk : cap l ≤ 2^k) (ha : A n ≤ a) :
    miss d J t μ β (len n) (rate n) ⊆ lacks d J t μ β l k a := by
  subst l
  intro v hv
  by_contra h
  apply hv
  intro x y hxy
  have he : toll t k * susc (ham v μ J) β x y ≤ dyad a :=
    le_of_not_gt fun hh => h ⟨x,y,hxy,hh⟩
  by_cases hs : 0 ≤ susc (ham v μ J) β x y
  · have hc : Scale.cost t (len n) ≤ toll t k := mul_le_mul_of_nonneg_left
      (by exact_mod_cast hk) (by positivity)
    exact (mul_le_mul_of_nonneg_right hc hs).trans (he.trans (dyad_anti ha))
  · exact (mul_nonpos_of_nonneg_of_nonpos (cost_pos ht (len_pos n)).le
      (le_of_not_ge hs)).trans (rate_pos n).le

set_option exponentiation.threshold 512 in
theorem launch (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 ≤ β)
    (μ : ℝ) (g : Layout d J t) (hi : Fintype.card I ≤ cap (len 41)) :
    (iid I W).real (miss d J t μ β (len 41) (rate 41)) ≤ fail 41 := by
  let _ := iid_prob (I := I) hW
  have hs : cap (len 41) ≤ 2^sizeB 33 := by decide
  have hl : len 41 = 8*unitB 33 := by decide
  have hg : A 41 ≤ gainB 33 := by decide
  have hp : P 41 ≤ lossB 33 := by decide
  have hh := relay g hW ht ht' hb μ 33 (hi.trans hs) (by intro h; contradiction)
  rw [hl] at hs
  exact (measureReal_mono (closed_of_lacks ht μ β 41 hl hs hg)).trans
    (hh.trans (dyad_anti hp))

theorem wide_cost (hW : 0 < W) (ht : t ≤ W/850) (n : ℕ) (hn : 41 ≤ n) :
    Scale.cost t (len (n+1)) * ((rate n)^8 * (8/width W (n+1))) ≤ rate (n+1) := by
  rw [Scale.cost,cap_len,width,show T (n+1) = 2*(2+8*(n+1))+P (n+1)+2 by unfold T; omega]
  refine fee (a := A n) (a' := A (n+1)) (p := P (n+1)) (k := 2+8*(n+1)) hW ht ?_
  unfold P A
  simp only [pow_succ]
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ,pow_succ]; omega

end DirtyBH.Barrier
