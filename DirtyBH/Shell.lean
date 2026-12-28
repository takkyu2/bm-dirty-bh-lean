module

public import DirtyBH.WrapBox

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {d : I → I → ℕ} {L : ℕ}

omit [DecidableEq I] in
theorem disjoint_balls (g : Layout d J t) {x y : I} {l : ℕ}
    (h : 2*l ≤ d x y) : Disjoint (ball d x l) (ball d y l) := by
  rw [Finset.disjoint_left]
  intro z hx hy
  have hx' := mem_ball.mp hx
  have hy' := mem_ball.mp hy
  have he := g.tri x z y
  rw [g.sym z y] at he
  omega

theorem shell (g : Layout d J t) (x : I) (f : I → ℝ) (hf : ∀ i, f i ≤ 1)
    (hs : ∀ n y, 2 * len n ≤ d x y → f y ≤ 4 * err n) (n : ℕ) :
    (∑ y ∈ ball d x (2*len n), f y) ≤ 16 + 32 * (loss 0 - loss n) := by
  induction n with
  | zero =>
    have h := g.size x 2 (by decide)
    refine (sum_le_sum (fun i _ => hf i)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one,sub_self,mul_zero,add_zero]
    change ((ball d x 2).card:ℝ) ≤ 16
    exact_mod_cast (show (ball d x 2).card ≤ 16 from h)
  | succ n ih =>
    let S := ball d x (2*len n)
    let T := ball d x (2*len (n+1))
    have hsub : S ⊆ T := by
      intro y hy
      exact mem_ball.mpr ((mem_ball.mp hy).trans_le (by rw [len_succ]; omega))
    have hc : ((T \ S).card:ℝ) ≤ 4 * (cap (len (n+1)):ℝ) := by
      have hh := (card_le_card (Finset.sdiff_subset (s := T) (t := S))).trans
        (g.size x (2*len (n+1)) (Nat.mul_pos (by decide) (len_pos (n+1))))
      rw [show cap (2*len (n+1)) = 4 * cap (len (n+1)) by unfold cap; ring] at hh
      exact_mod_cast hh
    have hbound : (∑ i ∈ T \ S, f i) ≤ 16 * loss n := by
      refine (sum_le_sum (fun y hy => hs n y (le_of_not_gt
        fun h => (mem_sdiff.mp hy).2 (mem_ball.mpr h)))).trans ?_
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc (by have := err_pos n; positivity)).trans ?_
      linarith [cap_error n]
    rw [← sum_sdiff hsub,loss_succ]
    change (∑ i ∈ T \ S, f i) + (∑ i ∈ S, f i) ≤ _
    linarith

def varianceCap : ℝ := 16 + 32 * loss 0

theorem varianceCap_pos : 0 < varianceCap := by
  unfold varianceCap
  have := loss_pos 0
  positivity

theorem torus_sum (ht : 0 < t) (x : Torus L) (f : Torus L → ℝ) (hf : ∀ i, f i ≤ 1)
    (hs : ∀ n y, 2 * len n ≤ radius x y → f y ≤ 4 * err n) :
    (∑ y, f y) ≤ varianceCap := by
  have hu : ball radius x (2*len L) = univ := by
    apply eq_univ_iff_forall.mpr
    intro y
    rw [mem_ball]
    have hl : L < len L := Nat.lt_pow_self (by decide : 1 < 16)
    dsimp only [radius,circ]
    omega
  have h := shell (torus ht.le) x f hf hs L
  rw [hu] at h
  unfold varianceCap
  linarith [loss_pos L]

end DirtyBH.Pressure
