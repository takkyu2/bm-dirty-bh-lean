module

public import DirtyBH.GrandBlock

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}


def before (k : ℤ) (s : ℝ) := decide (s < k)

theorem block_split (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (β u : ℝ) (k : ℤ) (x : I) :
    let H := ham v μ J
    obs H β u false x =
      piece H β u false x (before k) + piece H β u false x (rest (before k)) := by
  dsimp only
  rw [obs,piece,piece,← add_div,rest_corr]

theorem small_tail (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hb : 0 < β) (hu : 0 ≤ u) (hb' : u ≤ β)
    (x : I) (hk : 1-ε ≤ share (ham v μ J) β k) :
    piece (ham v μ J) β u false x (before k) ≤ ε + u/β := by
  let H := ham v μ J
  let p := before k
  let X := restrictOp p (bit x false)
  have hp := part_pos v μ hJ hb.le
  have hh := on_edges v μ hJ hb.le k false x (p := p) (by simp [p,before])
  have h₀ : corr H X β 0 / part H β ≤ ε := hh.trans (by linarith)
  have h₁ : corr H X β β / part H β ≤ 1 := by
    have he := block_split v μ J β β k x
    have hi := (obs_range v μ hJ hs hb.le le_rfl false x).2
    have hn := div_nonneg (corr_nn v μ hJ hb.le le_rfl
      (restrict_nn (rest p) (bit_nn x false))) hp.le
    rw [he] at hi
    exact (le_add_of_nonneg_right hn).trans hi
  have hq : 0 ≤ u/β := by positivity
  have hq' : 0 ≤ 1-u/β := sub_nonneg.mpr ((div_le_one hb).mpr hb')
  have hc := corr_convex (ham_symm v μ hs) X β hq' hq (sub_add_cancel _ _) 0 β
  rw [mul_zero,zero_add,div_mul_cancel₀ u hb.ne'] at hc
  have he := div_le_div_of_nonneg_right hc hp.le
  rw [add_div,mul_div_assoc,mul_div_assoc (u/β)] at he
  refine he.trans ((add_le_add (mul_le_mul_of_nonneg_left h₀ hq')
    (mul_le_of_le_one_right hq h₁)).trans ?_)
  exact add_le_add_left (mul_le_of_le_one_left
    ((div_nonneg (corr_pos (ham_symm v μ hs) X β 0) hp.le).trans h₀)
    (sub_le_self _ hq)) _


theorem turn_weight (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hu : 0 ≤ u) (hb : u ≤ β) (hr : 0 ≤ r) (k : ℤ) (x : I) :
    let H := ham v μ J
    let K := ham v (μ+r) J
    Real.exp (u*r) * factor H K β r k * piece H β u false x (rest (before k)) ≤
      obs K β u false x := by
  intro H K
  let c := Real.exp (β*r*k)
  have hp : 0 < part H β := part_pos v μ hJ (hu.trans hb)
  have hq : 0 < part K β := part_pos v _ hJ (hu.trans hb)
  have he : Real.exp (u*r) * factor H K β r k * piece H β u false x (rest (before k)) =
      (Real.exp (u*r) * (c * corr H (restrictOp (rest (before k)) (bit x false)) β u)) /
        part K β := by
    unfold factor piece c
    field_simp
  have hh : link K β u false x =
      Real.exp (u*r) • (fugacity I (β*r) * link H β u false x) := by
    simpa only [H,K,sign,Bool.false_eq_true,↓reduceIte,one_mul] using
      reweight_link v μ J β u r false x
  rw [he,slice_eq,obs,div_le_div_iff_of_pos_right hq]
  change Real.exp (u*r) * (c * ∑ m, if rest (before k) (mass m) then
    link H β u false x m m else 0) ≤ trace (link K β u false x)
  simp only [trace,diag_apply,Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  split
  · next h =>
    have hl : (k:ℝ) ≤ mass m := by simpa [rest,before] using h
    rw [hh,Matrix.smul_apply,smul_eq_mul,fugacity,diagonal_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (mul_nonneg (hu.trans hb) hr)))
      (link_nn v μ hJ hu hb _ _ _ _)) (Real.exp_pos _).le
  · rw [mul_zero,mul_zero]
    exact link_nn v _ hJ hu hb _ _ _ _

theorem inactive (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hb : 0 < β) (hu : 0 ≤ u) (hb' : u ≤ β)
    (hr : 0 ≤ r) (x : I) (hk : 1-ε ≤ share (ham v μ J) β k)
    (hk' : 1-ε ≤ share (ham v (μ+r) J) β k) (he : ε ≤ 1/2) :
    neutral (ham v μ J) β u x ≤ ε + u/β + 2*Real.exp (-(u*r)) := by
  let H := ham v μ J
  let K := ham v (μ+r) J
  have h₁ : 1/2 ≤ factor H K β r k := by
    have h₂ : 1/2 ≤ factor H K β r k * share H β k :=
      (show (1:ℝ)/2 ≤ 1-ε by linarith).trans (hk'.trans (share_reweight v μ r hJ hb.le k).le)
    have hf : 0 ≤ factor H K β r k := div_nonneg
      (mul_nonneg (Real.exp_pos _).le (part_pos v μ hJ hb.le).le) (part_pos v _ hJ hb.le).le
    exact h₂.trans (mul_le_of_le_one_right hf (share_le v μ hJ hb.le k))
  refine (neutral_le v μ hJ hs hu hb' x).trans ?_
  rw [block_split v μ J _ _ k]
  refine add_le_add (small_tail v μ hJ hs hb hu hb' x hk) ?_
  have ha := (turn_weight v μ hJ hu hb' hr k x).trans (obs_range v (μ+r) hJ hs hu hb' false x).2
  have hv : 0 ≤ piece H β u false x (rest (before k)) :=
    div_nonneg (corr_pos (ham_symm v μ hs) _ _ _) (part_pos v μ hJ hb.le).le
  have hd := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
    (Real.exp_pos (u*r)).le) hv).trans ha
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  unfold H at hd
  linarith only [hd]

end DirtyBH.Neutral
