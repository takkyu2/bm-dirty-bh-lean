module

public import DirtyBH.Threshold

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Charge

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {r u ε : ℝ}

theorem bit_fug (b : Bool) (x : I) (z : ℝ) :
    bit x b * fugacity I z = Real.exp (z*sign b) • (fugacity I z * bit x b) := by
  ext m n
  rw [fugacity,mul_diagonal,Matrix.smul_apply,smul_eq_mul,diagonal_mul]
  by_cases h : bit x b m n = 0
  · simp [h]
  · rw [bit_charge h,mul_add,Real.exp_add]
    ring

def link (H : Mat I) (β u : ℝ) (b : Bool) (x : I) :=
  heat H (β-u) * bit x b * heat H u * (bit x b)ᵀ

theorem reweight_link (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ)
    (β u r : ℝ) (b : Bool) (x : I) :
    link (ham v (μ+sign b*r) J) β u b x =
      Real.exp (u*r) • (fugacity I (β*(sign b*r)) * link (ham v μ J) β u b x) := by
  have he : u*sign b*r*sign b = u*r := by cases b <;> simp [sign]
  rw [link,link,tilt_heat,tilt_heat]
  simp only [← mul_assoc]
  rw [mul_assoc _ (bit x b),bit_fug,he,mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
  simp only [← mul_assoc]
  rw [mul_assoc (fugacity I _) (heat _ _),heat_fug,← mul_assoc,fug_add,
    show (β-u)*sign b*r+u*sign b*r = β*sign b*r by ring]

theorem link_nn (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hu : 0 ≤ u) (hb : u ≤ β) (b : Bool) (x : I) : NN (link (ham v μ J) β u b x) :=
  (((heat_nn v μ hJ (sub_nonneg.mpr hb)).mul (bit_nn x b)).mul (heat_nn _ _ hJ hu)).mul
    (fun i j => bit_nn x b j i)

def factor (H K : Mat I) (β δ : ℝ) (k : ℤ) :=
  Real.exp (β*δ*k) * part H β / part K β

theorem share_reweight (v : I → ℝ) (μ δ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (k : ℤ) :
    let H := ham v μ J
    let K := ham v (μ+δ) J
    share K β k = factor H K β δ k * share H β k := by
  have hp := part_pos v μ hJ hb
  dsimp only [share,factor]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split
  · next h =>
    rw [wt,wt,tilt_heat,fugacity,diagonal_mul,h]
    field_simp
  · simp

theorem share_le (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β) (k : ℤ) :
    share (ham v μ J) β k ≤ 1 := by
  apply sub_nonneg.mp
  rw [share_rem (part_pos v μ hJ hb)]
  exact sum_nonneg fun i _ => by split; exact le_rfl; exact wt_nn v μ hJ hb i

theorem piece_reweight (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hu : 0 ≤ u) (hb : u ≤ β) (hr : 0 ≤ r) (k : ℤ) (b : Bool) (x : I) :
    let H := ham v μ J
    let K := ham v (μ+sign b*r) J
    piece K β u b x (low b k) ≤ Real.exp (u*r) * factor H K β (sign b*r) k * obs H β u b x := by
  let H := ham v μ J
  let K := ham v (μ+sign b*r) J
  let z := Real.exp (β*(sign b*r)*k)
  have hp : 0 < part H β := part_pos v μ hJ (hu.trans hb)
  have hq : 0 < part K β := part_pos v _ hJ (hu.trans hb)
  have he : Real.exp (u*r) * factor H K β (sign b*r) k * obs H β u b x =
      (Real.exp (u*r) * (z * trace (link H β u b x))) / part K β := by
    change Real.exp (u*r) * (z * part H β / part K β) *
      (trace (link H β u b x) / part H β) = _
    field_simp
  dsimp only
  rw [he,piece,slice_eq,div_le_div_iff_of_pos_right hq]
  change (∑ m, if low b k (mass m) then link K β u b x m m else 0) ≤ _
  simp only [trace,diag_apply,Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  have hn : 0 ≤ link H β u b x m m := link_nn v μ hJ hu hb b x m m
  have hz : 0 < z := Real.exp_pos _
  split
  · next h =>
    have hh : sign b * (mass m-k) ≤ 0 := by simpa [low,high] using h
    unfold K
    rw [reweight_link,fugacity,Matrix.smul_apply,diagonal_mul,smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) hn) (Real.exp_pos _).le
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hu.trans hb) hr) hh]
  · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hz.le hn)

theorem peak_back (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hb : u ≤ β)
    (hr : 0 ≤ r) {k : ℤ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (heq : (Fintype.card I:ℝ)^2 * ε ≤ 1/16) (b : Bool)
    (hk : 1-ε ≤ share (ham v μ J) β k)
    (hk' : share (ham v (μ+sign b*r) J) β k = 1-ε) :
    ∃ x, ε^2 ≤ Real.exp (u*r) * obs (ham v μ J) β u b x := by
  have hβ := hu.trans hb
  obtain ⟨x,hx⟩ := peak_time v _ hJ hs hu hb he he' heq hk' b
  let H := ham v μ J
  let K := ham v (μ+sign b*r) J
  have hi : factor H K β (sign b*r) k ≤ 1 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < share (ham v μ J) β k)
    rw [one_mul,← share_reweight v μ (sign b*r) hJ hβ,hk']
    exact hk
  refine ⟨x,(hx.trans (piece_reweight v μ hJ hu hb hr k b x)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le hi)
    (obs_range v μ hJ hs hu hb b x).1

end DirtyBH.Charge
