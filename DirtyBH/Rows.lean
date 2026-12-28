module

public import DirtyBH.Samples

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Scale

open HC Wire ProbabilityTheory

variable {I : Type} [Fintype I] [DecidableEq I]
  {L : ℕ} {W t μ β : ℝ}

theorem equal_time (H : Mat I) (β : ℝ) (x y : I) :
    oneBody H β x y = green H β β x y := by
  unfold oneBody green rawG hop
  rw [sub_self,heat_zero,one_mul,mul_assoc (lower y),trace_mul_comm (lower y),mul_assoc]

theorem row_limit {M : Matrix I I ℝ} {r : ℝ} (h : ∀ i, ∑ j, |M i j| ≤ r)
    {z : ℝ} (hz : Module.End.HasEigenvalue M.toLin' z) :
    |z| ≤ r := by
  obtain ⟨w,hw⟩ := hz.exists_hasEigenvector
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw.2
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset I) (fun k => |w k|) ⟨j,mem_univ j⟩
  have hp := (abs_pos.mpr (show w j ≠ 0 from hj)).trans_le (hi j (mem_univ j))
  have he : ∑ j, M i j * w j = z * w i := congrFun hw.apply_eq_smul i
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_mul,← he]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (h i) hp.le))
  rw [Finset.sum_mul]
  exact sum_le_sum fun j hj => (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left
    (hi j hj) (abs_nonneg _))

theorem row_sum (ht : 0 < t) (hb : 0 ≤ β) (hl : 0 < L) (v : Torus L → ℝ)
    (x : Torus L)
    (h : near radius (bond t) t μ β (len (level L)) (rate (level L)) v x) :
    ∑ y, |oneBody (periodic t μ v) β x y| ≤ 5 * L := by
  let D := ball radius x (len (level L))
  have g := torus (L := L) ht.le
  have hy (y : Torus L) : |oneBody (periodic t μ v) β x y| ≤
      (if y ∈ D then (1:ℝ) else 0) + (L:ℝ)⁻¹ := by
    have hh := green_range v μ g.nn g.symm hb le_rfl x y
    rw [equal_time,periodic,abs_of_nonneg hh.1]
    split
    · exact hh.2.trans (le_add_of_nonneg_right (by positivity))
    · next hn =>
      rw [zero_add]
      exact (outside g ht _ h (le_of_not_gt (fun e => hn (mem_ball.mpr e))) hb le_rfl).trans
        (level_rate hl)
  refine (sum_le_sum fun y _ => hy y).trans ?_
  rw [sum_add_distrib,← sum_filter,show univ.filter (fun j => j ∈ D) = D by ext; simp,
    sum_const, sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  have hc : D.card ≤ 4 * L := (torus_size _ _).trans (Nat.mul_le_mul_left _ (level_len hl))
  have he : (D.card:ℝ) ≤ 4 * L := by exact_mod_cast hc
  have hp : (L:ℝ) ≠ 0 := by positivity
  simp only [Torus,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_assoc,
    mul_inv_cancel₀ hp,mul_one]
  linarith

theorem no_large_eigen (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (β : ℕ → ℝ) (hb : ∀ L, 0 ≤ β L) :
    ∀ᵐ ω ∂quenched W, ∀ᶠ L in atTop, ∀ z : ℝ,
      Module.End.HasEigenvalue (sampleBody t μ (β L) ω L).toLin' z → |z| ≤ 5 * L := by
  filter_upwards [typical hW ht ht' μ β hb] with ω hω
  filter_upwards [hω,eventually_gt_atTop 0] with L hL hl
  exact fun z hz => row_limit (fun x => row_sum ht (hb L) hl (window L ω) x (hL x)) hz

theorem subextensive (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (β : ℕ → ℝ) (hb : ∀ L, 0 ≤ β L) :
    ∀ᵐ ω ∂quenched W, ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ z : ℝ,
      Module.End.HasEigenvalue (sampleBody t μ (β L) ω L).toLin' z → |z| ≤ ε * (L:ℝ)^2 := by
  filter_upwards [no_large_eigen hW ht ht' μ β hb] with ω hω
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (5 / ε)
  filter_upwards [hω,eventually_ge_atTop n] with L hL h
  intro z hz
  refine (hL z hz).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀' hε).mp (hn.le.trans (Nat.cast_le.mpr h))) (by positivity)

end DirtyBH.Scale
