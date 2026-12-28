module

public import DirtyBH.BlockAvg

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}


open scoped Classical
variable {p : ℝ → Bool}

theorem weight_eq (v : I → ℝ) (μ δ : ℝ) (J : I → I → ℝ) (β : ℝ) (k : ℤ) :
    heat (ham v (μ+δ) J) β * proj I (levelTest k) =
      Real.exp (β*δ*k) • (heat (ham v μ J) β * proj I (levelTest k)) := by
  ext m n
  rw [tilt_heat,fugacity,proj,mul_diagonal,diagonal_mul,Matrix.smul_apply,mul_diagonal,
    smul_eq_mul]
  by_cases h : heat (ham v μ J) β m n = 0
  · simp [h]
  rw [heat_charge h]
  simp only [levelTest,decide_eq_true_eq]
  split <;> simp_all

theorem neutral_weight (v : I → ℝ) (μ δ : ℝ) (J : I → I → ℝ) (β u : ℝ)
    (x : I) (k : ℤ) :
    let X := restrictOp (levelTest k) (hop x x)
    corr (ham v (μ+δ) J) X β u =
      Real.exp (β*δ*k) * corr (ham v μ J) X β u := by
  have he (s : ℝ) : heat (ham v (μ+δ) J) s * restrictOp (levelTest k) (hop x x) =
      Real.exp (s*δ*k) • (heat (ham v μ J) s * restrictOp (levelTest k) (hop x x)) := by
    have hx : restrictOp (levelTest k) (hop x x) = proj I (levelTest k) * hop x x := rfl
    rw [hx,← mul_assoc,weight_eq,smul_mul_assoc,Matrix.mul_assoc]
  dsimp only
  rw [corr,corr,restricted_trans,mul_assoc _ (heat _ u),mul_assoc _ (heat _ u),
    he,he,smul_mul_assoc,mul_smul_comm,smul_smul,← Real.exp_add,
    show (β-u)*δ*k+u*δ*k = β*δ*k by ring,trace_smul,smul_eq_mul]

theorem block_const (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (β u : ℝ)
    (x : I) (k : ℤ) :
    block (ham v μ J) β u (levelTest k) x = block (ham v 0 J) β u (levelTest k) x := by
  have hz := weight_eq v 0 μ J β k
  have hn := neutral_weight v 0 μ J β u x k
  dsimp only at hn
  rw [zero_add] at hz hn
  have hx : restrictOp (levelTest k) (hop x x) = proj I (levelTest k) * hop x x := rfl
  unfold block rho occ Z
  rw [hn,hz,trace_smul,smul_eq_mul,hx,← mul_assoc, hz,smul_mul_assoc,trace_smul,smul_eq_mul,
    mul_div_mul_left _ _ (Real.exp_pos _).ne',mul_div_mul_left _ _ (Real.exp_pos _).ne',mul_assoc]

def tower (J : I → I → ℝ) (β u : ℝ) (x : I) (v : I → ℝ) :=
  ∑ k ∈ levels I, block (ham v 0 J) β u (levelTest k) x

theorem tower_le (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 < β) (hu : 0 < u) (hb' : u ≤ β/2) (x : I) (hW : 0 < W) :
    (∫ v, tower J β u x v ∂iid I W) ≤ ((Fintype.card I:ℝ)+1)*(1/u/(2*W)) := by
  unfold tower
  rw [integral_finsetSum _ (fun k hk => iid_int hW (block_cont _ _ hJ hb.le
    ((mem_levels _ _).mp hk) _))]
  refine (sum_le_sum fun k hk => block_mean 0 hJ hs hb ((mem_levels _ _).mp hk) hu hb' x hW).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast levels_size I) (by positivity)

theorem tower_ct (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β) (x : I) (u : ℝ) :
    Continuous (tower J β u x) :=
  continuous_finsetSum _ fun _ hk => block_cont _ _ hJ hb ((mem_levels _ _).mp hk) x

theorem tower_nn (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 ≤ β) (x : I) (u : ℝ) (v : I → ℝ) : 0 ≤ tower J β u x v :=
  sum_nonneg fun _ hk => block_nn v _ hJ hs hb ((mem_levels _ _).mp hk) x u

theorem tower_dom (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 ≤ β) (x : I) (u : ℝ) (v : I → ℝ) (μ : ℝ) (hp : feasible I (levelTest k)) :
    block (ham v μ J) β u (levelTest k) x ≤ tower J β u x v := by
  rw [block_const]
  exact single_le_sum (f := fun k => block (ham v 0 J) β u (levelTest k) x)
    (fun _ hk => block_nn v _ hJ hs hb ((mem_levels _ _).mp hk) x u) ((mem_levels I k).mpr hp)

end DirtyBH.Neutral
