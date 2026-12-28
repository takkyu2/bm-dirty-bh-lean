module

public import DirtyBH.BlockPos

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}


open scoped Matrix.Norms.Operator

variable {p : ℝ → Bool}

def pairTr (A : Mat I) : Mat I →L[ℝ] ℝ where
  toFun M := trace (M * A)
  map_add' M N := by rw [add_mul,trace_add]
  map_smul' c M := by rw [smul_mul_assoc,trace_smul]; rfl
  cont := (continuous_id.mul continuous_const).matrix_trace

theorem pair_perturb {F : ℝ → Mat I} (x : ℝ) (A B : Mat I) (hb : 0 < β)
    (h : ∀ r, F (x+r) = F x + r • A) :
    HasDerivAt (fun y => trace (heat (F y) β * B))
      (-(∫ u in (0:ℝ)..β, raw (F x) β u A B)) x := by
  let C := (-β) • F x
  let D := (-β) • A
  have he (r : ℝ) : (-β) • F (x+r) = C + r • D := by
    rw [h,smul_add,smul_comm (-β) r]
  have hh := (pairTr B).hasFDerivAt.comp_hasDerivAt x
    (exp_var (F := fun y => (-β) • F y) x D he)
  refine hh.congr_deriv ?_
  change pairTr B (∫ u in (0:ℝ)..1, mixed C D C u) = _
  refine ((pairTr B).intervalIntegral_comp_comm ((mixed_ct C D C).intervalIntegrable 0 1
    (μ := volume))).symm.trans ?_
  have hf (u : ℝ) : pairTr B (mixed C D C u) = -β * raw (F x) β (β*u) A B := by
    change trace (mixed C D C u * B) = _
    unfold C D
    rw [mixed,smul_smul,smul_smul,show (1-u) * -β = -(β-β*u) by ring,
      show u * -β = -(β*u) by ring,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
      trace_smul,smul_eq_mul]
    rfl
  refine Eq.trans (b := ∫ u in (0:ℝ)..1, -β * raw (F x) β (β*u) A B)
    (intervalIntegral.integral_congr (fun u _ => hf u)) ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => raw (F x) β u A B) hb.ne',
    mul_zero,mul_one,smul_eq_mul]
  field_simp

theorem local_change (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (x : I) (b r : ℝ) :
    ham (lock x (b+r) v) μ J = ham (lock x b v) μ J + r • hop x x := by
  have he (m : Conf I) : diagE (lock x (b+r) v) μ m =
      diagE (lock x b v) μ m + r * pop m x := by
    simp only [diagE,lock]
    rw [← add_sum_erase _ _ (mem_univ x),
      ← add_sum_erase _ (fun j => (Function.update v x b j - μ) * pop m j) (mem_univ x)]
    have h (p : ℝ) : (∑ i ∈ univ.erase x, (Function.update v x p i-μ)*pop m i) =
        ∑ i ∈ univ.erase x, (v i-μ)*pop m i :=
      sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [h,h,Function.update_self,Function.update_self]; ring
  rw [ham,ham,hop,occupied,sub_add_eq_add_sub]
  congr 1
  ext m n
  by_cases h : m = n
  · subst n; simp [he]
  · simp [diagonal_apply_ne _ h]

theorem Z_deriv (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (p : ℝ → Bool)
    (x : I) (b : ℝ) (hb : 0 < β) :
    HasDerivAt (fun r => Z (ham (lock x r v) μ J) β p)
      (-β * occ (ham (lock x b v) μ J) β p x) b := by
  have hd := pair_perturb (F := fun r => ham (lock x r v) μ J) b (hop x x) (proj I p) hb
    (local_change v μ J x b)
  simp only [raw_proj,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    mul_assoc (heat _ β),← neg_mul] at hd
  exact hd

theorem occ_deriv (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (p : ℝ → Bool)
    (x : I) (b : ℝ) (hb : 0 < β) :
    HasDerivAt (fun r => occ (ham (lock x r v) μ J) β p x)
      (-(∫ u in (0:ℝ)..β, corr (ham (lock x b v) μ J) (restrictOp p (hop x x)) β u)) b := by
  have hd := pair_perturb (F := fun r => ham (lock x r v) μ J) b (hop x x)
    (restrictOp p (hop x x)) hb (local_change v μ J x b)
  simp only [raw_occup] at hd
  exact hd


theorem corr_ct (H X : Mat I) (β : ℝ) : Continuous (corr H X β) := by
  have hc : Continuous (heat H) := (exp_cont H).comp continuous_id.neg
  exact ((((hc.comp (continuous_const.sub continuous_id)).mul continuous_const).mul
    hc).mul continuous_const).matrix_trace

theorem block_ct (H : Mat I) (β : ℝ) (p : ℝ → Bool) (x : I) :
    Continuous fun u => block H β u p x :=
  ((corr_ct _ _ _).div_const _).sub continuous_const

theorem rho_deriv (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hp : feasible I p)
    (x : I) (b : ℝ) (hb : 0 < β) :
    HasDerivAt (fun r => -rho (ham (lock x r v) μ J) β p x)
      (∫ u in (0:ℝ)..β, block (ham (lock x b v) μ J) β u p x) b := by
  have hz := Z_pos (lock x b v) μ hJ hb.le hp
  refine (((occ_deriv v μ J p x b hb).div (Z_deriv v μ J p x b hb) hz.ne').neg).congr_deriv ?_
  unfold block rho
  rw [intervalIntegral.integral_sub ((corr_ct _ _ _).div_const _ |>.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,intervalIntegral.integral_div,
    sub_zero,smul_eq_mul]
  field_simp
  ring

theorem block_area (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 < β) (hp : feasible I p) (hu : 0 ≤ u) (hb' : u ≤ β/2) (x : I) :
    u * block (ham v μ J) β u p x ≤ ∫ s in (0:ℝ)..β, block (ham v μ J) β s p x := by
  let H := ham v μ J
  have hc := block_ct H β p x
  have hh (s : ℝ) (hs' : s ∈ Set.Icc 0 u) :
      block H β u p x ≤ block H β s p x :=
    sub_le_sub_right (div_le_div_of_nonneg_right
      (corr_mono (ham_symm v μ hs) _ (restricted_trans p x) β hs'.2 hb')
      (Z_pos v μ hJ hb.le hp).le) _
  have h := intervalIntegral.integral_mono_on hu intervalIntegrable_const
    (hc.intervalIntegrable _ _ (μ := volume)) hh
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  exact h.trans (intervalIntegral.integral_mono_interval le_rfl hu (by linarith)
    (ae_of_all _ fun s => block_nn v μ hJ hs hb.le hp x s) (hc.intervalIntegrable _ _))

end DirtyBH.Neutral
