module

public import DirtyBH.BlockDiff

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

theorem block_cont (μ u : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (hp : feasible I p) (x : I) : Continuous fun v => block (ham v μ J) β u p x := by
  let F := fun v => ham v μ J
  have hh (s : ℝ) : Continuous fun v => heat (F v) s := (heat_ct s).comp (ham_ct μ J)
  have hz : Continuous fun v => Z (F v) β p := ((hh β).mul continuous_const).matrix_trace
  have ho : Continuous fun v => occ (F v) β p x := ((hh β).mul continuous_const).matrix_trace
  have hp' (v) : Z (F v) β p ≠ 0 := (Z_pos v μ hJ hb hp).ne'
  exact ((((((hh (β-u)).mul continuous_const).mul (hh u)).mul continuous_const).matrix_trace).div
    hz hp').sub ((ho.div hz hp').pow 2)

theorem block_coordinate (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hb : 0 < β) (hp : feasible I p)
    (hu : 0 < u) (hb' : u ≤ β/2) (x : I) (hW : 0 < W) :
    (∫ s in -W..W, block (ham (lock x s v) μ J) β u p x) ≤ 1/u := by
  let H (s : ℝ) := ham (lock x s v) μ J
  let g (s : ℝ) := -rho (H s) β p x
  have hd (s : ℝ) : HasDerivAt g (∫ r in (0:ℝ)..β, block (H s) β r p x) s :=
    rho_deriv v μ hJ hp x s hb
  have hc : Continuous fun s => u * block (H s) β u p x := continuous_const.mul
    ((block_cont μ u hJ hb.le hp x).comp (continuous_const.update x continuous_id))

  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (by linarith : -W ≤ W)
    (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn
    (fun s _ => (hd s).hasDerivWithinAt) (hc.integrableOn_Icc)
    (fun s _ => block_area (lock x s v) μ hJ hs hb hp hu.le hb' x)
  rw [intervalIntegral.integral_const_mul] at h
  rw [le_div_iff₀ hu,mul_comm]
  refine h.trans ?_
  unfold g H
  linarith [(rho_mem (lock x W v) μ hJ hb.le hp x).1,
    (rho_mem (lock x (-W) v) μ hJ hb.le hp x).2]

theorem block_mean (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 < β) (hp : feasible I p) (hu : 0 < u) (hb' : u ≤ β/2) (x : I) (hW : 0 < W) :
    (∫ v, block (ham v μ J) β u p x ∂iid I W) ≤ 1/u/(2*W) := by
  let _ := flat_prob hW
  let _ := iid_prob (I := I) hW
  let f := fun v => block (ham v μ J) β u p x
  have hf := block_cont μ u hJ hb.le hp x
  have hm := resample hW x
  let F := fun z : ℝ × (I → ℝ) => f (lock x z.1 z.2)
  have hi : Integrable F ((flat W).prod (iid I W)) :=
    hm.integrable_comp_of_integrable (iid_int hW hf)
  have he := integral_map (μ := (flat W).prod (iid I W)) hm.measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [hm.map_eq] at he
  rw [he,integral_prod_symm F hi]
  refine (integral_mono hi.integral_prod_right (integrable_const (1/u/(2*W))) fun v => ?_).trans_eq
    (integral_const _ |>.trans (by simp))
  simp only [F,f,flat,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*W),integral_Icc_eq_integral_Ioc,smul_eq_mul]
  have hh := block_coordinate v μ hJ hs hb hp hu hb' x hW
  rw [intervalIntegral.integral_of_le (by linarith : -W ≤ W)] at hh
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hh (by positivity)

end DirtyBH.Neutral
