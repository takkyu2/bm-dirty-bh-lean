module

public import DirtyBH.PinLimit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.FacePin

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res Mobility
variable {A X Y : Mat I} {v : I → ℝ} {d : I → I → ℕ}
open Optics
variable {n : ℕ} {p : ℝ} {i : I}

theorem cdm_error (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hm : |μ| ≤ 2*W) (hn : deep W t n) :
    |kappa W t μ - boxD W t (n+2) μ| ≤ 2 * eps n / W := by
  let f := fun m => boxD W t m μ
  have h (k : ℕ) (hk : deep W t k) (m : ℕ) (hl : k ≤ m) :
      |f (m+2) - f (k+2)| ≤ 2*eps k/W - 2*eps m/W := by
    induction m,hl using Nat.le_induction with
    | base => simp
    | succ m h₀ ih =>
      refine (abs_sub_le _ (f (m+2)) _).trans ((add_le_add
        (slope_step hW ht ht' hm (hk.inc h₀)) ih).trans ?_)
      have hh := div_le_div_of_nonneg_right (Neutral.eps_half m) hW.le
      rw [div_right_comm (eps m) 2 W] at hh
      simp only [mul_div_assoc]
      linarith only [hh]
  have h' (k : ℕ) (hk : deep W t k) :
      ∀ᶠ m in atTop, |f m - f (k+2)| ≤ 2*eps k/W := by
    filter_upwards [eventually_ge_atTop (k+2)] with m hm
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ m)
    rw [Nat.add_comm 2]
    exact (h k hk l (by omega)).trans (sub_le_self _ (by have := eps_pos l; positivity))
  have he : Tendsto (fun k => 2*eps k/W) atTop (𝓝 0) := by
    simpa only [zero_div] using (eps_lim' 2).div_const W
  have hl := (approx_exists (f := f) (b := fun k => f (k+2)) he
    ((deep_late hW ht).mono h')).2
  have htend : Tendsto f atTop (𝓝 (kappa W t μ)) := by
    change Tendsto f atTop (𝓝 (limUnder atTop f))
    rw [hl.limUnder_eq]; exact hl
  exact le_of_tendsto (htend.sub_const (f (n+2))).abs (h' n hn)

theorem cdm_uniform (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) :
    TendstoUniformlyOn (boxD W t) (kappa W t) atTop (region W) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have hl : Tendsto (fun k => 2*eps k/W) atTop (𝓝 0) := by
    simpa only [zero_div] using (eps_lim' 2).div_const W
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((deep_late hW ht).and (hl.eventually (gt_mem_nhds he)))
  filter_upwards [eventually_ge_atTop (N+2)] with k hk μ hm
  rw [Real.dist_eq,show k = k-2+2 by omega]
  have hh := hN (k-2) (by omega)
  exact (cdm_error hW ht ht' (le_of_lt hm) hh.1).trans_lt hh.2

theorem regular (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hm : |μ| < 2*W) :
    HasDerivAt (filling W t) (kappa W t μ) μ := by
  refine hasDerivAt_of_tendstoUniformlyOn (f := boxC W t) (region_open W)
    (cdm_uniform hW ht ht') ?_ (fun u _ => (boxC_bound hW ht ht' u).1) hm
  filter_upwards [eventually_ge_atTop 1] with k hk u hu
  cases k with
  | zero => omega
  | succ k => exact finite_deriv (patch_g ht (k+1)) hW ht (patch_link t k) (root _) hu

theorem curvature_both (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hm : |μ| < 2*W) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (curvature (bulkP W t) μ (filling W t μ) s) (𝓝[>] 0) (𝓝 (kappa W t μ)) :=
  second_order (bulkP_deriv hW ht ht') (regular hW ht ht' hm) hs

theorem torus_error (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hm : |μ| ≤ 2*W) (hn : deep W t n) (x : Torus (Charge.side (n+2))) :
    |cdm W (bond t) x μ - kappa W t μ| ≤ 3*eps n/W := by
  have g := torus (L := Charge.side (n+2)) ht.le
  obtain ⟨he,hr,-,hs,hj⟩ := patch_at (t := t) x (side_lt _)
  have h := local_price g hW ht ht' hm hn (side_size n) x he hr hs hj
  refine (abs_sub_le _ (boxD W t (n+2) μ) _).trans ?_
  rw [abs_sub_comm _ (kappa W t μ)]
  refine (add_le_add h (cdm_error hW ht ht' hm hn)).trans_eq ?_
  ring

end DirtyBH.FacePin
