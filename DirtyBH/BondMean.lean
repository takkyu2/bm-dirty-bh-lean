module

public import DirtyBH.Defect

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Mobility

open HC Wire Scale Pressure Optics Neutral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u s : ℝ} {d : I → I → ℕ} {v : I → ℝ}

variable {L N : ℕ}

theorem hop_avg_est (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hb : 0 ≤ β) (x : Torus L) {l : Site} (hn : 41 ≤ N) (hl : l ∈ frame (len N))
    (hL : 4*len (N+1) < L) :
    |avgHop W (bond t) β μ x (shift x l) - bulkObs W t μ β 0 true 0 0 l| ≤ 27 * eps N := by
  have g := torus (L := L) ht.le
  have g' := patch_g ht (N+1)
  have := iid_prob (I := Torus L) hW
  let G (v : Torus L → ℝ) := globalObs t μ β 0 true 0 0 l v x
  let F := localObs t μ β 0 true 0 0 l N
  let P (v : Torus L → ℝ) := F (v ∘ patchAt x)
  have hc : Continuous G := sensor_ct μ 0 g.nn hb true _ _ _ _
  have hf : Continuous F := sensor_ct μ 0 g'.nn hb true _ _ _ _
  have hp : Continuous P := hf.comp (continuous_pi fun _ => continuous_apply _)
  have hz : (0:Site) ∈ frame (len N) := by simp [frame_mem,len_pos]
  have h₁ : (∫ v, |G v - P v| ∂iid (Torus L) W) ≤ 10 * eps N + eps N * 2 := by
    have he := eps_pos N
    refine Scale.rare (by positivity) (by norm_num) (centred_prob g hW ht ht' hb μ N (Or.inr hn) x)
      (iid_int hW (hc.sub hp).abs) ?_ (fun _ hv =>
        obs_diff hW ht ht' le_rfl hb true (by omega) hz hz hl hL hv)
    exact fun v => (abs_sub (G v) (P v)).trans ((add_le_add
      (sensor_le v μ g.nn g.symm le_rfl hb true _ _ _ _)
      (sensor_le (v ∘ patchAt x) μ g'.nn g'.symm le_rfl hb true _ _ _ _)).trans_eq (by norm_num))
  have hd : |avgHop W (bond t) β μ x (shift x l) - ∫ v, F v ∂iid (Patch (N+1)) W| ≤
      10 * eps N + eps N * 2 := by
    rw [← iid_patch hW hL x F hf]
    change |(∫ v, G v ∂iid (Torus L) W) - ∫ v, P v ∂iid (Torus L) W| ≤ _
    rw [← integral_sub (iid_int hW hc) (iid_int hW hp)]
    exact abs_integral_le_integral_abs.trans h₁
  exact (abs_sub_le _ (∫ v, F v ∂iid (Patch (N+1)) W) _).trans
    ((add_le_add hd ((abs_sub_comm _ _).le.trans
      (obs_local_est hW ht ht' μ le_rfl hb true ⟨by omega,Or.inr hn⟩ hz hz hl))).trans_eq (by ring))

theorem body_nn (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (l : Site) : 0 ≤ zeroObs W t μ 0 true 0 0 l := by
  apply ge_of_tendsto (obs_cool hW ht ht' μ le_rfl true 0 0 l)
  filter_upwards [eventually_ge_atTop 0] with β hb
  have := quenched_prob hW
  obtain ⟨ω,hω⟩ := (obs_limit hW ht ht' μ le_rfl hb true 0 0 l).exists
  apply ge_of_tendsto hω
  apply Eventually.of_forall
  intro L
  apply div_nonneg _ (sq_nonneg _)
  refine sum_nonneg fun x _ => ?_
  change 0 ≤ oneBody (periodic t μ (window L ω)) β x (shift x l)
  have g := torus (L := L) ht.le
  rw [equal_time]
  exact (green_range _ _ g.nn g.symm hb le_rfl _ _).1

end DirtyBH.Mobility
