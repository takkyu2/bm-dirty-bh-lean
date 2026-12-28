module

public import DirtyBH.PinGuard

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

variable {i : I} {p : ℝ}

theorem pin_modulus (g : Layout d J t) (hW : 0 < W) (ht : 0 < t)
    (hb : 1 ≤ β) (hm : |μ| ≤ 2*W)
    (he : 0 < η) (hw : η ≤ W) (hi : ∃ j, J i j = t)
    (hk : η ≤ t * angle W t (Fintype.card I))
    (hβ : 32 ≤ slack W t (Fintype.card I)*(β*η))
    (hp : |p| ≤ W) {ν : ℝ} (hu : |ν-μ| ≤ η/2/2) (x : I) :
    |pm W i p J β x ν - pm W i p J β x μ| ≤ 12/(β*(η/2)) +
      2/slack W t (Fintype.card I) * ((Fintype.card I:ℝ)^2 * (η/W)) := by
  let _ := iid_prob (I := I) hW
  have hb' : 0 < β := by linarith
  have hj (w : ℝ) : Integrable (fun v => Pressure.rho J β x w (lock i p v)) (iid I W) :=
    iid_int hW ((green_ct w β g.nn hb'.le x x).comp (lock_ct i p))
  unfold pm
  rw [← integral_sub (hj ν) (hj μ)]
  refine abs_integral_le_integral_abs.trans ((Scale.rare (B := 12/(β*(η/2))) (by positivity) zero_le_one
    (face_prob g hW ht hb' he i p μ) ((hj ν).sub (hj μ)).abs ?_ ?_).trans_eq (by rw [mul_one]))
  · intro v
    have h₁ := green_range (lock i p v) ν g.nn g.symm hb'.le le_rfl x x
    have h₂ := green_range (lock i p v) μ g.nn g.symm hb'.le le_rfl x x
    change |green _ β β x x - green _ β β x x| ≤ _
    rw [abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  · intro v hv
    obtain ⟨hv,h⟩ := not_not.mp hv
    have hsl := slack_small hW ht (Fintype.card I)
    have ha : 2 ≤ β*(η/2) := by
      linarith only [hβ,mul_le_mul_of_nonneg_right hsl (mul_pos hb' he).le]
    exact small_swing _ g.nn hb' (by positivity) ha
      (shrink g hW ht hb hm he hw hi hk hβ hp hv h) hu x

def region (W : ℝ) := {μ : ℝ | |μ| < 2*W}

theorem region_open (W : ℝ) : IsOpen (region W) :=
  isOpen_lt continuous_id.abs continuous_const

theorem lu_pin (g : Layout d J t) (hW : 0 < W) (ht : 0 < t)
    (hi : ∃ j, J i j = t) (hp : |p| ≤ W) (x : I) :
    TendstoLocallyUniformlyOn (fun β => pm W i p J β x) (cpm W i p J x) atTop (region W) := by
  apply lu_from_modulus (pm_limit hW g.nn g.symm i p x)
  intro μ hm ε he
  let δ := slack W t (Fintype.card I)
  have hd₀ : 0 < δ := slack_pos hW ht _
  have hu : Tendsto (fun η : ℝ => 2/δ * ((Fintype.card I:ℝ)^2 * (η/W)))
      (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun η : ℝ => 2/δ * ((Fintype.card I:ℝ)^2 * (η/W))) := by fun_prop
    simpa using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have h₀ : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  have h₁ : ∀ᶠ η : ℝ in 𝓝[>] 0, η < min W (t*angle W t (Fintype.card I)) :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (lt_min hW (mul_pos ht (angle_pos hW ht _))))
  obtain ⟨η,hη,hw,hd⟩ := (h₀.and (h₁.and
      (hu.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))))).exists
  change 0 < η at hη
  refine ⟨Metric.ball μ (η/2/2),Metric.ball_mem_nhds _ (by positivity),?_⟩
  have hf : Tendsto (fun β : ℝ => β*(η/2)) atTop atTop :=
    tendsto_id.atTop_mul_const (by positivity)
  have hj : Tendsto (fun β : ℝ => δ*(β*η)) atTop atTop :=
    (tendsto_id.atTop_mul_const hη).const_mul_atTop hd₀
  filter_upwards [eventually_ge_atTop 1,hj.eventually (eventually_ge_atTop 32),
    ((tendsto_const_nhds (x := (12:ℝ))).div_atTop hf).eventually
      (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with β hb hc hr ν hν
  rw [Metric.mem_ball,Real.dist_eq] at hν
  obtain ⟨hw,hk⟩ := lt_min_iff.mp hw
  exact (pin_modulus g hW ht hb (le_of_lt hm) hη hw.le hi hk.le hc hp hν.le x).trans_lt
    ((add_lt_add hr hd).trans_eq (add_halves _))

def linked (J : I → I → ℝ) (t : ℝ) := ∀ i, ∃ j, J i j = t

theorem lu_dm (g : Layout d J t) (hW : 0 < W) (ht : 0 < t)
    (hi : linked J t) (x : I) :
    TendstoLocallyUniformlyOn (fun β => dm W J β x) (cdm W J x) atTop (region W) :=
  lu_sum (fun i => lu_div (by positivity : 0 < 2*W)
    ((lu_pin g hW ht (hi i) (p := -W) (by rw [abs_neg,abs_of_pos hW]) x).sub
      (lu_pin g hW ht (hi i) (p := W) (abs_of_pos hW).le x))) univ

theorem finite_deriv (g : Layout d J t) (hW : 0 < W) (ht : 0 < t)
    (hi : linked J t) (x : I) (hm : |μ| < 2*W) :
    HasDerivAt (cm W J x) (cdm W J x μ) μ := by
  refine hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun β => m W J β x)
    (region_open W) (lu_dm g hW ht hi x) ?_ (fun v _ => m_limit hW g.nn g.symm x v) hm
  filter_upwards [eventually_ge_atTop 0] with β hb v _
  exact m_deriv hW g.nn hb x v

end DirtyBH.FacePin
