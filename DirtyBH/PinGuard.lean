module

public import DirtyBH.PinForce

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

theorem force (g : Layout d J t) (hW : 0 < W) (ht : 0 < t)
    (hb : 1 ≤ β) (hm : |μ| ≤ 3*W) (hv : ∀ i, |v i| ≤ W)
    {i j : I} (he : J i j = t)
    (hs : Pressure.rho J β i μ v ≤ slack W t (Fintype.card I) ∨
      1 - Pressure.rho J β i μ v ≤ slack W t (Fintype.card I)) :
    t*angle W t (Fintype.card I) < (v i-μ)*(1-2*Pressure.rho J β i μ v) := by
  obtain ⟨B⟩ := resolved (ham_symm v μ g.symm) (charge_ham v μ J)
  let q := Fintype.card I
  have hD (k : Conf I) : |B.e k| ≤ q*(4*W+4*t) := by
    refine (B.energy_est k g hv hW.le).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith
  have hh := energetic g he hb B hD
  have hy := site_small g (by linarith : 0 ≤ β) B i (angle_pos hW ht q) hs
  by_contra! hx
  apply (budget hW ht q).not_ge
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold q at *
  linarith only [hx,hy]

theorem force_bounds (g : Layout d J t) (hW : 0 < W) (ht : 0 < t)
    (hb : 1 ≤ β) (hm : |μ| ≤ 3*W) (hv : ∀ i, |v i| ≤ W)
    {i j : I} (he : J i j = t) :
    let a := t * angle W t (Fintype.card I)
    let δ := slack W t (Fintype.card I)
    (v i-μ ≤ a → δ ≤ Pressure.rho J β i μ v) ∧
      (-a ≤ v i-μ → δ ≤ 1-Pressure.rho J β i μ v) := by
  dsimp only
  have ha := mul_pos ht (angle_pos hW ht (Fintype.card I))
  have hl := slack_small hW ht (Fintype.card I)
  have hx : Pressure.rho J β i μ v ∈ Set.Icc (0:ℝ) 1 :=
    green_range v μ g.nn g.symm (by linarith : 0 ≤ β) le_rfl i i
  constructor
  · intro h
    by_contra! hn
    apply (force g hW ht hb hm hv he (Or.inl hn.le)).not_ge
    refine (mul_le_mul_of_nonneg_right h (by linarith)).trans
      (mul_le_of_le_one_right ha.le (by linarith [hx.1]))
  · intro h
    by_contra! hn
    apply (force g hW ht hb hm hv he (Or.inr hn.le)).not_ge
    rw [← neg_mul_neg]
    refine (mul_le_mul_of_nonneg_right (neg_le.mp h) (by linarith)).trans
      (mul_le_of_le_one_right ha.le (by linarith [hx.2]))

variable {p : ℝ} {i : I}

theorem shrink (g : Layout d J t) (hW : 0 < W) (ht : 0 < t)
    (hb : 1 ≤ β) (hm : |μ| ≤ 2*W)
    (he : 0 < η) (hw : η ≤ W) (hi : ∃ j, J i j = t)
    (hk : η ≤ t * angle W t (Fintype.card I))
    (hβ : 32 ≤ slack W t (Fintype.card I)*(β*η))
    (hp : |p| ≤ W) (hv : ∀ x, |v x| ≤ W)
    (h : gate i p J μ β η v ≤ slack W t (Fintype.card I)/2) :
    swing J μ β (η/2) (lock i p v) ≤ 1/2 := by
  have hsl := slack_small hW ht (Fintype.card I)
  have hb' : 0 < β := by linarith
  have hsl' : 2 ≤ β*η := by
    linarith only [hβ,mul_le_mul_of_nonneg_right hsl (mul_pos hb' he).le]
  apply halve_swing (slack_pos hW ht (Fintype.card I)) _ g.nn hb' he hsl' hβ
  have hl (x : I) : |lock i p v x| ≤ W := by
    by_cases hx : x = i
    · simpa [lock,hx] using hp
    · simpa [lock,hx] using hv x
  have hl' : lock i p v i = p := by simp [lock]
  obtain ⟨j,hj⟩ := hi
  unfold gate at h
  rw [avg_others,avg_others] at h
  rcases le_total p μ with hpm|hpm
  · have hu := (force_bounds g hW ht hb (μ := μ-η)
      ((abs_sub _ _).trans (by rw [abs_of_pos he]; linarith)) hl hj).1
      (by rw [hl']; linarith)
    unfold Pressure.rho at hu
    linarith only [hu,h,(green_range (lock i p v) (μ+η) g.nn g.symm hb'.le le_rfl i i).2]
  · have hu := (force_bounds g hW ht hb (μ := μ+η)
      ((abs_add_le _ _).trans (by rw [abs_of_pos he]; linarith)) hl hj).2
      (by rw [hl']; linarith)
    unfold Pressure.rho at hu
    linarith only [hu,h,(green_range (lock i p v) (μ-η) g.nn g.symm hb'.le le_rfl i i).1]

def faceFail (i : I) (p : ℝ) (J : I → I → ℝ) (W t μ β η : ℝ) :=
  {v : I → ℝ | ¬((∀ x, |v x| ≤ W) ∧ gate i p J μ β η v ≤ slack W t (Fintype.card I)/2)}

theorem face_prob (g : Layout d J t) (hW : 0 < W) (ht : 0 < t)
    (hb : 0 < β) (he : 0 < η) (i : I) (p μ : ℝ) :
    (iid I W).real (faceFail i p J W t μ β η) ≤
      2/slack W t (Fintype.card I) * ((Fintype.card I:ℝ)^2 * (η/W)) := by
  let _ := iid_prob (I := I) hW
  let δ := slack W t (Fintype.card I)
  have hd : 0 < δ := slack_pos hW ht _
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (gate_nn i p μ g.nn hb.le he.le)) (iid_int hW (gate_ct i p μ η g.nn hb.le)) (δ/2)
  have hh : (iid I W).real (faceFail i p J W t μ β η) ≤
      (iid I W).real {v | δ/2 ≤ gate i p J μ β η v} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [iid_inside hW] with v hv h'
    exact le_of_not_gt (fun hl => h' ⟨hv,hl.le⟩)
  change _ ≤ 2/δ * _
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [h,mul_le_mul_of_nonneg_left hh hd.le,gate_expect i p μ g.nn g.symm hW hb he]

end DirtyBH.FacePin
