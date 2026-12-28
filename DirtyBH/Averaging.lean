module

public import DirtyBH.Mean
public import DirtyBH.Law

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.HC

open Wire
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}


variable {W β η : ℝ}

def swing (J : I → I → ℝ) (μ β η : ℝ) (v : I → ℝ) :=
  mean (ham v (μ+η) J) β - mean (ham v (μ-η) J) β

theorem swing_ct (μ η : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β) :
    Continuous (swing J μ β η) := (mean_ct _ hJ hb).sub (mean_ct _ hJ hb)

theorem swing_nn (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (he : 0 ≤ η) (v : I → ℝ) : 0 ≤ swing J μ β η v :=
  sub_nonneg.mpr (mean_mono v hJ hb (by linarith : μ-η ≤ μ+η))

theorem swing_expect (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (hW : 0 < W) (he : 0 ≤ η) (hw : η ≤ W) :
    (∫ v, swing J μ β η v ∂iid I W) ≤ (Fintype.card I:ℝ)^2 * (η/W) := by
  have h := shell hW he hw (by positivity : (0:ℝ) ≤ Fintype.card I)
    _ (mean_ct (μ+η) hJ hb) (fun v => mean_range v _ hJ hb)
  simpa only [shift_pot,show μ+η-2*η = μ-η by ring,swing,sq,mul_assoc] using h

theorem swing_prob (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (hW : 0 < W) (he : 0 ≤ η) (hw : η ≤ W) :
    (iid I W).real {v | 1/2 ≤ swing J μ β η v} ≤ 2 * (Fintype.card I:ℝ)^2 * (η/W) := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (swing_nn μ hJ hb he)) (iid_int hW (swing_ct μ η hJ hb)) (1/2)
  linarith [swing_expect μ hJ hb hW he hw]

theorem control_prob (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 ≤ β) (hW : 0 < W) (he : 0 < η) (hw : η ≤ W) :
    (iid I W).real {v | ∃ x y, 8/η < susc (ham v μ J) β x y} ≤
      2 * (Fintype.card I:ℝ)^2 * (η/W) := by
  let _ := iid_prob (I := I) hW
  refine (measureReal_mono ?_).trans (swing_prob μ hJ hb hW he.le hw)
  rintro v ⟨x,y,h⟩
  exact le_of_not_gt fun l => h.not_ge (response_control v μ hJ hs hb he l.le x y)

end DirtyBH.HC
