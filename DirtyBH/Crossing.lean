module

public import DirtyBH.Purity

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Charge

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {ε u h : ℝ}

theorem share_ct (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 ≤ β) (b : Bool) (k : ℤ) :
    Continuous fun r => share (ham v (μ+sign b*r) J) β k := by
  have hh : Continuous fun r => ham v (μ+sign b*r) J := by
    simp_rw [tilt_ham]
    exact continuous_const.sub ((continuous_const.mul continuous_id).smul continuous_const)
  refine continuous_finsetSum _ fun m _ => ?_
  by_cases hm : mass m = k
  · simp only [hm,↓reduceIte,wt]
    exact (((heat_ct β).comp hh).matrix_elem m m).div ((part_ct β).comp hh)
      (fun r => (part_pos v _ hJ hb).ne')
  · simp only [hm,↓reduceIte]; exact continuous_const

theorem peak_or_small (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hb : u ≤ β)
    (hh : 0 ≤ h) {k : ℤ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (heq : (Fintype.card I:ℝ)^2 * ε ≤ 1/16) (b : Bool)
    (hk : 1-ε ≤ share (ham v μ J) β k) :
    |mean (ham v (μ+sign b*h) J) β - mean (ham v μ J) β| ≤ 2 * Fintype.card I * ε ∨
    ε^2 ≤ Real.exp (u*h) * ∑ x, obs (ham v μ J) β u b x := by
  have hβ := hu.trans hb
  by_cases h₁ : 1-ε ≤ share (ham v (μ+sign b*h) J) β k
  · left
    rw [← sub_sub_sub_cancel_right _ _ (k:ℝ)]
    exact (abs_sub _ _).trans ((add_le_add (near_charge _ _ hJ hβ h₁ he')
      (near_charge _ _ hJ hβ hk he')).trans_eq (by ring))
  · right
    let F := fun r => share (ham v (μ+sign b*r) J) β k
    have h₀ : 1-ε ≤ F 0 := by simpa [F] using hk
    obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc' hh (share_ct v μ hJ hβ b k).continuousOn
      (show 1-ε ∈ Set.Icc (F h) (F 0) from ⟨(not_le.mp h₁).le,h₀⟩)
    obtain ⟨x,hx⟩ := peak_back v μ hJ hs hu hb hr.1 he he' heq b hk hr'
    have hn (x) := (obs_range v μ hJ hs hu hb b x).1
    refine hx.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hu))
      ?_ (hn _) (Real.exp_pos _).le)
    exact single_le_sum (f := fun x => obs (ham v μ J) β u b x)
      (fun i _ => hn i) (mem_univ x)

theorem cross_test (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hb : u ≤ β)
    (hh : 0 ≤ h) (he : 0 < ε) (he' : ε ≤ 1/2)
    (heq : (Fintype.card I:ℝ)^2 * ε ≤ 1/16) (b : Bool)
    (hη : 0 ≤ η) (ha : 1 ≤ β*η) (hc : 8 ≤ ε*(β*η)) :
    let q := (Fintype.card I:ℝ)
    let S := ∑ x, obs (ham v μ J) β u b x
    ε^2 * |mean (ham v (μ+sign b*h) J) β - mean (ham v μ J) β| ≤
      2*q*ε^3 + 2*q*ε^2 * swing J μ β η v + q*Real.exp (u*h)*S := by
  let q := (Fintype.card I:ℝ)
  let S := ∑ x, obs (ham v μ J) β u b x
  let M := |mean (ham v (μ+sign b*h) J) β - mean (ham v μ J) β|
  have hβ := hu.trans hb
  have hq : 0 ≤ q := by unfold q; positivity
  have hm : M ≤ q := by
    have h₁ := mean_range v (μ+sign b*h) hJ hβ
    have h₂ := mean_range v μ hJ hβ
    unfold M
    rw [abs_le]
    unfold q
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  have hS : 0 ≤ S := sum_nonneg fun x _ => (obs_range v μ hJ hs hu hb b x).1
  have hp : 0 ≤ q*Real.exp (u*h)*S := by positivity
  have hn : 0 ≤ 2*q*ε^2 * swing J μ β η v :=
    mul_nonneg (by positivity) (swing_nn μ hJ hβ hη v)
  have h₀ : 0 ≤ 2*q*ε^3 := by positivity
  change ε^2*M ≤ 2*q*ε^3 + 2*q*ε^2 * swing J μ β η v + q*Real.exp (u*h)*S
  by_cases hv : swing J μ β η v ≤ 1/2
  · obtain ⟨k,hk⟩ := concentrated v μ hJ hβ ha hc hv
    rcases peak_or_small v μ hJ hs hu hb hh he he' heq b hk with hl|hl
    · have heM : M ≤ 2*q*ε := hl
      linarith only [hn,hp,mul_le_mul_of_nonneg_left heM (sq_nonneg ε)]
    · have heS : ε^2 ≤ Real.exp (u*h)*S := hl
      linarith only [hn,h₀,mul_le_mul_of_nonneg_right heS hq,mul_le_mul_of_nonneg_left hm (sq_nonneg ε)]
  · have hs' : 1/2 ≤ swing J μ β η v := le_of_not_ge hv
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg ε),hp,h₀,
      mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 2*q*ε^2)]

end DirtyBH.Charge
