module

public import DirtyBH.StopInterval

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Set
variable {D A V : ℝ → ℝ} {l y b K ε r m α T M x : ℝ}

def productBand (D A : ℝ → ℝ) (b y M x : ℝ) :=
  A y * b / Real.exp M ≤ A x * min (D x) b ∧
    A x * min (D x) b ≤ A y * b * Real.exp M

theorem log_band {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : |Real.log a - Real.log c| ≤ M) :
    a / Real.exp M ≤ c ∧ c ≤ a * Real.exp M := by
  have h₁ := (abs_le.mp h).1
  have h₂ := (abs_le.mp h).2
  have hl := Real.exp_le_exp.mpr (show Real.log a - M ≤ Real.log c by linarith only [h₂])
  have hu := Real.exp_le_exp.mpr (show Real.log c ≤ Real.log a + M by linarith only [h₁])
  rw [Real.exp_sub,Real.exp_log ha,Real.exp_log hc] at hl
  rw [Real.exp_add,Real.exp_log ha,Real.exp_log hc] at hu
  exact ⟨hl,hu⟩

theorem controlled (hx : x ∈ Icc l y) (hc : Continuous D) (hy : b ≤ D y)
    (hb : r ≤ b) (hr : 0 < r) (he : 0 ≤ ε) (hk : 0 ≤ K)
    (hM : K*(y-l) + ε*(Real.log b-Real.log r) ≤ M)
    (hs : ∀ t ∈ Icc x y, r ≤ D t ∧ 0 < A t ∧ ContinuousAt A t)
    (hd : ∀ z ∈ Ioo x y, tracks D (fun t => Real.log (A t)) b K ε z) :
    productBand D A b y M x := by
  have hp (t) (ht : t ∈ Icc x y) := hs t ht
  have hh := (interval_cost hx.2 hc (show ContinuousOn (fun z => Real.log (A z))
    (Icc x y) from fun z hz => ((hp z hz).2.2.log (hp z hz).2.1.ne').continuousWithinAt)
    hd hy hb hr he (fun z hz => (hp z hz).1)).trans
    ((add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 y) hk) _).trans hM)
  have h₁ := hp x (left_mem_Icc.mpr hx.2)
  have h₂ := hp y (right_mem_Icc.mpr hx.2)
  have h₃ := lt_min (hr.trans_le h₁.1) (hr.trans_le hb)
  apply log_band (mul_pos h₂.2.1 (hr.trans_le hb)) (mul_pos h₁.2.1 h₃)
  rwa [Real.log_mul h₂.2.1.ne' (hr.trans_le hb).ne',Real.log_mul h₁.2.1.ne' h₃.ne']

/-- Stop at the desired splitting, keeping the transfer inside its bootstrap interval.
The estimates hold on the entire right interval and thus survive rounding the potential. -/
theorem tune (hl : l ≤ y) (h : ¬safe D A V r m α T l)
    (hy : safe D A V r m α T y) (hc : Continuous D) (hv : Continuous V)
    (ha : ∀ z ∈ Icc l y, r ≤ D z → ContinuousAt A z)
    (h₀ : b ≤ D y) (hb : r ≤ b) (hr : 0 < r) (he : 0 ≤ ε) (hk : 0 ≤ K)
    (hα : 0 < α) (hM : K*(y-l) + ε*(Real.log b-Real.log r) ≤ M)
    (h₁ : α*b < A y * b / Real.exp M) (h₂ : A y * b * Real.exp M < T*r)
    (hd : ∀ z ∈ Icc l y, safe D A V r m α T z →
      tracks D (fun t => Real.log (A t)) b K ε z)
    (hg : ∀ z ∈ Icc l y, closedSafe D A V r m α T z → m < V z) :
    ∃ z ∈ Ico l y, D z = r ∧ ∀ t ∈ Icc z y,
      closedSafe D A V r m α T t ∧ productBand D A b y M t := by
  obtain ⟨z,hz,hn,hw,hs⟩ := stop_interval hl h hy hc hv ha
  have hp (t) (ht : t ∈ Icc z y) : productBand D A b y M t := by
    refine controlled ⟨hz.1.trans ht.1,ht.2⟩ hc h₀ hb hr he hk hM ?_ ?_
    · intro w hh
      have hw' := hw w ⟨ht.1.trans hh.1,hh.2⟩
      exact ⟨hw'.1,hα.trans_le hw'.2.2.1,ha w ⟨hz.1.trans (ht.1.trans hh.1),hh.2⟩ hw'.1⟩
    · intro w hh
      exact hd w ⟨hz.1.trans (ht.1.trans hh.1.le),hh.2.le⟩
        (hs w ⟨ht.1.trans_lt hh.1,hh.2.le⟩)
  refine ⟨z,hz,?_,fun t ht => ⟨hw t ht,hp t ht⟩⟩
  have hf := hp z (left_mem_Icc.mpr hz.2.le)
  have hj := hw z (left_mem_Icc.mpr hz.2.le)
  have hu := hα.le.trans hj.2.2.1
  have hl' : α < A z := by
    apply lt_of_mul_lt_mul_right _ (hr.trans_le hb).le
    exact (h₁.trans_le hf.1).trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hu)
  have ht' : A z < T := by
    apply lt_of_mul_lt_mul_right _ hr.le
    exact (mul_le_mul_of_nonneg_left (le_min hj.1 hb) hu).trans_lt (hf.2.trans_lt h₂)
  exact le_antisymm (le_of_not_gt fun hh => hn ⟨hh,hg z ⟨hz.1,hz.2.le⟩ hj,hl',ht'⟩) hj.1

end DirtyBH.Res
