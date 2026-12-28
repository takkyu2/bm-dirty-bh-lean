module

public import DirtyBH.SplitPath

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
variable {D P : ℝ → ℝ} {x y b K ε r : ℝ}

/-- Pointwise derivative budgets on the two sides of a splitting b. -/
def tracks (D P : ℝ → ℝ) (b K ε t : ℝ) :=
  (b ≤ D t → ∃ p, HasDerivAt P p t ∧ |p| ≤ K) ∧
  (D t ≤ b → ∃ p q, HasDerivAt (fun z => P z + Real.log (D z)) p t ∧
    HasDerivAt D q t ∧ 0 < q ∧ |p| ≤ K + ε * (q / D t))

theorem far_cost (h : x ≤ y) (hp : ContinuousOn P (Icc x y))
    (hd : ∀ z ∈ Ioo x y, tracks D P b K ε z) (hb : ∀ z ∈ Icc x y, b ≤ D z) :
    |P y - P x| ≤ K*(y-x) := by
  rw [mul_sub]
  refine mvt_budget (A := fun z => K*z) h hp (by fun_prop) ?_
  intro z hz
  obtain ⟨p,hh,he⟩ := (hd z hz).1 (hb z (Ioo_subset_Icc_self hz))
  exact ⟨p,K,hh,by simpa using (hasDerivAt_id' z).const_mul K,he⟩

theorem near_cost (h : x ≤ y) (hc : Continuous D) (hp : ContinuousOn P (Icc x y))
    (hd : ∀ z ∈ Ioo x y, tracks D P b K ε z)
    (hb : ∀ z ∈ Icc x y, 0 < D z ∧ D z ≤ b) :
    |P y + Real.log (D y) - (P x + Real.log (D x))| ≤
      K*(y-x) + ε*(Real.log (D y)-Real.log (D x)) := by
  rw [mul_sub,mul_sub,sub_add_sub_comm]
  have hlog := hc.continuousOn.log (fun z hz => (hb z hz).1.ne')
  refine mvt_budget (F := fun z => P z + Real.log (D z))
    (A := fun z => K*z + ε*Real.log (D z)) h (hp.add hlog)
    ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hlog)) ?_
  intro z hz
  obtain ⟨ha,hb'⟩ := hb z (Ioo_subset_Icc_self hz)
  obtain ⟨p,q,hh,hq,_,he⟩ := (hd z hz).2 hb'
  have hK : HasDerivAt (fun z => K*z) K z := by simpa using (hasDerivAt_id' z).const_mul K
  exact ⟨_,_,hh,hK.add ((hq.log ha.ne').const_mul ε),he⟩

theorem interval_cost (h : x ≤ y) (hc : Continuous D) (hp : ContinuousOn P (Icc x y))
    (hd : ∀ z ∈ Ioo x y, tracks D P b K ε z) (hy : b ≤ D y)
    (hb : r ≤ b) (hr : 0 < r) (he : 0 ≤ ε) (h₀ : ∀ z ∈ Icc x y, r ≤ D z) :
    |P y + Real.log b - (P x + Real.log (min (D x) b))| ≤
      K*(y-x) + ε*(Real.log b-Real.log r) := by
  obtain ⟨z,hz,hf,hn⟩ := split_path h hc hy (fun t ht ht' => by
    obtain ⟨p,q,_,hq,hq',_⟩ := (hd t ht).2 ht'.le
    exact ⟨q,hq,hq'⟩)
  have h₁ := far_cost hz.2 (hp.mono (Icc_subset_Icc_left hz.1))
    (fun t ht => hd t ⟨hz.1.trans_lt ht.1,ht.2⟩) hf
  rcases hn with hx|⟨hx,hn⟩
  · subst z
    rw [min_eq_right (hf x (left_mem_Icc.mpr h)),add_sub_add_right_eq_sub]
    exact h₁.trans (le_add_of_nonneg_right
      (mul_nonneg he (sub_nonneg.mpr (Real.log_le_log hr hb))))
  have h₂ := near_cost hz.1 hc (hp.mono (Icc_subset_Icc_right hz.2))
    (fun t ht => hd t ⟨ht.1,ht.2.trans_le hz.2⟩)
    (fun t ht => ⟨hr.trans_le (h₀ t ⟨ht.1,ht.2.trans hz.2⟩),hn t ht⟩)
  rw [hx] at h₂
  rw [min_eq_left (hn x (left_mem_Icc.mpr hz.1))]
  have h₃ := mul_le_mul_of_nonneg_left (Real.log_le_log hr (h₀ x (left_mem_Icc.mpr h))) he
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,h₃]

end DirtyBH.Res
