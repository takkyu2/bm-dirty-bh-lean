module

public import DirtyBH.FirstHit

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
variable {D F : ℝ → ℝ} {x y b K : ℝ}

theorem mvt_nn (h : x ≤ y) (hc : ContinuousOn F (Icc x y))
    (hd : ∀ z ∈ Ioo x y, ∃ p, HasDerivAt F p z ∧ 0 ≤ p) : F x ≤ F y := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc x y) hc ?_ ?_
    (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · rw [interior_Icc]
    intro z hz
    obtain ⟨p,hp,_⟩ := hd z hz
    exact hp.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro z hz
    obtain ⟨p,hp,hp'⟩ := hd z hz
    rwa [hp.deriv]

theorem mvt_budget {A : ℝ → ℝ} (h : x ≤ y) (hc : ContinuousOn F (Icc x y))
    (ha : ContinuousOn A (Icc x y))
    (hd : ∀ z ∈ Ioo x y, ∃ p q, HasDerivAt F p z ∧ HasDerivAt A q z ∧ |p| ≤ q) :
    |F y - F x| ≤ A y - A x := by
  have hs := mvt_nn h (ha.add hc) fun z hz => by
    obtain ⟨p,q,hp,hq,he⟩ := hd z hz
    exact ⟨_,hq.add hp,by linarith only [(abs_le.mp he).1]⟩
  have ht := mvt_nn h (ha.sub hc) fun z hz => by
    obtain ⟨p,q,hp,hq,he⟩ := hd z hz
    exact ⟨_,hq.sub hp,by linarith only [(abs_le.mp he).2]⟩
  simp only [Pi.add_apply,Pi.sub_apply] at hs ht
  rw [abs_le]
  constructor <;> linarith only [hs,ht]

/-- Once the splitting has left the low-doublet range upwards it cannot
return below the threshold before the starting end of the path. -/
theorem no_dip (h : x ≤ y) (hc : ContinuousOn D (Icc x y)) (hx : b ≤ D x) (hy : b ≤ D y)
    (hd : ∀ z ∈ Ioo x y, D z < b → ∃ p, HasDerivAt D p z ∧ 0 < p) :
    ∀ z ∈ Icc x y, b ≤ D z := by
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h) hc
  suffices b ≤ D z from fun _ hw => this.trans (hz' hw)
  by_contra! he
  have hi : z ∈ Ioo x y := ⟨hz.1.lt_of_ne (by intro h; subst z; linarith),
    hz.2.lt_of_ne (by intro h; subst z; linarith)⟩
  have hm : IsLocalMin D z := hz'.isLocalMin (Icc_mem_nhds hi.1 hi.2)
  obtain ⟨p,hp,hp'⟩ := hd z hi he
  exact hp'.ne' (hm.hasDerivAt_eq_zero hp)

/-- Split at the first crossing of the threshold with increasing potential. -/
theorem split_path (h : x ≤ y) (hc : Continuous D) (hy : b ≤ D y)
    (hd : ∀ z ∈ Ioo x y, D z < b → ∃ p, HasDerivAt D p z ∧ 0 < p) :
    ∃ z ∈ Icc x y, (∀ t ∈ Icc z y, b ≤ D t) ∧
      (z = x ∨ (D z = b ∧ ∀ t ∈ Icc x z, D t ≤ b)) := by
  by_cases hx : b ≤ D x
  · exact ⟨x,left_mem_Icc.mpr h,no_dip h hc.continuousOn hx hy hd,Or.inl rfl⟩
  have he := intermediate_value_Icc h hc.continuousOn (show b ∈ Icc (D x) (D y)
    from ⟨(not_le.mp hx).le,hy⟩)
  have hs : (Icc x y ∩ D ⁻¹' {b}).Nonempty := by
    obtain ⟨z,hz,hb⟩ := he
    exact ⟨z,hz,hb⟩
  obtain ⟨z,⟨hz,hb⟩,hm⟩ := (isCompact_Icc.inter_right
    (isClosed_singleton.preimage hc)).exists_isLeast hs
  change D z = b at hb
  refine ⟨z,hz,no_dip hz.2 hc.continuousOn hb.ge hy
    (fun t ht => hd t ⟨hz.1.trans_lt ht.1,ht.2⟩),Or.inr ⟨hb,?_⟩⟩
  intro t ht
  by_contra! hh
  obtain ⟨s,hst,hbs⟩ := intermediate_value_Icc ht.1 hc.continuousOn
    (show b ∈ Icc (D x) (D t) from ⟨(not_le.mp hx).le,hh.le⟩)
  have hzs := hm (show s ∈ Icc x y ∩ D ⁻¹' {b} from
    ⟨⟨hst.1,hst.2.trans (ht.2.trans hz.2)⟩,hbs⟩)
  have heq := le_antisymm ht.2 (hzs.trans hst.2)
  subst t; linarith

end DirtyBH.Res
