module

public import DirtyBH.PathCost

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
variable {D A V : ℝ → ℝ} {l y b K ε r m α T : ℝ}

/-- The point where a continuation from the right first meets a stopping condition. -/
theorem last_failure {P : ℝ → Prop} (hl : l ≤ y) (h : ¬P l) (hy : P y)
    (hop : ∀ z ∈ Icc l y, P z → ∀ᶠ t in 𝓝 z, P t) :
    ∃ z ∈ Ico l y, ¬P z ∧ ∀ t ∈ Ioc z y, P t := by
  let S := {z | z ∈ Icc l y ∧ ¬P z}
  have hn : S.Nonempty := ⟨l,left_mem_Icc.mpr hl,h⟩
  have hb : BddAbove S := ⟨y,fun _ h => h.1.2⟩
  have hz := csSup_mem_closure hn hb
  have hm := closure_minimal (show S ⊆ Icc l y from fun _ t => t.1) isClosed_Icc hz
  have hf : ¬P (sSup S) := by
    intro hp
    obtain ⟨t,ht,hs⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually
      (hop _ hm hp)).exists
    exact ht.2 hs
  refine ⟨_,⟨hm.1,hm.2.lt_of_ne (fun he => hf (he.symm ▸ hy))⟩,hf,?_⟩
  intro t ht
  by_contra h'
  exact ht.1.not_ge (le_csSup hb (show t ∈ S from ⟨⟨hm.1.trans ht.1.le,ht.2⟩,h'⟩))

def safe (D A V : ℝ → ℝ) (r m α T z : ℝ) :=
  r < D z ∧ m < V z ∧ α < A z ∧ A z < T

def closedSafe (D A V : ℝ → ℝ) (r m α T z : ℝ) :=
  r ≤ D z ∧ m ≤ V z ∧ α ≤ A z ∧ A z ≤ T

theorem safe.le {z : ℝ} (h : safe D A V r m α T z) : closedSafe D A V r m α T z :=
  ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩

theorem stop_interval (hl : l ≤ y) (h : ¬safe D A V r m α T l)
    (hy : safe D A V r m α T y) (hc : Continuous D) (hv : Continuous V)
    (ha : ∀ z ∈ Icc l y, r ≤ D z → ContinuousAt A z) :
    ∃ z ∈ Ico l y, ¬safe D A V r m α T z ∧
      (∀ t ∈ Icc z y, closedSafe D A V r m α T t) ∧
      ∀ t ∈ Ioc z y, safe D A V r m α T t := by
  have hop (z) (hz : z ∈ Icc l y) (hs : safe D A V r m α T z) :
      ∀ᶠ t in 𝓝 z, safe D A V r m α T t := by
    have ht := (ha z hz hs.1.le).tendsto
    exact ((hc.tendsto z).eventually (Ioi_mem_nhds hs.1)).and
      (((hv.tendsto z).eventually (Ioi_mem_nhds hs.2.1)).and
        (ht.eventually (Ioo_mem_nhds hs.2.2.1 hs.2.2.2)))
  obtain ⟨z,hz,hz',hs⟩ := last_failure hl h hy hop
  refine ⟨z,hz,hz',?_,hs⟩
  intro t ht
  rcases ht.1.eq_or_lt with he|he
  · subst t
    have ht : ∀ᶠ t in 𝓝[>] z, closedSafe D A V r m α T t :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hz.2)).mono fun t hm => (hs t hm).le
    have hd := ge_of_tendsto ((hc.tendsto z).mono_left nhdsWithin_le_nhds)
      (ht.mono fun _ hm => hm.1)
    have hu := (ha z ⟨hz.1,hz.2.le⟩ hd).tendsto.mono_left
      (show 𝓝[>] z ≤ 𝓝 z from nhdsWithin_le_nhds)
    exact ⟨hd,ge_of_tendsto ((hv.tendsto z).mono_left nhdsWithin_le_nhds)
      (ht.mono fun _ hm => hm.2.1),ge_of_tendsto hu (ht.mono fun _ hm => hm.2.2.1),
      le_of_tendsto hu (ht.mono fun _ hm => hm.2.2.2)⟩
  · exact (hs t ⟨he,ht.2⟩).le

end DirtyBH.Res
