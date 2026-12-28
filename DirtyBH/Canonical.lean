module

public import DirtyBH.TrackPoint

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {K : Mat I} {B : Basis H} {C : Basis K} {q d : ℝ}
    {i j k r : Conf I} {x : I}

structure First (B : Basis H) (q : ℝ) (i : Conf I) : Prop where
  sector : B.q i = q
  low : ∀ m, B.q m = q → B.e i ≤ B.e m

structure Next (B : Basis H) (q : ℝ) (i j : Conf I) : Prop extends First B q i where
  same : B.q j = q
  diff : j ≠ i
  high : ∀ m, m ≠ i → B.q m = q → B.e j ≤ B.e m

theorem Next.stays (h : Next B q i j) : Res.stays B i (B.e j-B.e i) := by
  intro m hm hn
  rw [add_sub_cancel]
  exact h.high m hm (hn.trans h.sector)

theorem First.exists (B : Basis H) (h : ∃ m, B.q m = q) : ∃ i, First B q i := by
  classical
  let s := univ.filter (fun m => B.q m = q)
  obtain ⟨m,hm⟩ := h
  obtain ⟨i,hi,he⟩ := exists_min_image s B.e ⟨m,mem_filter.mpr ⟨mem_univ _,hm⟩⟩
  exact ⟨i,(mem_filter.mp hi).2,fun n hn => he _ (mem_filter.mpr ⟨mem_univ _,hn⟩)⟩

theorem Next.exists (B : Basis H) (h : ∃ i j, B.q i = q ∧ B.q j = q ∧ j ≠ i) :
    ∃ i j, Next B q i j := by
  classical
  obtain ⟨m,n,hm,hn,hne⟩ := h
  obtain ⟨i,hi⟩ := First.exists B ⟨m,hm⟩
  let s := (univ.erase i).filter (fun m => B.q m = q)
  have hs : s.Nonempty := by
    by_cases e : m = i
    · subst m; exact ⟨n,mem_filter.mpr ⟨mem_erase.mpr ⟨hne,mem_univ _⟩,hn⟩⟩
    exact ⟨m,mem_filter.mpr ⟨mem_erase.mpr ⟨e,mem_univ _⟩,hm⟩⟩
  obtain ⟨j,hj,he⟩ := exists_min_image s B.e hs
  obtain ⟨hh,hq⟩ := mem_filter.mp hj
  exact ⟨i,j,hi,hq,(mem_erase.mp hh).1,fun k hk hq =>
    he _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hk,mem_univ _⟩,hq⟩)⟩

theorem First.energy (h : First B q i) {f : Vec I} (hf : inSector f q) :
    B.e i * (f ⬝ᵥ f) ≤ f ⬝ᵥ H *ᵥ f := sector_ray B hf h.low

theorem Next.energy (h : Next B q i j) {f : Vec I} (hf : inSector f q)
    (hi : mode B f i = 0) : B.e j * (f ⬝ᵥ f) ≤ f ⬝ᵥ H *ᵥ f := by
  have ha := h.stays.ray (f := f) (by rw [h.sector]; exact hf)
  simpa [hi] using ha

theorem mode_ne (C : Basis K) {f : Vec I} (hf : inSector f q) (hn : f ⬝ᵥ f = 1) :
    ∃ m, C.q m = q := by
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ m, mode C f m^2 ≠ 0 by rw [mode_norm,hn]; norm_num)
  exact ⟨m,mode_sector hf (fun h => hm (by rw [h]; norm_num))⟩

theorem First.copy (h : First B q i) (C : Basis K) : ∃ k, First C q k :=
  First.exists C (mode_ne C (q := q) (by rw [← h.sector]; exact B.fixed i) (B.normal i))

end DirtyBH.Res
