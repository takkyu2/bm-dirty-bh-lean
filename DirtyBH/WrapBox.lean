module

public import DirtyBH.Slope

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {L : ℕ}

theorem offset_range (i : Fin L) (z : ℤ) (h : 2*z.natAbs < L) :
    ∃ j, offset i j = z := by
  by_cases hl : (i.val : ℤ) + z < 0
  · refine ⟨⟨((i.val : ℤ)+z+L).toNat, by omega⟩,?_⟩
    dsimp only [offset]
    split_ifs <;> omega
  by_cases hr : (i.val : ℤ) + z < L
  · refine ⟨⟨((i.val : ℤ)+z).toNat, by omega⟩,?_⟩
    dsimp only [offset]
    split_ifs <;> omega
  refine ⟨⟨((i.val : ℤ)+z-L).toNat, by omega⟩,?_⟩
  dsimp only [offset]
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
theorem offset_local (i j k : Fin L) (hj : 4*(offset i j).natAbs < L)
    (hk : 4*(offset i k).natAbs < L) :
    (offset i j - offset i k).natAbs = circ j k := by
  dsimp only [offset,circ] at *
  split_ifs at * <;> omega

theorem patch_embed (x : Torus L) {n : ℕ} (hl : 4 * len n < L) :
    ∃ e : Patch n → Torus L, Function.Injective e ∧ e (root n) = x ∧
      (∀ y, y ∈ ball radius x (len n) ↔ y ∈ Set.range e) ∧
      ∀ i j, bond t (e i) (e j) = localJ t n i j := by
  have hb (z : Patch n) : z.val.1.natAbs < len n ∧ z.val.2.natAbs < len n :=
    max_lt_iff.mp ((frame_mem _).mp z.property)
  have hh (z : Patch n) : ∃ y, disp x y = z.val := by
    obtain ⟨i,hi⟩ := offset_range x.1 z.val.1 (by have := (hb z).1; omega)
    obtain ⟨j,hj⟩ := offset_range x.2 z.val.2 (by have := (hb z).2; omega)
    exact ⟨(i,j),Prod.ext hi hj⟩
  choose e he using hh
  refine ⟨e,?_,?_,?_,?_⟩
  · intro i j hij
    apply Subtype.ext
    rw [← he,← he,hij]
  · apply disp_inj x
    rw [he]
    simp [root,disp,offset,not_lt.mpr (Int.natCast_nonneg L)]
    rfl
  · intro y
    have hy : y ∈ ball radius x (len n) ↔ disp x y ∈ frame (len n) := by
      simp [radius,frame_mem,disp,offset_len]
    rw [hy]
    exact ⟨fun h => ⟨⟨disp x y,h⟩,disp_inj x (he _)⟩,
      by rintro ⟨i,rfl⟩; rw [he]; exact i.property⟩
  · intro i j
    have ha (z : Patch n) : offset x.1 (e z).1 = z.val.1 := congrArg Prod.fst (he z)
    have hc (z : Patch n) : offset x.2 (e z).2 = z.val.2 := congrArg Prod.snd (he z)
    have h₁ (z : Patch n) : 4*(offset x.1 (e z).1).natAbs < L := by
      rw [ha]; have := (hb z).1; omega
    have h₂ (z : Patch n) : 4*(offset x.2 (e z).2).natAbs < L := by
      rw [hc]; have := (hb z).2; omega
    unfold bond localJ Scale.sub gridBond
    rw [← offset_local _ _ _ (h₁ i) (h₁ j),← offset_local _ _ _ (h₂ i) (h₂ j),ha,ha,hc,hc]

theorem torus_m (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 ≤ β)
    (μ : ℝ) (x : Torus L) {n : ℕ} (hl : 4 * len n < L) :
    |m W (bond t) β x μ - boxM W t β n μ| ≤ err n := by
  have g := torus (L := L) ht.le
  obtain ⟨e,he,hx,hr,hj⟩ := patch_embed (t := t) x hl
  have h := transport_m hW g.nn hb he hr hj (root n)
  rw [hx] at h
  rw [boxM,← h]
  exact trim_mean g hW ht hb n x continuous_id (near_free hW ht ht' hb μ n g x)

end DirtyBH.Pressure
