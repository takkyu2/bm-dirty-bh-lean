module

public import DirtyBH.PinTight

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
open Optics
variable {n : ℕ} {p : ℝ} {i : I}

theorem patch_link (t : ℝ) (n : ℕ) : linked (localJ t (n+1)) t := by
  rintro ⟨⟨x,y⟩,hx⟩
  have hs := (frame_mem _).mp hx
  change max x.natAbs y.natAbs < len (n+1) at hs
  have hl : 2 ≤ len (n+1) := by rw [len_succ]; have := len_pos n; omega
  by_cases h : 0 ≤ x
  · have hj : (x-1,y) ∈ frame (len (n+1)) := (frame_mem _).mpr (by dsimp; omega)
    refine ⟨⟨_,hj⟩,?_⟩
    simp [localJ,Scale.sub,gridBond]
  · have hj : (x+1,y) ∈ frame (len (n+1)) := (frame_mem _).mpr (by dsimp; omega)
    refine ⟨⟨_,hj⟩,?_⟩
    simp [localJ,Scale.sub,gridBond]

omit [Fintype I] [DecidableEq I] in
theorem link_image {D : Finset I} {e : Patch (n+1) → I}
    (hr : ∀ z, z ∈ D ↔ z ∈ Set.range e)
    (h : ∀ i j, J (e i) (e j) = localJ t (n+1) i j) :
    linked (Scale.sub J D) t := by
  rintro ⟨x,hx⟩
  obtain ⟨u,rfl⟩ := (hr _).mp hx
  obtain ⟨v,hv⟩ := patch_link t n u
  exact ⟨⟨e v,(hr _).mpr ⟨v,rfl⟩⟩,(h u v).trans hv⟩

theorem torus_link {L : ℕ} (hl : 4 * len (n+1) < L) (t : ℝ) :
    linked (bond (L := L) t) t := by
  intro x
  obtain ⟨_,hx,_,_,hj⟩ := patch_at (t := t) x hl
  obtain ⟨i,hi⟩ := patch_link t n (root _)
  refine ⟨patchAt x i,?_⟩
  have h := hj (root _) i
  rwa [hx,hi] at h

end DirtyBH.FacePin
