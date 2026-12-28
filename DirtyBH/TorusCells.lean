module

public import DirtyBH.JumpWell

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Jump

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res FacePin
variable {v : I → ℝ} {d : I → I → ℕ}

open Optics
variable {L A k : ℕ} {τ : ℝ}

/-- A pair of sites separated along a periodic axis. -/
theorem two_sites (hl : 16*A < L) : ∃ pt : Fin 2 → Torus L, apartAt radius pt A := by
  let x : Fin L := ⟨0,by omega⟩
  let y : Fin L := ⟨8*A,by omega⟩
  let pt := fun i : Fin 2 => if i = 0 then (x,x) else (y,x)
  have hh : 8*A ≤ radius (x,x) (y,x) := by
    simp only [radius,circ,x,y]
    omega
  have hi : 8*A ≤ radius (y,x) (x,x) := by rw [← (torus (t := 1) zero_le_one).sym]; exact hh
  refine ⟨pt,?_⟩
  intro i j he
  fin_cases i <;> fin_cases j
  · exact (he rfl).elim
  · exact hh
  · exact hi
  · exact (he rfl).elim

theorem periodic_core (x : Torus L) (t : ℝ) (ha : k < A) (hl : 16*A < L) :
    let D := ball radius x (2*A)
    CoreMap (fun i : D => disp x i.val) (Scale.sub (bond t) D) t
      ⟨x,by simp [D,mem_ball,radius,circ]; omega⟩ k := by
  intro D
  refine ⟨fun _ _ h => Subtype.ext (disp_inj x h),?_,?_,?_⟩
  · simp [disp,offset,not_lt.mpr (Int.natCast_nonneg L)]
  · intro z hz
    have hi : radius x (shift x z) < k+1 := rad_shift x hz (by omega)
    exact ⟨⟨shift x z,mem_ball.mpr (by omega)⟩,disp_shift x hz (by omega)⟩
  intro i j
  have hu (u : D) : radius x u.val < 2*A := mem_ball.mp u.property
  have h₁ (u : D) : 4*(offset x.1 u.val.1).natAbs < L := by
    rw [offset_len]; have := (max_lt_iff.mp (hu u)).1; omega
  have h₂ (u : D) : 4*(offset x.2 u.val.2).natAbs < L := by
    rw [offset_len]; have := (max_lt_iff.mp (hu u)).2; omega
  simp only [Scale.sub,bond,gridBond,disp,offset_local _ _ _ (h₁ i) (h₁ j),
    offset_local _ _ _ (h₂ i) (h₂ j)]

theorem periodic_grounds (ht : 0 < t) (hk : WideCore t τ k) (hτ : 0 < τ)
    (ha : k < A) (hl : 16*A < L) :
    ∃ pt : Fin 2 → Torus L, Grounds (torus ht.le) (cellsAt radius pt A) (halo radius pt A)
      pt τ A (2*k) (cap (k+1)) := by
  have g := torus (L := L) ht.le
  obtain ⟨pt,he⟩ := two_sites hl
  refine ⟨pt,he.cut g le_rfl,g.single,?_,?_,?_⟩
  · intro i y hy
    have hh : radius (pt i) y < 2*A := mem_ball.mp hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_ball.mpr (by omega)⟩
  · intro y hy
    obtain ⟨i,_,hi⟩ := collar_ring g hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_ball.mpr hi⟩
  intro i
  have hc := (periodic_core (pt i) t ha hl).chamber hk hτ
  refine ⟨_,_,hc,?_⟩
  intro j hj
  have hh := in_square.mp hj
  change disp (pt i) j.val ∈ frame (k+1) at hh
  rw [frame_mem,disp,offset_len,offset_len] at hh
  exact he.interior g le_rfl (i := i) (lt_of_lt_of_le hh ha)

end DirtyBH.Jump
