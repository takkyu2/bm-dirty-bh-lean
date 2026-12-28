module

public import DirtyBH.RouteBound

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {m k r : ℕ} {x : I} {f : I → Site} {z : Site}

def taxi (z : Site) := z.1.natAbs + z.2.natAbs

def square (f : I → Site) (k : ℕ) := univ.filter fun i => f i ∈ frame k

omit [DecidableEq I] in
@[simp] theorem in_square : x ∈ square f k ↔ f x ∈ frame k := by simp [square]

theorem backstep (hz : z ∈ frame k) (hn : z ≠ 0) :
    ∃ y ∈ frame k, taxi y < taxi z ∧ taxi (y-z) = 1 := by
  rcases z with ⟨i,j⟩
  simp only [frame_mem,taxi,Prod.fst_sub,Prod.snd_sub] at hz ⊢
  have hh : i ≠ 0 ∨ j ≠ 0 := by
    by_contra! he
    exact hn (Prod.ext he.1 he.2)
  by_cases hi : i < 0
  · exact ⟨(i+1,j),by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
  by_cases hi' : 0 < i
  · exact ⟨(i-1,j),by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
  by_cases hj : j < 0
  · exact ⟨(i,j+1),by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
  exact ⟨(i,j-1),by dsimp; omega,by dsimp; omega,by dsimp; omega⟩

structure CoreMap (f : I → Site) (J : I → I → ℝ) (t : ℝ) (x : I) (k : ℕ) : Prop where
  inject : Function.Injective f
  centre : f x = 0
  fill : ∀ z ∈ frame (k+1), ∃ i, f i = z
  edges : ∀ i j, J i j = gridBond t (f i) (f j)

omit [DecidableEq I] [Fintype I] in
theorem CoreMap.path (u : CoreMap f J t x k) {y : I}
    (hy : f y ∈ frame (k+1)) (hm : taxi (f y) ≤ m) : Reached J t x m y := by
  induction m generalizing y with
  | zero =>
    have he : f y = 0 := by
      unfold taxi at hm
      apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> omega
    rw [u.inject (he.trans u.centre.symm)]
    exact .root _
  | succ m ih =>
    by_cases h : f y = 0
    · rw [u.inject (h.trans u.centre.symm)]
      exact .root _
    obtain ⟨z,hz,hh,he⟩ := backstep hy h
    obtain ⟨i,rfl⟩ := u.fill _ hz
    refine .next (ih hz (by omega)) ?_
    simp only [taxi,Prod.fst_sub,Prod.snd_sub] at he
    rw [u.edges,gridBond,ite_eq_left he]

end DirtyBH.Res
