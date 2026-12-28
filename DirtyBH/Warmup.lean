module

public import DirtyBH.Net
public import DirtyBH.Seed
public import DirtyBH.Shuttle

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {d : I → I → ℕ} {v : I → ℝ} {x y z : I} {D : Finset I}
  {l k p a r m l' k' p' a' w : ℕ} {b : ℝ}

/-- The radius used for the inner test is eight units at each stage. -/
def unitA (n : ℕ) := 4096 * 32^n
def sizeA (n : ℕ) := 33 + 10*n
def lossA (n : ℕ) := 33 + 2^n
def gainA : ℕ → ℕ
  | 0 => 18
  | n+1 => 36 * 5^n

theorem unitA_pos (n : ℕ) : 0 < unitA n := by unfold unitA; positivity

theorem unitA_succ (n : ℕ) : unitA (n+1) = 32 * unitA n := by
  unfold unitA; rw [pow_succ]; ring

theorem sizeA_bound (n : ℕ) : cap (11 * unitA n) ≤ 2^sizeA n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [unitA_succ,show sizeA (n+1) = sizeA n + 10 by unfold sizeA; omega,pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    unfold cap
    exact le_of_eq (by ring)

theorem gainA_step (n : ℕ) :
    3*sizeA (n+1) + lossA (n+1) + gainA (n+1) ≤ gainA n * 11 + 2 := by
  cases n with
  | zero => decide
  | succ n =>
    unfold sizeA lossA
    simp only [gainA,pow_succ]
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ,pow_succ]
      omega

theorem start_mesh (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) (hf : Fits d (unitA n)) :
    (iid I W).real (lacks d J t μ β (8*unitA n) (sizeA n) (gainA n)) ≤ dyad (lossA n) := by
  have hi := (hf.card g (unitA_pos n)).trans (sizeA_bound n)
  induction n generalizing I with
  | zero => exact seed g hW ht ht' hb hi μ
  | succ n ih =>
    rw [unitA_succ] at hf ⊢
    have h := unitA_pos n
    obtain ⟨s,hs⟩ := divide g h hf
    have hu := tile_patch g hs h (sizeA_bound n)
    refine shuttle (a := gainA n) (p := lossA n) (w := 16) (m := 11) g hW ht ht' hb (by omega) (by omega) hu ?_
      hi (by norm_num [Bucket]) (by omega) ?_ (gainA_step n)
    · intro i
      have hc := contained g hs h i
      exact ih (g.subgraph _) hc ((hc.card (g.subgraph _) h).trans (sizeA_bound n))
    · unfold lossA; rw [pow_succ]; omega

end DirtyBH.Barrier
