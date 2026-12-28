module

public import DirtyBH.Warmup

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

/-- After ten coarsenings, a separate test for each point is affordable.
The factor eight lets probability and size each catch up with the final rates. -/
def unitB (n : ℕ) := unitA 10 * 8^n
def sizeB (n : ℕ) := 133 + 6*n
def lossB (n : ℕ) := 512*2^n + 2*sizeB n + 25
def gainB (n : ℕ) := 2^26*4^n + 2048*2^n

theorem unitB_pos (n : ℕ) : 0 < unitB n := by unfold unitB; have := unitA_pos 10; positivity

theorem unitB_succ (n : ℕ) : unitB (n+1) = 8 * unitB n := by
  unfold unitB; rw [pow_succ]; ring

theorem sizeB_bound (n : ℕ) : cap (11*unitB n) ≤ 2^sizeB n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [unitB_succ,show sizeB (n+1) = sizeB n + 6 by unfold sizeB; omega,pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    unfold cap
    exact le_of_eq (by ring)

theorem gainB_step (n : ℕ) :
    3*sizeB (n+1) + lossB (n+1) + gainB (n+1) ≤ gainB n * 4 + 2 := by
  unfold lossB gainB sizeB
  simp only [pow_succ]
  have hh : n+1 ≤ 2^n := by
    induction n with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  omega

theorem dyad_anti (h : p ≤ p') : dyad p' ≤ dyad p := by
  unfold dyad
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem lacks_le (h : a ≤ a') :
    lacks d J t μ β l k a ⊆ lacks d J t μ β l k a' := by
  rintro v ⟨x,y,hxy,hv⟩
  exact ⟨x,y,hxy,(dyad_anti h).trans_lt hv⟩

theorem relay (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) (hi : Fintype.card I ≤ 2^sizeB n)
    (hf : n = 0 → Fits d (unitB n)) :
    (iid I W).real (lacks d J t μ β (8*unitB n) (sizeB n) (gainB n)) ≤ dyad (lossB n) := by
  induction n generalizing I with
  | zero =>
    let _ := iid_prob (I := I) hW
    have ha : gainB 0 ≤ gainA 10 := by decide
    have hp : lossB 0 ≤ lossA 10 := by decide
    exact (measureReal_mono (lacks_le (k := sizeA 10) (l := 8*unitA 10) ha)).trans
      ((start_mesh g hW ht ht' hb μ 10 (hf rfl)).trans (dyad_anti hp))
  | succ n ih =>
    let l := 8*unitB n
    have h := unitB_pos n
    have hl : 0 < l := by unfold l; omega
    have hu (x : I) : Patch d l l (sizeB n) (ball d x l) x := by
      refine ⟨Finset.Subset.refl _,Finset.Subset.refl _,(g.size _ _ hl).trans ?_⟩
      refine le_trans ?_ (sizeB_bound n)
      unfold cap l
      gcongr
      omega
    refine shuttle (a := gainB n) (p := lossB n) (w := sizeB (n+1)) (m := 4)
      (U := fun x => ball d x l) (sel := id) g hW ht ht' hb hl hl hu ?_
      hi hi ?_ ?_ (gainB_step n)
    · intro i
      have he := inside g hl i
      exact ih (g.subgraph _) (by rw [Fintype.card_coe]; exact (hu i).size) (fun _ =>
        Fits.subset he (fun j hj => mem_ball.mpr (by have := mem_ball.mp hj; change d i j < l at this; unfold l at this; omega)))
    · unfold l; rw [unitB_succ]; omega
    · unfold lossB sizeB; rw [pow_succ]; omega

end DirtyBH.Barrier
