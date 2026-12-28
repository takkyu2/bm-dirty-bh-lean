module

public import DirtyBH.SelectTests
public import DirtyBH.RouteCount

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {α : Type} {goal : α → Prop} {R : α → α → Prop}
  {S : Finset α} {i j : α}

/-- Least subset of the chosen sites that contains the target sites
and is closed under one more step. -/
def links (goal : α → Prop) (R : α → α → Prop) (S : Finset α) (i : α) :=
  ∀ A : Set α, (∀ j ∈ S, goal j → j ∈ A) →
    (∀ j ∈ S, ∀ k ∈ S, R j k → k ∈ A → j ∈ A) → i ∈ A

theorem links.base (hi : i ∈ S) (h : goal i) : links goal R S i :=
  fun _ ha _ => ha i hi h

theorem links.more (hi : i ∈ S) (hj : j ∈ S) (h : R i j)
    (hh : links goal R S j) : links goal R S i :=
  fun A ha hb => hb i hi j hj h (hh A ha hb)

theorem links.erase [DecidableEq α] (h : links goal R S i) (hi : ¬goal i) :
    ∃ j ∈ S.erase i, R i j ∧ links goal R (S.erase i) j := by
  by_contra hn
  let A := {j | j ∈ S.erase i ∧ links goal R (S.erase i) j}
  have hz : i ∈ A := by
    apply h A
    · intro j hj hg
      have he := mem_erase.mpr ⟨show j ≠ i by rintro rfl; contradiction,hj⟩
      exact ⟨he,links.base he hg⟩
    · intro j hj k _ hjk hk
      have he : j ≠ i := by
        rintro rfl
        exact hn ⟨k,hk.1,hjk,hk.2⟩
      have hm := mem_erase.mpr ⟨he,hj⟩
      exact ⟨hm,links.more hm hk.1 hjk hk.2⟩
  exact notMem_erase _ _ hz.1

variable {d : I → I → ℕ} {v : I → ℝ} {x y : I} {T : Finset (Tag I)}
  {k : Tag I}

def closeTo (d : I → I → ℕ) (x : I) (k : Tag I) : Prop :=
  d x k.1 ≤ 26 + rad k + 1

omit [Fintype I] [DecidableEq I] in
theorem rad_le (k : Tag I) : rad k ≤ 53 := by unfold rad; split <;> decide

theorem links.chain (g : Layout d J t) (hv : ∀ k ∈ T, v ∈ hit d J W μ k)
    (hs : Separate (scope d) T)
    (hk : k ∈ T) (hl : links (closeTo d x) (touch d) T k)
    (n : ℕ) (hd : 107*n ≤ d x k.1) :
    Barrier.chain (hit d J W μ) (scope d) (touch d) v n T k := by
  induction n generalizing T k with
  | zero => exact ⟨hk,hv k hk⟩
  | succ n ih =>
    have hm := rad_le k
    have h : ¬closeTo d x k := by unfold closeTo; omega
    obtain ⟨j,hj,ha,he⟩ := hl.erase h
    refine ⟨hk,hv k hk,j,ha,chain_mono (ih ?_ ?_ hj he ?_) ?_⟩
    · exact fun i hi => hv i (mem_of_mem_erase hi)
    · exact fun i hi l hl => hs i (mem_of_mem_erase hi) l (mem_of_mem_erase hl)
    · have := g.tri x j.1 k.1
      rw [g.sym j.1 k.1] at this
      have := rad_le j
      unfold touch at ha
      omega
    · intro i hi
      obtain ⟨hne,hm⟩ := mem_erase.mp hi
      exact mem_filter.mpr ⟨hm,hs k hk i hm hne.symm⟩

end DirtyBH.Barrier
