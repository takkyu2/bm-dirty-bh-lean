module

public import DirtyBH.Bin
public import DirtyBH.PatchStep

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

variable {u : ℕ} {s : I → Bucket}

/-- The union of all test balls for one cell. -/
def tile (d : I → I → ℕ) (u : ℕ) (s : I → Bucket) (b : Bucket) : Finset I :=
  (univ.filter fun i => s i = b).biUnion (fun i => ball d i (8*u))

theorem inner (x : I) : ball d x (8*u) ⊆ tile d u s (s x) :=
  fun _ hy => mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩,hy⟩

theorem outer (g : Layout d J t) (hs : ∀ i j, s i = s j → d i j < 3*u)
    (x : I) : tile d u s (s x) ⊆ ball d x (11*u) := by
  intro y hy
  obtain ⟨z,hz,hz'⟩ := mem_biUnion.mp hy
  have := g.tri x z y
  have := hs x z (mem_filter.mp hz).2.symm
  have := mem_ball.mp hz'
  exact mem_ball.mpr (by omega)

theorem contained (g : Layout d J t) (hs : ∀ i j, s i = s j → d i j < 3*u)
    (hu : 0 < u) (b : Bucket) : Fits (sub d (tile d u s b)) u := by
  intro i
  obtain ⟨x,hx,_⟩ := mem_biUnion.mp i.2
  have he : s x = b := (mem_filter.mp hx).2
  have hx' := inner (d := d) (u := u) (s := s) x (inside g (by omega) x)
  have hf := outer g hs x
  rw [he] at hx' hf
  exact Fits.subset hx' hf i

theorem tile_patch (g : Layout d J t) (hs : ∀ i j, s i = s j → d i j < 3*u)
    (hu : 0 < u) (hk : cap (11*u) ≤ 2^k) (x : I) :
    Patch d (8*u) (11*u) k (tile d u s (s x)) x where
  holds := inner x
  small := outer g hs x
  size := (card_le_card (outer g hs x)).trans ((g.size _ _ (by omega)).trans hk)

end DirtyBH.Barrier
