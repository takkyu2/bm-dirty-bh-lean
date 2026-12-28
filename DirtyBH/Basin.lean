module

public import DirtyBH.Links

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {d : I → I → ℕ} {v : I → ℝ} {x y z z' : I} {S : Finset (Tag I)}
  {k : Tag I}

def basin (d : I → I → ℕ) (x : I) (S : Finset (Tag I)) : Finset I := by
  classical
  exact univ.filter (fun z => d x z ≤ 26 ∨ ∃ k ∈ S,
    links (closeTo d x) (touch d) S k ∧ d z k.1 ≤ rad k)

omit [DecidableEq I] in
@[simp]
theorem mem_basin : z ∈ basin d x S ↔ d x z ≤ 26 ∨ ∃ k ∈ S,
    links (closeTo d x) (touch d) S k ∧ d z k.1 ≤ rad k := by
  classical
  simp [basin]

omit [DecidableEq I] in
theorem basin_link (g : Layout d J t) (hz : z ∈ basin d x S) (hk : k ∈ S)
    (h : d z k.1 ≤ rad k + 1) :
    links (closeTo d x) (touch d) S k := by
  rcases mem_basin.mp hz with ha|⟨j,hj,hb,hc⟩
  · exact links.base hk (by unfold closeTo; have := g.tri x z k.1; omega)
  apply links.more hk hj _ hb
  have := g.tri k.1 z j.1
  rw [g.sym k.1 z] at this
  unfold touch
  omega

theorem basin_far (g : Layout d J t) (hv : Cover d J W μ v S)
    (hn : v ∉ longRoute d J W μ) (hxy : 32768 ≤ d x y + 1)
    (hz : z ∈ basin d x S) : 28 ≤ d y z := by
  have h := g.tri x z y
  rw [g.sym z y] at h
  rcases mem_basin.mp hz with ha|⟨k,hk,hl,hk'⟩
  · omega
  by_contra he
  have hh := g.tri x k.1 z
  rw [g.sym k.1 z] at hh
  have := rad_le k
  exact hn ⟨k,chain_mono (hl.chain g hv.test hv.good hk 303 (by omega)) (subset_univ _)⟩

def Safe (d : I → I → ℕ) (x y : I) (S : Finset (Tag I)) (z : I) :=
  26 ≤ d x z ∧ 26 ≤ d y z ∧ ∀ k ∈ S, rad k ≤ d z k.1

theorem safe_edge (g : Layout d J t) (hv : Cover d J W μ v S)
    (hn : v ∉ longRoute d J W μ) (hxy : 32768 ≤ d x y + 1)
    (hz : z ∈ basin d x S) (hz' : z' ∉ basin d x S) (h : d z z' ≤ 1) :
    Safe d x y S z ∧ Safe d x y S z' := by
  have h₁ : 26 < d x z' := lt_of_not_ge fun hh => hz' (mem_basin.mpr (.inl hh))
  have h₂ := basin_far g hv hn hxy hz
  have h₃ := g.tri x z z'
  have h₄ := g.tri y z' z
  rw [g.sym z' z] at h₄
  have h₅ (k) (hk : k ∈ S) : rad k ≤ d z k.1 ∧ rad k ≤ d z' k.1 := by
    have ht := g.tri z z' k.1
    have hu := g.tri z' z k.1
    rw [g.sym z' z] at hu
    by_contra hh
    exact hz' (mem_basin.mpr (.inr ⟨k,hk,basin_link g hz hk (by omega),by omega⟩))
  exact ⟨⟨by omega,by omega,fun k hk => (h₅ k hk).1⟩,
    ⟨by omega,by omega,fun k hk => (h₅ k hk).2⟩⟩

end DirtyBH.Barrier
