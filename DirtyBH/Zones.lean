module

public import DirtyBH.SinglePosition

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Block
variable {α : Type} [Fintype α] [DecidableEq α] {D : α → Finset I}
    {s : Finset α} {i j : α} {x y : I} {v X : I → ℝ} {b c q a l z : ℝ}

/-- The part containing the reservoir and a selection of the disjoint cells. -/
def zone (D : α → Finset I) (s : Finset α) : Finset I :=
  univ.filter fun x => ∀ i, x ∈ D i → i ∈ s

def separate (D : α → Finset I) (J : I → I → ℝ) (x y : I) :=
  if ∀ i, x ∈ D i ↔ y ∈ D i then J x y else 0

def splitCells (D : α → Finset I) :=
  ∀ i j x, x ∈ D i → x ∈ D j → i = j

@[simp] theorem mem_zone : x ∈ zone D s ↔ ∀ i, x ∈ D i → i ∈ s := by simp [zone]

theorem splitCells.left (h : splitCells D) (hi : i ∈ s) : D i ⊆ zone D s :=
  fun x hx => mem_zone.mpr fun j hj => (h i j x hx hj) ▸ hi

theorem outside_zone (hi : i ∉ s) (hx : x ∈ D i) (hy : y ∈ zone D s) :
    separate D J x y = 0 ∧ separate D J y x = 0 := by
  exact ⟨ite_eq_right (fun h => hi (mem_zone.mp hy i ((h i).mp hx))),
    ite_eq_right (fun h => hi (mem_zone.mp hy i ((h i).mpr hx)))⟩

omit [DecidableEq α] [Fintype I] in
theorem splitCells.within (h : splitCells D) (hx : x ∈ D i) (hy : y ∈ D i) :
    separate D J x y = J x y :=
  ite_eq_left fun j => ⟨fun hx' => (h i j x hx hx') ▸ hy,fun hy' => (h i j y hy hy') ▸ hx⟩

theorem separate_outer (hx : x ∈ zone D ∅) (hy : y ∈ zone D ∅) :
    separate D J x y = J x y := by
  rw [mem_zone] at hx hy
  simp only [notMem_empty,imp_false] at hx hy
  exact ite_eq_left fun j => iff_of_false (hx j) (hy j)

theorem splitCells.partition (h : splitCells D) (s : Finset α) (i : α) (x : I) :
    x ∈ zone D (insert i s) ↔ x ∈ D i ∨ x ∈ zone D s := by
  constructor
  · intro hx
    by_cases hi : x ∈ D i
    · exact Or.inl hi
    exact Or.inr (mem_zone.mpr (fun j hj =>
      (mem_insert.mp (mem_zone.mp hx _ hj)).resolve_left (fun he => hi (he ▸ hj))))
  · rintro (hh|hh)
    · exact h.left (mem_insert_self _ _) hh
    · exact mem_zone.mpr fun j hj => mem_insert_of_mem (mem_zone.mp hh _ hj)

theorem last_zone (D : α → Finset I) (i : α) (x : I) :
    x ∈ zone D (univ.erase i) ↔ x ∉ D i := by
  rw [mem_zone]
  constructor
  · exact fun h he => (mem_erase.mp (h i he)).1 rfl
  · intro h j hj
    exact mem_erase.mpr ⟨fun he => h (he ▸ hj),mem_univ _⟩

end DirtyBH.Res
