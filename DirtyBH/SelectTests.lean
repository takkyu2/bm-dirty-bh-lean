module

public import DirtyBH.LocalTest

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {α : Type} [Fintype α] [DecidableEq α]

def Separate (scope : α → Finset I) (S : Finset α) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (scope i) (scope j)

omit [Fintype I] [DecidableEq I] [DecidableEq α] in
theorem select_many (R : α → Prop) (scope : α → Finset I)
    {S : Finset α} (hs : Separate scope S) (hr : ∀ i ∈ S, R i) :
    ∃ T : Finset α, S ⊆ T ∧ Separate scope T ∧ (∀ i ∈ T, R i) ∧
      ∀ i, R i → i ∈ T ∨ ∃ j ∈ T, ¬Disjoint (scope i) (scope j) := by
  classical
  let P := fun T => S ⊆ T ∧ Separate scope T ∧ (∀ i ∈ T, R i)
  obtain ⟨T,hT,hm⟩ := exists_max_image (univ.filter P) Finset.card
    ⟨S,mem_filter.mpr ⟨mem_univ _,Finset.Subset.refl _,hs,hr⟩⟩
  obtain ⟨hs',ht,ht'⟩ := (mem_filter.mp hT).2
  refine ⟨T,hs',ht,ht',fun i hi => ?_⟩
  by_contra! hn
  have h : P (insert i T) := by
    refine ⟨hs'.trans (subset_insert _ _),?_,?_⟩
    · intro a ha b hb he
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · exact (he rfl).elim
      · exact hn.2 b hb'
      · exact (hn.2 a ha').symm
      · exact ht a ha' b hb' he
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hi
      · exact ht' j hj
  have hz := hm _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [card_insert_of_notMem hn.1] at hz
  omega

variable {d : I → I → ℕ} {v : I → ℝ}

structure Cover (d : I → I → ℕ) (J : I → I → ℝ) (W μ : ℝ) (v : I → ℝ)
    (S : Finset (Tag I)) : Prop where
  good : Separate (scope d) S
  test : ∀ i ∈ S, v ∈ hit d J W μ i
  catches : ∀ i, v ∈ hit d J W μ i → ∃ j ∈ S,
    (i.2 = true → j.2 = true) ∧ ¬Disjoint (scope d i) (scope d j)

omit [DecidableEq I] in
theorem scope_self (g : Layout d J t) (i : Tag I) : i.1 ∈ scope d i :=
  inside g (by split <;> decide) _

theorem cover_exists (g : Layout d J t) (W μ : ℝ) (v : I → ℝ) :
    ∃ S, Cover d J W μ v S := by
  let R := fun i => v ∈ hit d J W μ i
  obtain ⟨T,_,hT,ht,ht'⟩ := select_many (fun i => R i ∧ i.2 = true)
    (scope d) (S := ∅) (by simp [Separate]) (by simp)
  obtain ⟨S,hS,hs,hn,hm⟩ := select_many R (scope d) hT fun i hi => (ht i hi).1
  refine ⟨S,hs,hn,fun i hi => ?_⟩
  have he : ¬Disjoint (scope d i) (scope d i) :=
    not_disjoint_iff.mpr ⟨i.1,scope_self g i,scope_self g i⟩
  by_cases h : i.2 = true
  · rcases ht' i ⟨hi,h⟩ with hy|⟨j,hj,hij⟩
    · exact ⟨i,hS hy,id,he⟩
    · exact ⟨j,hS hj,fun _ => (ht j hj).2,hij⟩
  · rcases hm i hi with hy|⟨j,hj,hij⟩
    · exact ⟨i,hy,id,he⟩
    · exact ⟨j,hj,fun hh => (h hh).elim,hij⟩

end DirtyBH.Barrier
