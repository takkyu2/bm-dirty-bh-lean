module

public import DirtyBH.Zones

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

variable {P Q : Finset I} {O : Type} {p : O → I}

omit [Fintype I] [DecidableEq I] in
theorem cover_chart (hp : Function.Injective p) (hd : ∀ i, i ∈ P → i ∉ Q)
    (hu : ∀ i, i ∈ Set.range p ↔ i ∈ P ∨ i ∈ Q) :
    ∃ e : P ⊕ Q ≃ O, (∀ i, p (L e i) = i.val) ∧ (∀ j, p (R e j) = j.val) := by
  let f := Sum.elim (fun i : P => i.val) (fun j : Q => j.val)
  have hs : ∀ z : P ⊕ Q, ∃ k, p k = f z := by
    rintro (i|j)
    · exact (hu i).mpr (.inl i.property)
    · exact (hu j).mpr (.inr j.property)
  choose g hg using hs
  have hi : Function.Injective g := by
    intro x y he
    have hx : f x = f y := (hg x).symm.trans ((congrArg p he).trans (hg y))
    rcases x with i|j <;> rcases y with k|l
    · exact congrArg Sum.inl (Subtype.ext hx)
    · exact (hd i i.property ((show i.val = l.val from hx).symm ▸ l.property)).elim
    · exact (hd k k.property ((show j.val = k.val from hx) ▸ j.property)).elim
    · exact congrArg Sum.inr (Subtype.ext hx)
  have ho : Function.Surjective g := by
    intro y
    rcases (hu (p y)).mp ⟨_,rfl⟩ with h|h
    · exact ⟨.inl ⟨_,h⟩,hp (hg _)⟩
    · exact ⟨.inr ⟨_,h⟩,hp (hg _)⟩
  exact ⟨Equiv.ofBijective g ⟨hi,ho⟩,fun _ => hg _,fun _ => hg _⟩

def slab (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (P : Finset I) :=
  ham (fun i : P => v i.val) μ (Scale.sub J P)

variable [Fintype O] [DecidableEq O]

theorem splitCells.divide (h : splitCells D) (hi : i ∉ s)
    (hp : Function.Injective p) (hu : ∀ k, k ∈ Set.range p ↔ k ∈ D i ∨ k ∈ zone D s)
    (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) :
    ∃ e : (D i) ⊕ (zone D s) ≃ O, (∀ k, p (L e k) = k.val) ∧ (∀ k, p (R e k) = k.val) ∧
      decomposed e (ham (v ∘ p) μ (pull (separate D J) p))
        (slab v μ J (D i)) (slab v μ (separate D J) (zone D s)) := by
  obtain ⟨e,he,hf⟩ := cover_chart hp
    (fun k hk hm => hi (mem_zone.mp hm i hk)) hu
  have ha : apart e (pull (separate D J) p) := by
    intro k m
    simp only [pull,he,hf]
    exact outside_zone hi k.property m.property
  have hl : pull (pull (separate D J) p) (L e) = Scale.sub J (D i) := by
    funext k m
    simp only [pull,he]
    exact h.within k.property m.property
  have hr : pull (pull (separate D J) p) (R e) = Scale.sub (separate D J) (zone D s) := by
    funext k m; simp only [pull,hf,Scale.sub]
  have hvl : (v ∘ p) ∘ L e = fun k : D i => v k.val := by funext k; simp [he]
  have hvr : (v ∘ p) ∘ R e = fun k : zone D s => v k.val := by funext k; simp [hf]
  refine ⟨e,he,hf,?_⟩
  have hh := ha.ham_split (v ∘ p) μ
  rwa [hl,hr,hvl,hvr] at hh

end DirtyBH.Res
