module

public import DirtyBH.Grounds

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

variable {dist : I → I → ℕ} {n d N : ℕ} {τ K σ : ℝ} {P : Finset I}

variable {g : Layout dist J t} {o : α} {pt : α → I} {A : I → ℝ} {R : ℕ}

theorem Grounds.draw (u : Grounds g D P pt τ n d N)
    (h : Interior W μ t τ) (r : WellScale W t τ d N b c K σ) (o : α) :
    ∃ A, Pattern g D pt o W μ τ b σ n d N A := by
  choose hx S hc hf using u.cells
  let f := fun i => aim W μ t (S i) (g.subgraph (D i)).symm ⟨pt i,hx i⟩ (target o b σ i)
  obtain ⟨A,ha,ho⟩ := u.cut.paste f (W/2)
  refine ⟨A,?_,?_,fun i => ⟨hx i,S i,hc i,ha i⟩⟩
  · intro k
    by_cases hh : ∃ i, k ∈ D i
    · obtain ⟨i,hi⟩ := hh
      have he : A k = f i ⟨k,hi⟩ := ha i ⟨k,hi⟩
      rw [he]
      exact (hc i).safe h (g.subgraph _) (target_range r o i).1 (target_range r o i).2 _
    rw [ho k (not_exists.mp hh),abs_of_nonneg (div_nonneg h.width.le (by norm_num))]
    linarith only [h.small,h.ht,h.weak]
  intro k hk
  by_cases hh : ∃ i, k ∈ D i
  · obtain ⟨i,hi⟩ := hh
    have he : A k = f i ⟨k,hi⟩ := ha i ⟨k,hi⟩
    have hn : (⟨k,hi⟩ : D i) ∉ S i := fun h' => hf i _ h' hk
    rw [he]
    unfold f
    rw [aim,baseV,ite_eq_right hn]
    linarith only [((hc i).base h (g.subgraph _)).2,(target_range r o i).1,
      h.sign,h.weak,h.ht,h.small]
  rw [ho k (not_exists.mp hh)]
  linarith only [h.sign,h.weak,h.ht]

theorem Pattern.stock (w : Pattern g D pt o W μ τ b σ n d N A)
    (h : Interior W μ t τ) (r : WellScale W t τ d N b c K σ) (i : α)
    (hv : ∀ p ∈ D i, |v p-A p| ≤ σ) :
    stocked g v (D i) (pt i) W μ τ d N (target o b σ i) σ := by
  obtain ⟨hx,S,hc,ha⟩ := w.assign i
  refine ⟨hx,S,hc,hc.tune h (g.subgraph _) (target_range r o i).1 (target_range r o i).2
    (by linarith only [r.gap,r.small,r.fine]) ?_⟩
  intro k
  rw [← ha k]
  exact hv _ k.property

end DirtyBH.Res
