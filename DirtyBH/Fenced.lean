module

public import DirtyBH.AdjustCell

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

variable {dist : I → I → ℕ} {n : ℕ}

omit [DecidableEq I] in
theorem restrict_layout (g : Layout dist J t) {M : I → I → ℝ}
    (hs : ∀ i j, M i j = M j i) (hM : ∀ i j, M i j = J i j ∨ M i j = 0) :
    Layout dist M t where
  self := g.self
  sym := g.sym
  tri := g.tri
  size := g.size
  nn := by
    intro i j
    rcases hM i j with he|he
    · rw [he]; exact g.nn i j
    · rw [he]
  symm := hs
  edge := by
    intro i j hn
    exact g.edge i j (fun he => hn ((hM i j).resolve_right hn |>.trans he))
  diag i := by rcases hM i i with h|h; exact h.trans (g.diag i); exact h
  single i j := by
    rcases hM i j with h|h
    · exact h.le.trans (g.single i j)
    · exact h.le.trans ((g.nn i j).trans (g.single i j))
  charts x := by
    obtain ⟨f,hf,hd,ha⟩ := g.charts x
    refine ⟨f,hf,hd,fun i => ?_⟩
    obtain ⟨u,hu,h⟩ := ha i
    exact ⟨u,hu,fun j hn => h j (fun he => hn ((hM i j).resolve_right hn |>.trans he))⟩
  weight := by
    intro j
    refine le_trans (sum_le_sum ?_) (g.weight j)
    intro i _
    rcases hM i j with he|he
    · rw [he]
    · rw [he]; exact g.nn i j

omit [Fintype I] [DecidableEq α] in
theorem separate_sym (D : α → Finset I) (hs : ∀ i j, J i j = J j i) (i j : I) :
    separate D J i j = separate D J j i := by
  unfold separate
  rw [hs]
  split <;> rename_i h
  · exact (ite_eq_left (fun k => (h k).symm)).symm
  · exact (ite_eq_right (fun he => h fun k => (he k).symm)).symm

def fenced (dist : I → I → ℕ) (D : α → Finset I) (J : I → I → ℝ)
    (v : I → ℝ) (μ t : ℝ) (n : ℕ) :=
  ∀ x y, J x y ≠ separate D J x y → ∀ p, dist y p < n → 10*t ≤ v p-μ

omit [DecidableEq α] in
theorem fenced.shield (h : fenced dist D J v μ t n) (g : Layout dist J t)
    (ht : 0 < t) (hj : ∀ i j, J i j ≤ t) (x : I) {r : ℝ} (hr : -t ≤ r) :
    Shield dist (adjust v x r) μ t J (separate D J) n := by
  refine ⟨g,restrict_layout g (separate_sym D g.symm) ?_,ht,?_,?_⟩
  · intro i j; unfold separate; split <;> simp
  · intro i j
    unfold separate
    split
    · simp [ht.le]
    · rw [sub_zero,abs_of_nonneg (g.nn i j)]
      exact hj _ _
  intro i j he p hp
  rw [adjust_site]
  split <;> linarith only [h i j he p hp,ht,hr]

end DirtyBH.Res
