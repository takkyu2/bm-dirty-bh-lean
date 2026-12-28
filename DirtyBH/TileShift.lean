module

public import DirtyBH.DrawCells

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

def tileShift (W σ : ℝ) (P : Finset I) {R : ℕ} (k : P → Fin (R+1)) :=
  fun i => if h : i ∈ P then -2*W + ((k ⟨i,h⟩).val:ℝ)*σ else 0

omit [Fintype I] in
theorem tile_exists (P : Finset I) (hσ : 0 < σ) (hR : 4*W ≤ R*σ)
    (hv : ∀ i, |v i| ≤ W) (ha : ∀ i, |A i| ≤ W) :
    ∃ k : P → Fin (R+1), ∀ i ∈ P, |(v+tileShift W σ P k) i-A i| ≤ σ := by
  have hh (i : P) : 0 ≤ A i.val-v i.val+2*W ∧ A i.val-v i.val+2*W ≤ R*σ := by
    constructor <;> linarith only [hR,(abs_le.mp (ha i.val)).1,(abs_le.mp (ha i.val)).2,
      (abs_le.mp (hv i.val)).1,(abs_le.mp (hv i.val)).2]
  choose k hk hu using fun i : P => mesh_below hσ (hh i).1 (hh i).2
  refine ⟨k,fun i hi => ?_⟩
  rw [Pi.add_apply,tileShift,dite_eq_left hi,abs_le]
  have he := hk ⟨i,hi⟩
  have hf := hu ⟨i,hi⟩
  dsimp only at he hf
  constructor <;> linarith only [he,hf,hσ]

def backgroundShift (D : α → Finset I) (b : ℝ) (j : Fin (Fintype.card I+1)) :=
  fun i => if i ∈ zone D ∅ then 2*(j.val:ℝ)*(64*b) else 0

theorem background_range (D : α → Finset I) (hb : 0 < b)
    (j : Fin (Fintype.card I+1)) (i : I) :
    backgroundShift D b j i ∈ Set.Icc (0:ℝ) (128*Fintype.card I*b) := by
  unfold backgroundShift
  have hj : (j.val:ℝ) ≤ Fintype.card I := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  split
  · exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right hj hb.le]⟩
  exact ⟨le_rfl,by positivity⟩

theorem background_gap (g : Layout dist J t) (D : α → Finset I) (v : I → ℝ) (μ : ℝ)
    (hb : 0 < b) :
    ∃ (j : Fin (Fintype.card I+1)) (q : ℝ),
      reservoir (slab (v+backgroundShift D b j) μ (separate D J) (zone D ∅)) q b := by
  let U := zone D ∅
  let w := fun i : U => v i.val
  have gl := g.subgraph U
  obtain ⟨k,hk⟩ := grid_gap w μ gl.nn gl.symm (64*b)
  obtain ⟨B,i,hi,hc⟩ := isolated gl.nn gl.symm (by positivity) hk
  have hs : Fintype.card U ≤ Fintype.card I := Fintype.card_le_of_injective
    (fun x : U => x.val) Subtype.val_injective
  let j : Fin (Fintype.card I+1) := ⟨k.val,lt_of_lt_of_le k.isLt (Nat.succ_le_succ hs)⟩
  have he : Scale.sub (separate D J) U = Scale.sub J U := by
    funext x y
    exact separate_outer x.property y.property
  have hv : (fun i : U => (v+backgroundShift D b j) i.val) =
      w + (fun _ => 2*(k.val:ℝ)*(64*b)) := by
    funext x
    rw [Pi.add_apply,backgroundShift,ite_eq_left x.property]
    rfl
  refine ⟨j,B.q i,?_⟩
  change reservoir (slab _ _ _ U) _ _
  rw [slab,hv,he]
  exact ⟨B,⟨⟨i,rfl,hi,hc⟩⟩⟩

end DirtyBH.Res
