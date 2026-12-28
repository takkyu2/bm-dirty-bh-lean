module

public import DirtyBH.Geometry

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

variable {u : ℕ}

def Fits (d : I → I → ℕ) (u : ℕ) :=
  ∀ _ : I, ∃ x, ∀ y, d x y < 11*u

omit [DecidableEq I] in
theorem Fits.card (g : Layout d J t) (hf : Fits d u) (hu : 0 < u) :
    Fintype.card I ≤ cap (11*u) := by
  cases isEmpty_or_nonempty I with
  | inl => simp
  | inr h =>
    obtain ⟨x,hx⟩ := hf h.some
    rw [← card_univ]
    exact (card_le_card (show univ ⊆ ball d x (11*u) from
      fun i _ => mem_ball.mpr (hx i))).trans (g.size _ _ (by omega))

omit [DecidableEq I] in
theorem Fits.subset (hx : x ∈ D) (hd : D ⊆ ball d x (11*u)) :
    Fits (sub d D) u := fun _ => ⟨⟨x,hx⟩,fun y => (mem_ball (d := d) (x := x) (y := y.val)).mp (hd y.2)⟩

abbrev Bucket := Fin 256 × Fin 256

def binOf (u : ℕ) (z : ℤ) : Fin 256 :=
  ⟨((z+352*(u:ℤ)).toNat / (3*u)) % 256, Nat.mod_lt _ (by decide)⟩

theorem bin_close (hu : 0 < u) {z w : ℤ} (hz : z.natAbs < 11*(32*u))
    (hw : w.natAbs < 11*(32*u)) (he : binOf u z = binOf u w) :
    (z-w).natAbs < 3*u := by
  have bound (a : ℤ) (ha : a.natAbs < 11*(32*u)) : (a+352*(u:ℤ)).toNat / (3*u) < 256 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have h := congrArg Fin.val he
  dsimp only [binOf] at h
  rw [Nat.mod_eq_of_lt (bound _ hz),Nat.mod_eq_of_lt (bound _ hw)] at h
  have h₁ := Nat.mod_add_div (z+352*(u:ℤ)).toNat (3*u)
  have h₂ := Nat.mod_add_div (w+352*(u:ℤ)).toNat (3*u)
  rw [h] at h₁
  have h₃ := Nat.mod_lt (z+352*(u:ℤ)).toNat (by omega : 0 < 3*u)
  have h₄ := Nat.mod_lt (w+352*(u:ℤ)).toNat (by omega : 0 < 3*u)
  omega

omit [DecidableEq I] in
theorem divide (g : Layout d J t) (hu : 0 < u) (hf : Fits d (32*u)) :
    ∃ s : I → Bucket, ∀ i j, s i = s j → d i j < 3*u := by
  cases isEmpty_or_nonempty I with
  | inl => exact ⟨fun _ => (0,0),fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨x,hx⟩ := hf h.some
    obtain ⟨f,hf,hd,_⟩ := g.charts x
    refine ⟨fun i => (binOf u (f i).1,binOf u (f i).2),fun i j he => ?_⟩
    have hl (k) := max_lt_iff.mp ((hf k).trans_lt (hx k))
    exact (hd i j).trans_lt (max_lt
      (bin_close hu (hl i).1 (hl j).1 (congrArg Prod.fst he))
      (bin_close hu (hl i).2 (hl j).2 (congrArg Prod.snd he)))

end DirtyBH.Barrier
