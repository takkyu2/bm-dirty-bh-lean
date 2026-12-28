module

public import DirtyBH.Wire

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open Function

variable {s t : Ports} {a b : ℕ} {f g : Fn}

/-- Join two open ends and sum the two compatible colourings. -/
def sew (a b : ℕ) (f : Fn) : Fn := fun c =>
  f (update (update c a true) b false) + f (update (update c a false) b true)

theorem Match.sew_net (h : Match s f) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    Net ((s.erase a).erase b) (sew a b f) := by
  obtain ⟨x,t,g,hxa,hat,hxt,rfl,rfl,hg⟩ := h.take ha
  by_cases hxb : x = b
  · subst x
    have he : sew a b (edge a b * g) = g + g := by
      ext c
      simp [sew, edge, hab, hg.loc.upd hxt, hg.loc.upd hat]
    rw [he]
    simpa [hab, hat, hxt] using Net.add (Net.wire hg) (Net.wire hg)
  have hbt : b ∈ t := by simpa [Ne.symm hab, Ne.symm hxb] using hb
  obtain ⟨y,u,k,hyb,hbu,hyu,rfl,rfl,hk⟩ := hg.take hbt
  simp only [mem_insert, not_or] at hat hxt
  have he : sew a b (edge a x * (edge b y * k)) = edge x y * k := by
    ext c
    simp only [sew, Pi.mul_apply, edge, hk.loc.upd hbu, hk.loc.upd hat.2.2,
      update_self, update_of_ne hxb, update_of_ne hxa, update_of_ne hyb,
      update_of_ne (Ne.symm hat.2.1), update_of_ne hab]
    cases c x <;> cases c y <;> simp
  have hes : ((insert a (insert x (insert b (insert y u)))).erase a).erase b =
      insert x (insert y u) := by
    ext z
    simp only [mem_erase, mem_insert]
    grind
  rw [he, hes]
  exact .wire (.join hxt.2.2 hyu hxt.2.1 hk)

theorem Net.sew_net (h : Net s f) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    Net ((s.erase a).erase b) (sew a b f) := by
  induction h with
  | wire h => exact h.sew_net ha hb hab
  | zero =>
    have h : sew a b 0 = 0 := by ext; simp [sew]
    rw [h]; exact .zero _
  | @add f g _ _ p q =>
    have h : sew a b (f+g) = sew a b f + sew a b g := by ext; simp [sew]; ring
    rw [h]; exact .add p q
  | @scale f k hk _ p =>
    have h : sew a b (k • f) = k • sew a b f := by ext; simp [sew, mul_add]
    rw [h]; exact .scale hk p

theorem Net.close (h : Net (insert a (insert b s)) f)
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) : Net s (sew a b f) := by
  have H := h.sew_net (a := a) (b := b) (by simp) (by simp) hab
  simpa [ha,hb,hab] using H

theorem Net.close_pair (h : Net (insert a (insert b s)) f)
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) (g : Fn)
    (he : ∀ c, g c = f (update (update c a true) b false) +
      f (update (update c a false) b true)) : Net s g := by
  rw [show g = sew a b f from funext he]
  exact h.close ha hb hab

theorem fresh (s : Ports) : ∃ x : ℕ, x ∉ s :=
  ⟨s.sup id + 1, fun h => by
    have hh : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) h
    omega⟩

end DirtyBH.Wire
