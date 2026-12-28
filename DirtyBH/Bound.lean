module

public import DirtyBH.Sew
public import DirtyBH.Switch


@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open Function

def fixed (a : ℕ) (u : Bool) (f : Fn) : Fn := fun c => f (update c a u)
def marked (a : ℕ) (u : Bool) (f g : Fn) : Fn :=
  fun c => g (update c a u) + if u then 0 else f (update c a true)

/-- Unmarked and once-marked amplitudes. Boundary legs are pinned after
any internal contractions. Limits enter when summing the heat series. -/
inductive Bound : Ports → Fn → Fn → Prop
  | pure {s f} (h : Net s f) : Bound s f 0
  | add {s f g f' g'} (h : Bound s f g) (h' : Bound s f' g') : Bound s (f+f') (g+g')
  | scale {s f g} {k : ℝ} (hk : 0 ≤ k) (h : Bound s f g) : Bound s (k • f) (k • g)
  | pin {s f g a} (h : Bound (insert a s) f g) (ha : a ∉ s) (u : Bool) :
      Bound s (fixed a u f) (marked a u f g)
  | limit {s f g} {F G : ℕ → Fn} (h : ∀ i, Bound s (F i) (G i))
      (hf : ∀ c, Tendsto (fun i => F i c) atTop (𝓝 (f c)))
      (hg : ∀ c, Tendsto (fun i => G i c) atTop (𝓝 (g c))) : Bound s f g

variable {s t : Ports} {a b : ℕ} {f g : Fn}

theorem Bound.switch (h : Bound s f g) : Switch s f g := by
  induction h with
  | pure h => exact h.switch
  | add _ _ p q => exact p.add q
  | scale hk _ p => exact .scale hk p
  | pin _ ha u p => exact p.pin ha u
  | limit _ hf hg p => exact .limit p hf hg

theorem Bound.sew_bound (h : Bound s f g) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    Bound ((s.erase a).erase b) (sew a b f) (sew a b g) := by
  induction h with
  | pure h =>
    rw [show sew a b 0 = 0 by ext; simp [sew]]
    exact .pure (h.sew_net ha hb hab)
  | add _ _ p q =>
    have e (f g : Fn) : sew a b (f+g) = sew a b f + sew a b g := by ext; simp [sew]; ring
    rw [e,e]
    exact (p ha hb).add (q ha hb)
  | scale hk _ p =>
    have e (f : Fn) (k : ℝ) : sew a b (k • f) = k • sew a b f := by ext; simp [sew,mul_add]
    rw [e,e]
    exact .scale hk (p ha hb)
  | @pin s f g x _ hx u p =>
    have hxa := (ne_of_mem_of_not_mem ha hx).symm
    have hxb := (ne_of_mem_of_not_mem hb hx).symm
    have hh := p (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    rw [erase_insert_of_ne hxa,erase_insert_of_ne hxb] at hh
    convert hh.pin (by simp [hx]) u using 1
    · ext c
      simp only [fixed,sew,update_comm (Ne.symm hxb),update_comm (Ne.symm hxa)]
    · ext c
      simp only [marked,sew,update_comm (Ne.symm hxb),update_comm (Ne.symm hxa)]
      cases u <;> simp; ring
  | @limit s f g F G _ hf hg p =>
    exact .limit (fun n => p n ha hb)
      (fun c => (hf _).add (hf _)) (fun c => (hg _).add (hg _))

theorem Bound.close (h : Bound (insert a (insert b s)) f g) (ha : a ∉ s) (hb : b ∉ s)
    (hab : a ≠ b) : Bound s (sew a b f) (sew a b g) := by
  have H := h.sew_bound (a := a) (b := b) (by simp) (by simp) hab
  simpa [ha,hb,hab] using H

end DirtyBH.Wire
