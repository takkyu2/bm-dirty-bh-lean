module

public import DirtyBH.Switch

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open Function

def colours (x y : Bool) : Paint := update (fun _ => y) 0 x

theorem Switch.only_one {f g : Fn} (h : Switch {0} f g)
    :
    0 ≤ f (colours true false) ∧ f (colours true false) ≤ g (colours false false) := by
  have b := h.bound {0} (by simp) (colours true false) (by simp [excess,colours])
  refine ⟨h.pos _,?_⟩
  simpa [cost,fee,excess,colours] using b

theorem Switch.two {f g : Fn} (h : Switch {0,1} f g)
    (hf : Local {0,1} f) (hg : Local {0,1} g) :
    |f (colours true false) - f (colours false true)| ≤ g (colours false false) := by
  let d : Ports := {0,1}
  let c := colours true false
  let k := colours false true
  let l := colours false false
  have hc : excess d c = 0 := by norm_num [excess,d,c,colours]
  have hk : excess d k = 0 := by norm_num [excess,d,k,colours]
  have h₁ := h.bound d (Subset.rfl) c hc.ge
  have h₂ := h.bound d (Subset.rfl) k hk.ge
  have tc : f (turn d c) = f k := by
    apply hf; simp [turn,c,k,d,colours]
  have tk : f (turn d k) = f c := by
    apply hf; simp [turn,c,k,d,colours]
  have lc : g (update c 0 false) = g l := by
    apply hg; simp [c,l,colours]
  have lk : g (update k 1 false) = g l := by
    apply hg; simp [k,l,colours]
  have p : c 0 = true := by simp [c,colours]
  have q : c 1 = false := by simp [c,colours]
  have p' : k 0 = false := by simp [k,colours]
  have q' : k 1 = true := by simp [k,colours]
  change f c ≤ cost d d f g c at h₁
  change f k ≤ cost d d f g k at h₂
  simp only [cost, hc, hk, ↓reduceIte, tc, tk, fee, show d \ d = ∅ by ext; simp, sum_empty,add_zero] at h₁ h₂
  unfold d at h₁ h₂
  simp only [sum_insert (by simp : (0 : ℕ) ∉ ({1} : Ports)),sum_singleton,
    p,q,p',q',lc,lk,↓reduceIte,Bool.false_eq_true,zero_add,add_zero] at h₁ h₂
  change |f c - f k| ≤ g l
  rw [abs_le]; constructor <;> linarith

end DirtyBH.Wire
