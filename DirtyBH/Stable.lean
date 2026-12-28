module

public import DirtyBH.Bound
public import DirtyBH.Tensor

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open Function

variable {I : Type} [Fintype I] [DecidableEq I] {D : Finset I} {s t : Ports}
  {X Y X' Y' Z : Paint → Twin I} {a b : ℕ}

def evalTr (Z X : Paint → Twin I) : Fn := fun c => trace (Z c * X c)

/-- Left multiplication may add one marked term to Y. Test against every
product probe on the other side of the trace. -/
structure Stable (D : Finset I) (s : Ports) (X Y : Paint → Twin I) : Prop where
  loc : Local s X
  loc' : Local s Y
  test : ∀ {t : Ports} {Z : Paint → Twin I}, Probe D t Z → Disjoint t s →
    Bound (t ∪ s) (evalTr Z X) (evalTr Z Y)

theorem Stable.zero (D : Finset I) (s : Ports) : Stable D s 0 0 := by
  refine ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun {t Z} _ _ => ?_⟩
  rw [show evalTr Z 0 = 0 by ext; simp [evalTr]]
  exact .pure (.zero _)

theorem Stable.one (D : Finset I) : Stable D ∅ 1 0 := by
  refine ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun {t Z} hz _ => ?_⟩
  rw [show evalTr Z 0 = 0 by ext; simp [evalTr],union_empty]
  rw [show evalTr Z 1 = (fun c => trace (Z c)) by ext; simp [evalTr]]
  exact .pure hz.trace

theorem Stable.out (h : Stable D s X Y) :
    Bound s (fun c => trace (X c)) (fun c => trace (Y c)) := by
  have hh := h.test (Probe.one _) (disjoint_empty_left _)
  unfold evalTr at hh
  simpa using hh

theorem Stable.add (h : Stable D s X Y) (h' : Stable D s X' Y') :
    Stable D s (X+X') (Y+Y') := by
  refine ⟨fun c d e => congrArg₂ (· + ·) (h.loc c d e) (h'.loc c d e),
    fun c d e => congrArg₂ (· + ·) (h.loc' c d e) (h'.loc' c d e),
    fun {t Z} hz hd => ?_⟩
  have eq (U V : Paint → Twin I) : evalTr Z (U+V) = evalTr Z U + evalTr Z V := by
    ext; simp [evalTr,mul_add]
  rw [eq,eq]; exact (h.test hz hd).add (h'.test hz hd)

theorem Stable.scale {k : ℝ} (hk : 0 ≤ k) (h : Stable D s X Y) :
    Stable D s (k • X) (k • Y) := by
  refine ⟨fun c d e => congrArg (k • ·) (h.loc c d e),
    fun c d e => congrArg (k • ·) (h.loc' c d e),fun {t Z} hz hd => ?_⟩
  have eq (U : Paint → Twin I) : evalTr Z (k • U) = k • evalTr Z U := by
    ext; simp [evalTr]
  rw [eq,eq]; exact .scale hk (h.test hz hd)

theorem Stable.left (h : Stable D s X Y) (hz : Probe D t Z) (hd : Disjoint t s) :
    Stable D (t ∪ s) (Z*X) (Z*Y) := by
  have l {U : Paint → Twin I} (hu : Local s U) : Local (t ∪ s) (Z*U) :=
    fun c d e => congrArg₂ (· * ·) (hz.loc c d (fun i hi => e i (mem_union_left _ hi)))
      (hu c d (fun i hi => e i (mem_union_right _ hi)))
  refine ⟨l h.loc,l h.loc',fun {q P} hp hh => ?_⟩
  rw [disjoint_union_right] at hh
  have H := h.test (hp.mul hz hh.1) (disjoint_union_left.mpr ⟨hh.2,hd⟩)
  unfold evalTr at H ⊢
  simpa only [union_assoc,Pi.mul_apply,mul_assoc] using H

theorem Stable.sum {α : Type*} {F G : α → Paint → Twin I} (q : Finset α)
    (h : ∀ i ∈ q, Stable D s (F i) (G i)) : Stable D s (∑ i ∈ q, F i) (∑ i ∈ q, G i) := by
  classical
  induction q using Finset.induction_on with
  | empty => simpa using Stable.zero D s
  | @insert i q hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

end DirtyBH.Wire
