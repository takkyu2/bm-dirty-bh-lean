module

public import DirtyBH.Stable

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open Function
variable {I : Type} [Fintype I] [DecidableEq I] {D : Finset I} {s t : Ports}
  {X Y X' Y' Z : Paint → Twin I} {a b : ℕ}

def same (A : Twin I) : Paint → Twin I := fun _ => A

def Apply (D : Finset I) (A B : Twin I) : Prop :=
  ∀ ⦃s : Ports⦄ ⦃X Y : Paint → Twin I⦄, Stable D s X Y →
    Stable D s (same A * X) (same A * Y + same B * X)

variable {A B C E : Twin I}

theorem Apply.left0 (h : Probe D ∅ (same A)) : Apply D A 0 := by
  intro s X Y p
  rw [show same (0 : Twin I) = 0 from rfl, zero_mul, add_zero]
  simpa using p.left h (disjoint_empty_left _)

theorem Apply.add (h : Apply D A B) (k : Apply D C E) : Apply D (A+C) (B+E) := by
  intro s X Y p
  have he (R S : Twin I) : same (R+S) = same R + same S := rfl
  rw [he,he,add_mul,add_mul,add_mul,add_add_add_comm]
  exact (h p).add (k p)

theorem Apply.scale {r : ℝ} (hr : 0 ≤ r) (h : Apply D A B) : Apply D (r • A) (r • B) := by
  intro s X Y p
  have he (R : Twin I) : same (r • R) = r • same R := rfl
  rw [he,he,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,← smul_add]
  exact .scale hr (h p)

theorem Apply.sum {α : Type*} {F G : α → Twin I} (q : Finset α)
    (h : ∀ i ∈ q, Apply D (F i) (G i)) : Apply D (∑ i ∈ q, F i) (∑ i ∈ q, G i) := by
  classical
  induction q using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    intro s X Y p
    rw [show same (0 : Twin I) = 0 from rfl]
    simpa using Stable.zero D s
  | @insert i q hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact Apply.add (h i (by simp)) (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem Apply.make (A B : Twin I)
    (hh : ∀ {s t : Ports} {X Y Z : Paint → Twin I}, Stable D s X Y → Probe D t Z →
      Disjoint t s → Bound (t ∪ s) (evalTr Z (same A * X)) (evalTr Z (same A * Y + same B * X))) :
    Apply D A B := by
  intro s X Y h
  refine ⟨fun c d e => ?_,fun c d e => ?_,fun hz hd => hh h hz hd⟩
  · exact congrArg (A * ·) (h.loc c d e)
  · simp only [Pi.add_apply,Pi.mul_apply,h.loc c d e,h.loc' c d e,same]

theorem Apply.internal (U : Bool → Bool → Twin I)
    (h : ∀ a b : ℕ, a ≠ b → Probe D {a,b} (fun c =>
      U (c a) (c b))) :
    Apply D (U true false + U false true) 0 := by
  apply Apply.make
  intro s t X Y Z p hz hd
  obtain ⟨a,ha⟩ := fresh (t ∪ s)
  obtain ⟨b,hb⟩ := fresh (insert a (t ∪ s))
  simp only [mem_insert,not_or] at hb
  have hab := Ne.symm hb.1
  have hh := p.test (hz.mul (h a b hab) (by simp only [mem_union,not_or] at ha hb; simp [ha,hb]))
    (by simp only [mem_union,not_or] at ha hb; simp [hd,ha,hb])
  rw [show t ∪ {a,b} ∪ s = insert a (insert b (t ∪ s)) by ext; simp] at hh
  have hc := hh.close ha hb.2 hab
  simp only [mem_union,not_or] at ha hb
  convert hc using 1 <;> funext c <;>
    simp [sew,evalTr,same,hz.loc.upd ha.1,hz.loc.upd hb.2.1,p.loc.upd ha.2,
      p.loc.upd hb.2.2,p.loc'.upd ha.2,p.loc'.upd hb.2.2,hab,mul_assoc,add_mul,mul_add]

theorem Apply.boundary (U : Bool → Twin I)
    (h : ∀ a : ℕ, Probe D {a} (fun c => U (c a))) (u : Bool) :
    Apply D (U u) (if u then 0 else U true) := by
  apply Apply.make
  intro s t X Y Z p hz hd
  obtain ⟨a,ha⟩ := fresh (t ∪ s)
  have hh := p.test (hz.mul (h a) (by simp only [mem_union,not_or] at ha; simp [ha]))
    (by simp only [mem_union,not_or] at ha; simp [hd,ha])
  rw [show t ∪ {a} ∪ s = insert a (t ∪ s) by ext; simp] at hh
  have hc := hh.pin ha u
  simp only [mem_union,not_or] at ha
  convert hc using 1
  · funext c; simp [fixed,evalTr,same,hz.loc.upd ha.1,p.loc.upd ha.2,mul_assoc]
  · funext c; cases u <;>
      simp [marked,evalTr,same,hz.loc.upd ha.1,p.loc.upd ha.2,p.loc'.upd ha.2,mul_assoc,mul_add]

end DirtyBH.Wire
