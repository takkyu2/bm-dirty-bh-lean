module

public import DirtyBH.Statement

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


abbrev Paint := ℕ → Bool
abbrev Fn := Paint → ℝ
abbrev Ports := Finset ℕ

def edge (a b : ℕ) : Fn := fun c => if c a = c b then 0 else 1

def Local {X : Type*} (s : Ports) (f : Paint → X) : Prop :=
  ∀ c d : Paint, (∀ i ∈ s, c i = d i) → f c = f d

theorem Local.upd {X : Type*} {s : Ports} {f : Paint → X} (h : Local s f)
    {a : ℕ} (ha : a ∉ s) (c : Paint) (u : Bool) : f (Function.update c a u) = f c := by
  apply h
  exact fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ha) ..

theorem Local.subset {X : Type*} {s t : Ports} {f : Paint → X} (h : Local s f)
    (hst : s ⊆ t) : Local t f := fun c d hcd => h c d fun i hi => hcd i (hst hi)

theorem Local.mul {s t : Ports} {f g : Fn} (hf : Local s f) (hg : Local t g) :
    Local (s ∪ t) (f * g) := by
  intro c d h
  exact congrArg₂ (· * ·) (hf c d (fun i hi => h i (mem_union_left _ hi)))
    (hg c d (fun i hi => h i (mem_union_right _ hi)))

theorem edge_symm (a b : ℕ) : edge a b = edge b a := by
  funext c
  simp [edge, eq_comm]

/-- Unit coefficients. The indices in a matching occur exactly once. -/
inductive Match : Ports → Fn → Prop
  | empty : Match ∅ 1
  | join {s : Ports} {f : Fn} {a b : ℕ} (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
      (h : Match s f) : Match (insert a (insert b s)) (edge a b * f)

variable {s t : Ports} {a b : ℕ} {f g : Fn}

theorem Match.loc (hf : Match s f) : Local s f := by
  induction hf with
  | empty => exact fun _ _ _ => rfl
  | @join s f x y _ _ _ _ ih =>
    intro c d h
    have eq : f c = f d := ih c d (fun i hi => h i (by simp [hi]))
    simp only [Pi.mul_apply, edge, h x (by simp), h y (by simp), eq]

theorem Match.nn (hf : Match s f) (c : Paint) : 0 ≤ f c := by
  induction hf with
  | empty => exact zero_le_one
  | join _ _ _ _ ih =>
    exact mul_nonneg (by unfold edge; split <;> norm_num) ih

theorem Match.mul (hf : Match s f) (hg : Match t g) (hd : Disjoint s t) :
    Match (s ∪ t) (f * g) := by
  induction hf with
  | empty => simpa
  | @join s f a b ha hb hab _ ih =>
    rw [disjoint_insert_left, disjoint_insert_left] at hd
    rw [insert_union, insert_union, mul_assoc]
    exact .join (by simp [ha, hd.1]) (by simp [hb, hd.2.1]) hab (ih hd.2.2)

/-- Expose the partner of any chosen port. -/
theorem Match.take (hf : Match s f) (ha : a ∈ s) :
    ∃ b t g, b ≠ a ∧ a ∉ t ∧ b ∉ t ∧ s = insert a (insert b t) ∧
      f = edge a b * g ∧ Match t g := by
  induction hf with
  | empty => simp at ha
  | @join s f x y hx hy hxy h ih =>
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨y, s, f, hxy.symm, hx, hy, rfl, rfl, h⟩
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨x, s, f, hxy, hy, hx, insert_comm .., by rw [edge_symm], h⟩
    obtain ⟨b,t,g,hba,hat,hbt,rfl,rfl,hg⟩ := ih ha
    simp only [mem_insert, not_or] at hx hy
    refine ⟨b, insert x (insert y t), edge x y * g, hba, ?_, ?_, ?_, ?_,
      .join hx.2.2 hy.2.2 hxy hg⟩
    · simp [Ne.symm hx.1, Ne.symm hy.1, hat]
    · simp [Ne.symm hx.2.1, Ne.symm hy.2.1, hbt]
    · ext; simp only [mem_insert]; tauto
    · rw [mul_left_comm]

/-- The finite nonnegative span of pair contractions. -/
inductive Net : Ports → Fn → Prop
  | wire {s : Ports} {f : Fn} (h : Match s f) : Net s f
  | zero (s : Ports) : Net s 0
  | add {s : Ports} {f g : Fn} (hf : Net s f) (hg : Net s g) : Net s (f + g)
  | scale {s : Ports} {f : Fn} {k : ℝ} (hk : 0 ≤ k) (hf : Net s f) : Net s (k • f)

theorem Net.unit : Net ∅ 1 := .wire .empty

theorem Net.const {k : ℝ} (hk : 0 ≤ k) : Net ∅ (fun _ => k) := by
  have he : (fun _ : Paint => k) = k • (1 : Fn) := by ext; simp
  rw [he]
  exact Net.scale hk Net.unit

theorem Net.pair (hab : a ≠ b) : Net {a,b} (edge a b) := by
  simpa using Net.wire (Match.join (s := ∅) (by simp) (by simp) hab Match.empty)

theorem Net.loc (hf : Net s f) : Local s f := by
  induction hf with
  | wire h => exact h.loc
  | zero => exact fun _ _ _ => rfl
  | add _ _ p q => exact fun c d h => congrArg₂ (· + ·) (p c d h) (q c d h)
  | scale _ _ p => exact fun c d h => congrArg (_ * ·) (p c d h)

theorem Net.nn (hf : Net s f) (c : Paint) : 0 ≤ f c := by
  induction hf with
  | wire h => exact h.nn c
  | zero => exact le_rfl
  | add _ _ p q => exact add_nonneg p q
  | scale hk _ p => exact mul_nonneg hk p

theorem Net.mul (hf : Net s f) (hg : Net t g) (hd : Disjoint s t) :
    Net (s ∪ t) (f * g) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero _
  | add _ _ p q => rw [add_mul]; exact .add p q
  | scale hk _ p => rw [smul_mul_assoc]; exact .scale hk p
  | wire h =>
    induction hg with
    | wire h' => exact .wire (h.mul h' hd)
    | zero => rw [mul_zero]; exact .zero _
    | add _ _ p q => rw [mul_add]; exact .add p q
    | scale hk _ p => rw [mul_smul_comm]; exact .scale hk p

theorem Net.sum {α : Type*} (q : Finset α) {h : α → Fn} (hh : ∀ i ∈ q, Net s (h i)) :
    Net s (∑ i ∈ q, h i) := by
  classical
  induction q using Finset.induction_on with
  | empty => simpa using Net.zero s
  | @insert i q hi ih =>
    rw [sum_insert hi]
    exact .add (hh i (by simp)) (ih fun j hj => hh _ (mem_insert_of_mem hj))

end DirtyBH.Wire
