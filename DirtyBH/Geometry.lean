module

public import DirtyBH.Edge
public import DirtyBH.Disjoint

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Scale

open HC Wire ProbabilityTheory
variable {I : Type} [Fintype I] [DecidableEq I]
  {d : I → I → ℕ} {J : I → I → ℝ} {t W μ β a b : ℝ} {l : ℕ}

def ball (d : I → I → ℕ) (x : I) (l : ℕ) := univ.filter fun y => d x y < l

omit [DecidableEq I] in
@[simp] theorem mem_ball {x y : I} : y ∈ ball d x l ↔ d x y < l := by simp [ball]

def cap (l : ℕ) := 4 * l ^ 2
def cost (t : ℝ) (l : ℕ) := 4 * t * cap l

def sub {α : Type} (f : I → I → α) (D : Finset I) (x y : D) := f x y

/-- An unwrapped coordinate system based at any chosen origin.
Distance on the graph may contract across periodic seams. -/
def Charts (d : I → I → ℕ) (J : I → I → ℝ) :=
  ∀ x, ∃ f : I → ℤ × ℤ,
    (∀ i, max (f i).1.natAbs (f i).2.natAbs = d x i) ∧
    (∀ i j, d i j ≤ max ((f i).1-(f j).1).natAbs ((f i).2-(f j).2).natAbs) ∧
    ∀ i, ∃ u : I → ℤ × ℤ, Function.Injective u ∧
      ∀ j, J i j ≠ 0 → (u j).1.natAbs + (u j).2.natAbs = 1 ∧
        (f j).1.natAbs ≤ ((f i).1+(u j).1).natAbs ∧
        (f j).2.natAbs ≤ ((f i).2+(u j).2).natAbs

/-- Only input geometry and the edge weights occur here. -/
structure Layout (d : I → I → ℕ) (J : I → I → ℝ) (t : ℝ) : Prop where
  self : ∀ i, d i i = 0
  sym : ∀ i j, d i j = d j i
  tri : ∀ i j k, d i k ≤ d i j + d j k
  size : ∀ i l, 0 < l → (ball d i l).card ≤ cap l
  nn : ∀ i j, 0 ≤ J i j
  symm : ∀ i j, J i j = J j i
  edge : ∀ i j, J i j ≠ 0 → d i j ≤ 1
  diag : ∀ i, J i i = 0
  single : ∀ i j, J i j ≤ t
  charts : Charts d J
  weight : ∀ j, ∑ i, J i j ≤ 4*t

omit [DecidableEq I] in
theorem Layout.subgraph (g : Layout d J t) (D : Finset I) :
    Layout (sub d D) (sub J D) t where
  self i := g.self i
  sym i j := g.sym i j
  tri i j k := g.tri i j k
  size i l h := by
    refine le_trans ?_ (g.size i l h)
    exact card_le_card_of_injOn Subtype.val (fun x hs => mem_ball.mpr
      ((mem_ball (d := sub d D) (x := i) (y := x) (l := l)).mp hs))
      Subtype.val_injective.injOn
  nn i j := g.nn i j
  symm i j := g.symm i j
  edge i j := g.edge i j
  diag i := g.diag i
  single i j := g.single i j
  charts x := by
    obtain ⟨f,hf,hd,ha⟩ := g.charts x
    refine ⟨fun i => f i,fun i => hf i,fun i j => hd i j,fun i => ?_⟩
    obtain ⟨u,hu,h⟩ := ha i
    exact ⟨fun j => u j,hu.comp Subtype.val_injective,fun j => h j⟩
  weight j := by
    refine le_trans ?_ (g.weight j)
    change ∑ i ∈ D.attach, J i.val j ≤ _
    rw [sum_attach D (fun i => J i j)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ D) fun i _ _ => g.nn i j

theorem cost_pos (ht : 0 < t) (hl : 0 < l) : 0 < cost t l := by
  unfold cost cap
  positivity

omit [DecidableEq I] in
theorem inside (g : Layout d J t) (hl : 0 < l) (x : I) : x ∈ ball d x l := by
  simpa only [mem_ball,g.self] using hl

omit [DecidableEq I] in
theorem size (g : Layout d J t) (hl : 0 < l) (x : I) :
    Fintype.card (ball d x l) ≤ cap l := by
  simpa only [Fintype.card_coe] using g.size x l hl

def tight (d : I → I → ℕ) (J : I → I → ℝ) (t μ β : ℝ) (l : ℕ) (a : ℝ) (v : I → ℝ) :=
  ∀ x y, l ≤ d x y + 1 → cost t l * susc (ham v μ J) β x y ≤ a

def near (d : I → I → ℕ) (J : I → I → ℝ) (t μ β : ℝ) (l : ℕ) (a : ℝ) (v : I → ℝ) (x : I) :=
  let D := ball d x l
  tight (sub d D) (sub J D) t μ β l a (draw D v)

variable {v : I → ℝ} {x y : I}

theorem border (g : Layout d J t) (hl : 0 < l)
    (h : near d J t μ β l a v x) (hb : 0 ≤ β)
    {i j : I} (hi : i ∉ ball d x l) (hj : j ∈ ball d x l) (he : J i j ≠ 0) :
    d x i ≤ l ∧ cost t l * susc (ham v μ (restrictJ (ball d x l) J)) β x j ≤ a := by
  have hd := g.tri x j i
  have hu := g.edge j i (by rwa [g.symm])
  have hx := inside g hl x
  rw [mem_ball] at hi
  have hj' := mem_ball.mp hj
  refine ⟨by omega,?_⟩
  let D := ball d x l
  have hD : ∀ k, k ∈ D ↔ k ∈ Set.range (Subtype.val : D → I) :=
    fun k => ⟨fun hk => ⟨⟨k,hk⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.2⟩
  let p : D := ⟨x,hx⟩
  let q : D := ⟨j,hj⟩
  have hpq : l ≤ sub d D p q + 1 := by change l ≤ d x j + 1; omega
  have heq := (Block.embedding v μ J Subtype.val_injective hD hb p q).2
  exact (congrArg (cost t l * ·) heq).le.trans (h p q hpq)

theorem cross_sum (g : Layout d J t) (hl : 0 < l) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (F : I → I → ℝ)
    (hF : ∀ i j, i ∉ ball d x l → j ∈ ball d x l → J i j ≠ 0 →
      F i j ≤ (a / cost t l) * b) :
    (∑ i, ∑ j, if i ∉ ball d x l ∧ j ∈ ball d x l then
      J i j * F i j else 0) ≤ a * b := by
  let c := a / cost t l * b
  have hp := cost_pos ht hl
  have h0 : 0 ≤ c := mul_nonneg (div_nonneg ha hp.le) hb
  rw [sum_comm]
  refine le_trans (b := ∑ j, if j ∈ ball d x l then (4*t)*c else 0) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ ball d x l
    · rw [ite_eq_left hj]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (g.weight j) h0)
      rw [Finset.sum_mul]
      refine sum_le_sum fun i _ => ?_
      split
      · next h =>
        by_cases he : J i j = 0
        · simp [he]
        · exact mul_le_mul_of_nonneg_left (hF i j h.1 h.2 he) (g.nn i j)
      · exact mul_nonneg (g.nn _ _) h0
    · simp [hj]
  · rw [← sum_filter,show univ.filter (fun j => j ∈ ball d x l) = ball d x l by ext; simp,sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (g.size x l hl))
      (mul_nonneg (by positivity) h0)) (le_of_eq ?_)
    unfold c
    have h : (cap l:ℝ) * (4*t) = cost t l := mul_comm _ _
    rw [← mul_assoc,h,← mul_assoc,mul_div_cancel₀ _ hp.ne']

end DirtyBH.Scale
