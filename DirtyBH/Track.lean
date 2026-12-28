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

open ProbabilityTheory
variable {A B : Set (I → ℝ)} {D E : Finset I}

def Reads (D : Finset I) (A : Set (I → ℝ)) :=
  ∀ v w, (∀ i ∈ D, v i = w i) → (v ∈ A ↔ w ∈ A)

def pad (D : Finset I) (v : D → ℝ) (x : I) := if h : x ∈ D then v ⟨x,h⟩ else 0

omit [Fintype I] in
theorem pad_meas (D : Finset I) : Measurable (pad D) := by
  refine Measurable.of_eval fun x => ?_
  by_cases h : x ∈ D
  · simpa only [pad,dite_eq_left h] using measurable_pi_apply (⟨x,h⟩ : D) (X := fun _ => ℝ)
  · simp only [pad,dite_eq_right h]; exact measurable_const

omit [Fintype I] in
theorem Reads.factor (ha : Reads D A) : A = draw D ⁻¹' (pad D ⁻¹' A) := by
  ext v
  exact ha _ _ fun i hi => by simp [pad,draw,hi]

theorem joint (hW : 0 < W) (ha : Reads D A) (hb : Reads E B)
    (hm : MeasurableSet A) (hn : MeasurableSet B) (hd : Disjoint D E) :
    (iid I W).real (A ∩ B) = (iid I W).real A * (iid I W).real B := by
  have h : IndepFun (draw D) (draw E) (iid I W) :=
    (independent hW).indepFun_finset D E hd (fun i => measurable_pi_apply i)
  rw [ha.factor,hb.factor]
  simp only [measureReal_def,h.measure_inter_preimage_eq_mul _ _
    (hm.preimage (pad_meas D)) (hn.preimage (pad_meas E)), ENNReal.toReal_mul]

variable {α : Type} [Fintype α] [DecidableEq α]
  {hit : α → Set (I → ℝ)} {scope : α → Finset I} {adj : α → α → Prop}
  {v : I → ℝ} {n : ℕ} {i : α} {S T : Finset α}

/-- A sequence of tests with disjoint samples. At each step every test
using any coordinate already read is excluded. -/
def chain (hit : α → Set (I → ℝ)) (scope : α → Finset I) (adj : α → α → Prop)
    (v : I → ℝ) : ℕ → Finset α → α → Prop
  | 0,S,i => i ∈ S ∧ v ∈ hit i
  | n+1,S,i => i ∈ S ∧ v ∈ hit i ∧ ∃ j, adj i j ∧
      chain hit scope adj v n (S.filter fun k => Disjoint (scope i) (scope k)) j

omit [Fintype I] [Fintype α] [DecidableEq α] in
theorem chain_mono (h : chain hit scope adj v n S i) (hs : S ⊆ T) :
    chain hit scope adj v n T i := by
  induction n generalizing i S T with
  | zero => exact ⟨hs h.1,h.2⟩
  | succ n ih =>
    obtain ⟨hi,hv,j,hij,hj⟩ := h
    exact ⟨hs hi,hv,j,hij,ih hj (filter_subset_filter _ hs)⟩

variable {p c : α → ℝ} {q : ℝ}
open scoped Classical in
omit [DecidableEq α] in
theorem chain_bound (hW : 0 < W)
    (hr : ∀ i, Reads (scope i) (hit i)) (hm : ∀ i, MeasurableSet (hit i))
    (hp : ∀ i, (iid I W).real (hit i) ≤ p i)
    (hc : ∀ i, 1 ≤ c i) (hq : 0 ≤ q)
    (row : ∀ i, (∑ j, if adj i j then p j*c j else 0) ≤ q*c i)
    (n : ℕ) (S : Finset α) (i : α)
    (ha : Reads D A) (hb : MeasurableSet A) (hs : ∀ j ∈ S, Disjoint D (scope j)) :
    (iid I W).real {v | v ∈ A ∧ chain hit scope adj v n S i} ≤
      (iid I W).real A * p i * c i * q^n := by
  let _ := iid_prob (I := I) hW
  have hp0 (j : α) := measureReal_nonneg.trans (hp j)
  have hc0 (j : α) := zero_le_one.trans (hc j)
  induction n generalizing S i A D with
  | zero =>
    rw [pow_zero,mul_one]
    by_cases hi : i ∈ S
    · simp only [chain,hi,true_and]
      change (iid I W).real (A ∩ hit i) ≤ _
      rw [joint hW ha (hr _) hb (hm _) (hs i hi)]
      exact (mul_le_mul_of_nonneg_left (hp i) measureReal_nonneg).trans
        (le_mul_of_one_le_right (mul_nonneg measureReal_nonneg (hp0 i)) (hc i))
    · simp only [chain,hi,false_and,and_false,Set.ofPred_false,measureReal_empty]
      exact mul_nonneg (mul_nonneg measureReal_nonneg (hp0 _)) (hc0 _)
  | succ n ih =>
    by_cases hi : i ∈ S
    · let U := S.filter fun k => Disjoint (scope i) (scope k)
      let R := fun j => {v | adj i j ∧ v ∈ A ∩ hit i ∧ chain hit scope adj v n U j}
      have ht : Reads (D ∪ scope i) (A ∩ hit i) := fun v w h => and_congr
        (ha v w fun k hk => h k (mem_union_left _ hk))
        (hr i v w fun k hk => h k (mem_union_right _ hk))
      have hu (j) (hj : j ∈ U) : Disjoint (D ∪ scope i) (scope j) :=
        disjoint_union_left.mpr ⟨hs j (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
      have hl (j : α) : (iid I W).real (R j) ≤
          (iid I W).real (A ∩ hit i) * ((if adj i j then p j*c j else 0)*q^n) := by
        by_cases h : adj i j
        · simp only [R,h,true_and,ite_true]
          exact (ih U j ht (hb.inter (hm i)) hu).trans_eq (by ring)
        · simp [R,h]
      have sub : {v | v ∈ A ∧ chain hit scope adj v (n+1) S i} ⊆ ⋃ j, R j := by
        rintro v ⟨h₁,_,h₂,j,h₃,h₄⟩
        exact Set.mem_iUnion.mpr ⟨j,h₃,⟨h₁,h₂⟩,h₄⟩
      refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le R).trans
        ((sum_le_sum fun j _ => hl j).trans ?_))
      rw [← mul_sum,← sum_mul,joint hW ha (hr _) hb (hm _) (hs i hi)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hp i) measureReal_nonneg)
        (mul_le_mul_of_nonneg_right (row i) (pow_nonneg hq n)) ?_
        (mul_nonneg measureReal_nonneg (hp0 _))).trans_eq (by ring)
      exact mul_nonneg (sum_nonneg fun j _ => by split; exact mul_nonneg (hp0 _) (hc0 _); exact le_rfl)
        (pow_nonneg hq n)
    · simp only [chain,hi,false_and,and_false,Set.ofPred_false,measureReal_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg measureReal_nonneg (hp0 _)) (hc0 _))
        (pow_nonneg hq _)

end DirtyBH.Barrier
