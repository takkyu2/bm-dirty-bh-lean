module

public import DirtyBH.Law

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Scale

open HC ProbabilityTheory

variable {I : Type} [Fintype I] {W : ℝ}

theorem independent (hW : 0 < W) :
    iIndepFun (fun i (v : I → ℝ) => v i) (iid I W) := by
  let _ := flat_prob hW
  exact iIndepFun_pi (μ := fun _ : I => flat W) (X := fun _ => id) fun _ => aemeasurable_id

theorem restrict_law {B : Type} [Fintype B] {g : B → I} (hg : Function.Injective g)
    (hW : 0 < W) : MeasurePreserving (fun v => v ∘ g) (iid I W) (iid B W) := by
  let _ := flat_prob hW
  let _ := iid_prob (I := I) hW
  have hm (b : B) : Measurable fun v : I → ℝ => v (g b) := measurable_pi_apply _
  refine ⟨Measurable.of_eval hm, ?_⟩
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun b => (hm b).aemeasurable)).mp
    ((independent hW).precomp hg)
  refine h.trans ?_
  exact congrArg Measure.pi (funext fun b =>
    (measurePreserving_eval (fun _ : I => flat W) (g b)).map_eq)

def draw (D : Finset I) (v : I → ℝ) : D → ℝ := v ∘ Subtype.val

theorem pre_prob (D : Finset I) (A : Set (D → ℝ)) (hW : 0 < W) :
    (iid I W).real (draw D ⁻¹' A) ≤ (iid D W).real A := by
  let _ := iid_prob (I := I) hW
  refine (measureReal_mono (show draw D ⁻¹' A ⊆ draw D ⁻¹' toMeasurable (iid D W) A from Set.preimage_mono (subset_toMeasurable _ _))).trans_eq ?_
  have hp : MeasurePreserving (draw D) (iid I W) (iid D W) :=
    restrict_law Subtype.val_injective hW
  rw [hp.measureReal_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
    measureReal_def,measure_toMeasurable,measureReal_def]

theorem joint_bound {D E : Finset I} (A : Set (D → ℝ)) (B : Set (E → ℝ))
    (hW : 0 < W) (hd : Disjoint D E) :
    (iid I W).real (draw D ⁻¹' A ∩ draw E ⁻¹' B) ≤
      (iid D W).real A * (iid E W).real B := by
  let _ := iid_prob (I := I) hW
  let S := toMeasurable (iid D W) A
  let T := toMeasurable (iid E W) B
  have h : IndepFun (draw D) (draw E) (iid I W) :=
    (independent hW).indepFun_finset D E hd (fun i => measurable_pi_apply i)
  have he : (iid I W).real (draw D ⁻¹' S ∩ draw E ⁻¹' T) =
      (iid I W).real (draw D ⁻¹' S) * (iid I W).real (draw E ⁻¹' T) := by
    simp only [measureReal_def,h.measure_inter_preimage_eq_mul S T
      (measurableSet_toMeasurable _ _) (measurableSet_toMeasurable _ _), ENNReal.toReal_mul]
  refine le_trans ?_ (he.le.trans ?_)
  · exact measureReal_mono (Set.inter_subset_inter
      (Set.preimage_mono (subset_toMeasurable _ _)) (Set.preimage_mono (subset_toMeasurable _ _)))
  · refine (mul_le_mul (pre_prob D S hW) (pre_prob E T hW) measureReal_nonneg
      measureReal_nonneg).trans_eq ?_
    simp [measureReal_def,S,T]

def double {α : Type} (D : α → Finset I) (A : ∀ i, Set (D i → ℝ)) : Set (I → ℝ) :=
  {v | ∃ i j, Disjoint (D i) (D j) ∧ draw (D i) v ∈ A i ∧ draw (D j) v ∈ A j}

theorem double_prob {α : Type} [Fintype α] (D : α → Finset I) (A : ∀ i, Set (D i → ℝ)) (hW : 0 < W)
    {p : ℝ} (hp : 0 ≤ p) (ha : ∀ i, (iid (D i) W).real (A i) ≤ p) :
    (iid I W).real (double D A) ≤ (Fintype.card α:ℝ)^2 * p^2 := by
  let _ := iid_prob (I := I) hW
  let E := fun i j => {v | Disjoint (D i) (D j) ∧ draw (D i) v ∈ A i ∧ draw (D j) v ∈ A j}
  have he (i j : α) : (iid I W).real (E i j) ≤ p^2 := by
    by_cases hd : Disjoint (D i) (D j)
    · rw [sq]
      exact (measureReal_mono (show E i j ⊆ draw (D i) ⁻¹' A i ∩ draw (D j) ⁻¹' A j
        from fun _ h => h.2)).trans ((joint_bound (A i) (A j) hW hd).trans
          (mul_le_mul (ha i) (ha j) measureReal_nonneg hp))
    · simp [E,hd,sq_nonneg]
  rw [show double D A = ⋃ i, ⋃ j, E i j by ext v; simp [E,double]]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have h (i : α) := (measureReal_iUnion_fintype_le (μ := iid I W) (E i)).trans
    (sum_le_sum (fun j _ => he i j))
  refine (sum_le_sum (fun i _ => h i)).trans_eq ?_
  simp [sq,mul_assoc]

end DirtyBH.Scale
