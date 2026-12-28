module

public import DirtyBH.Cell

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open Function

abbrev State (I : Type) := Conf I × Conf I
abbrev Twin (I : Type) := Matrix (State I) (State I) ℝ

variable {I : Type} [Fintype I] [DecidableEq I]

def unpack (I : Type) : State I ≃ (I → Pair) :=
  (Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => Bool)).symm

def tensor (A : I → Cell) : Twin I := fun m n =>
  ∏ i, A i (unpack I m i) (unpack I n i)

theorem tensor_mul (A B : I → Cell) : tensor (A * B) = tensor A * tensor B := by
  ext m n
  rw [Matrix.mul_apply]
  unfold tensor
  simp only [Pi.mul_apply,Matrix.mul_apply,Fintype.prod_sum]
  exact Fintype.sum_equiv (unpack I).symm _ _ (fun p => by simp [prod_mul_distrib])

omit [DecidableEq I] in
theorem tensor_one : tensor (1 : I → Cell) = 1 := by
  ext m n
  unfold tensor
  simp only [Pi.one_apply,Matrix.one_apply,Fintype.prod_boole,← funext_iff,(unpack I).injective.eq_iff]

theorem tensor_trace (A : I → Cell) : Matrix.trace (tensor A) = ∏ i, Matrix.trace (A i) := by
  simp only [Matrix.trace,Matrix.diag_apply,tensor,Fintype.prod_sum]
  exact Fintype.sum_equiv (unpack I) _ _ fun _ => rfl

def site (i : I) (A : Cell) : Twin I := tensor (update 1 i A)

theorem site_apply (i : I) (A : Cell) (m n : State I) :
    site i A m n = if ∀ j ≠ i, unpack I m j = unpack I n j then
      A (unpack I m i) (unpack I n i) else 0 := by
  rw [site,tensor,← mul_prod_erase _ _ (mem_univ i),update_self]
  have h : (∏ j ∈ univ.erase i, update (1 : I → Cell) i A j (unpack I m j) (unpack I n j)) =
      ∏ j ∈ univ.erase i, if unpack I m j = unpack I n j then (1:ℝ) else 0 := by
    refine prod_congr rfl fun j hj => ?_
    rw [update_of_ne (mem_erase.mp hj).1,Pi.one_apply,Matrix.one_apply]
  rw [h,Finset.prod_boole]
  simp [mul_ite]

def Allowed (P : Prop) (s : Ports) (A : Paint → Cell) : Prop :=
  (P → Ready s A) ∧ (¬P → s = ∅ ∧ ∃ H, A = (fun _ => H) ∧ ∀ m n, 0 ≤ H m n)

variable {P : Prop} {s t : Ports} {A B : Paint → Cell}

theorem Allowed.one (P : Prop) : Allowed P ∅ 1 := by
  refine ⟨fun _ => Ready.one,fun _ => ⟨rfl,1,rfl,?_⟩⟩
  intro m n; simp [Matrix.one_apply]; split <;> norm_num

theorem Allowed.mul (h : Allowed P s A) (k : Allowed P t B) (hd : Disjoint s t) :
    Allowed P (s ∪ t) (A * B) := by
  refine ⟨fun p => (h.1 p).mul (k.1 p) hd,fun np => ?_⟩
  obtain ⟨rfl,X,rfl,hX⟩ := h.2 np
  obtain ⟨rfl,Y,rfl,hY⟩ := k.2 np
  refine ⟨by simp,X * Y,rfl,fun m n => ?_⟩
  rw [Matrix.mul_apply]
  exact sum_nonneg fun i _ => mul_nonneg (hX _ _) (hY _ _)

theorem Allowed.trace (h : Allowed P s A) : Net s (fun c => Matrix.trace (A c)) := by
  by_cases hp : P
  · exact (h.1 hp).trace
  obtain ⟨rfl,X,rfl,hX⟩ := h.2 hp
  exact Net.const (sum_nonneg fun i _ => hX i i)

theorem Allowed.loc (h : Allowed P s A) : Local s A := by
  by_cases hp : P
  · exact (h.1 hp).loc
  obtain ⟨_,_,rfl,_⟩ := h.2 hp
  exact fun _ _ _ => rfl

/-- A product probe for the doubled system. The support condition is on
the replica labels. Sites outside the cut carry arbitrary nonnegative cells. -/
def Probe (D : Finset I) (s : Ports) (Z : Paint → Twin I) : Prop :=
  ∃ (u : I → Ports) (A : I → Paint → Cell), (∀ i, Allowed (i ∈ D) (u i) (A i)) ∧
    (∀ i j, i ≠ j → Disjoint (u i) (u j)) ∧ univ.biUnion u = s ∧
    Z = (fun c => tensor fun i => A i c)

variable {D : Finset I} {X Y : Paint → Twin I}

omit [DecidableEq I] in
theorem Probe.loc (h : Probe D s X) : Local s X := by
  obtain ⟨u,A,h,_,rfl,rfl⟩ := h
  refine fun c d he => congrArg tensor (funext fun i => (h i).loc c d ?_)
  exact fun j hj => he _ (mem_biUnion.mpr ⟨i,mem_univ i,hj⟩)

omit [DecidableEq I] in
theorem Probe.one (D : Finset I) : Probe D ∅ 1 := by
  refine ⟨fun _ => ∅,fun _ => 1,fun _ => Allowed.one _,by simp,by ext; simp,?_⟩
  funext c
  exact tensor_one.symm

theorem Probe.site (i : I) (h : Allowed (i ∈ D) s A) :
    Probe D s (fun c => Wire.site i (A c)) := by
  refine ⟨update (fun _ => ∅) i s,update 1 i A,?_,?_,?_,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j; simpa
    · rw [update_of_ne hj,update_of_ne hj, Pi.one_apply]
      exact Allowed.one _
  · intro j k hjk
    simp only [update_apply]
    split_ifs <;> simp_all
  · ext a
    simp only [mem_biUnion,mem_univ,true_and,update_apply]
    constructor
    · rintro ⟨j,hj⟩
      split at hj
      · exact hj
      · simp at hj
    · exact fun ha => ⟨i,by simpa⟩
  · funext c
    apply congrArg tensor
    ext j
    by_cases hj : j = i <;> simp [hj]

theorem Probe.mul (h : Probe D s X) (k : Probe D t Y) (hd : Disjoint s t) :
    Probe D (s ∪ t) (X * Y) := by
  obtain ⟨u,A,hA,hu,rfl,rfl⟩ := h
  obtain ⟨v,B,hB,hv,rfl,rfl⟩ := k
  have huv (i j : I) : Disjoint (u i) (v j) :=
    hd.mono (subset_biUnion_of_mem u (mem_univ i)) (subset_biUnion_of_mem v (mem_univ j))
  refine ⟨fun i => u i ∪ v i,fun i => A i * B i,
    fun i => (hA i).mul (hB i) (huv i i),?_,?_,?_⟩
  · intro i j hij
    simp [hu i j hij,hv i j hij,huv,(huv j i).symm]
  · ext; simp; grind
  · funext c; exact (tensor_mul (fun i => A i c) (fun i => B i c)).symm

theorem Probe.trace (h : Probe D s X) : Net s (fun c => Matrix.trace (X c)) := by
  obtain ⟨u,A,hA,hu,rfl,rfl⟩ := h
  have hh (q : Finset I) :
      Net (q.biUnion u) (fun c => ∏ i ∈ q, Matrix.trace (A i c)) := by
    induction q using Finset.induction_on with
    | empty => simp; exact Net.unit
    | @insert i q hi ih =>
      rw [biUnion_insert]
      have hd : Disjoint (u i) (q.biUnion u) := (disjoint_biUnion_right ..).mpr fun j hj =>
        hu i j (ne_of_mem_of_not_mem hj hi).symm
      simp_rw [prod_insert hi]
      exact (hA i).trace.mul ih hd
  simp_rw [tensor_trace]
  exact hh univ

end DirtyBH.Wire
