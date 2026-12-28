module

public import DirtyBH.Signal

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Function

/-- Difference of charges of the row and column of each nonzero matrix element. -/
def jump (q : ℝ) (A : Mat I) := ∀ m n, A m n ≠ 0 → mass m - mass n = q

variable {p q : ℝ} {A B : Mat I}

omit [DecidableEq I] in
theorem jump.unit : jump 0 (1 : Mat I) := by
  intro m n h
  by_cases e : m = n
  · simp [e]
  · simp [e] at h

theorem jump.mul (h : jump p A) (h' : jump q B) : jump (p+q) (A*B) := by
  intro m n hn
  rw [Matrix.mul_apply] at hn
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [← h _ _ (left_ne_zero_of_mul hl),← h' _ _ (right_ne_zero_of_mul hl)]
  ring

theorem bit_jump (i : I) (b : Bool) :
    jump (if b then 1 else -1) (tool b i) := by
  intro m n h
  cases b
  · have he := mass_lower (m := m) (n := n) (i := i) h
    simp [he]
  · have he := mass_lower (m := n) (n := m) (i := i) h
    simp [he]

/-- A word of hard-core legs, with a fresh finite set of labels.
Changing the colours splits the word between copies. -/
def word (A : Mat I) : Prop :=
  ∀ d : Ports, ∃ (s : Ports) (X : Paint → Twin I) (c : Paint),
    Disjoint s d ∧ Probe univ s X ∧ X c = first A ∧ X (turn s c) = other A ∧
    jump (excess s c) A ∧
    ∀ p : Paint, ∃ B C : Mat I, X p = B ⊗ₖ C ∧
      jump (((excess s c:ℝ) - excess s p)/2) C

omit [DecidableEq I] in
theorem word.unit : word (1 : Mat I) := by
  intro d
  refine ⟨∅,1,fun _ => false,disjoint_empty_left _,Probe.one _,?_,?_,?_,?_⟩
  · simp [first]
  · simp [other]
  · simpa [excess] using (jump.unit (I := I))
  · intro p
    refine ⟨1,1,by simp,?_⟩
    simpa [excess] using (jump.unit (I := I))

theorem word.leg (i : I) (b : Bool) : word (tool b i) := by
  intro d
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset d
  refine ⟨{a},fun c => choose b i (c a),fun _ => b,
    disjoint_singleton_left.mpr ha,choose_probe (mem_univ i) _ _,?_,?_,?_,?_⟩
  · simp [choose]
  · simp [turn,choose]
  · cases b
    · simpa [excess] using bit_jump i false
    · simpa [excess] using bit_jump i true
  intro p
  by_cases h : p a = b
  · refine ⟨_,1,show choose b i (p a) = tool b i ⊗ₖ (1 : Mat I) by simp [h,choose,first],?_⟩
    simpa [excess,h] using (jump.unit (I := I))
  · refine ⟨1,tool b i,by simp [choose,h,other],?_⟩
    cases b <;> cases hp : p a <;> simp [hp] at h
    · convert bit_jump i false using 1; norm_num [excess,hp]
    · convert bit_jump i true using 1; norm_num [excess,hp]

def splice (s : Ports) (c f : Paint) : Paint := fun a => if a ∈ s then c a else f a

theorem excess_loc (s : Ports) : Local s (excess s) := fun c d h =>
  sum_congr rfl (fun i hi => by rw [h i hi])

theorem excess_union {s t : Ports} (hd : Disjoint s t) (c : Paint) :
    excess (s ∪ t) c = excess s c + excess t c := sum_union hd

theorem word.mul (hA : word A) (hB : word B) : word (A*B) := by
  intro d
  obtain ⟨s,X,c,hs,hx,hx₁,hx₂,hx₃,hx₄⟩ := hA d
  obtain ⟨t,Y,f,ht,hy,hy₁,hy₂,hy₃,hy₄⟩ := hB (d ∪ s)
  obtain ⟨ht,hd⟩ := disjoint_union_right.mp ht
  have h : Disjoint s t := hd.symm
  let z := splice s c f
  have es : ∀ i ∈ s, z i = c i := fun i hi => ite_eq_left hi
  have et : ∀ i ∈ t, z i = f i := fun i hi => ite_eq_right (disjoint_left.mp hd hi)
  have e : excess (s ∪ t) z = excess s c + excess t f := by
    rw [excess_union h,(excess_loc s) _ _ es,(excess_loc t) _ _ et]
  refine ⟨s ∪ t,X*Y,z,disjoint_union_left.mpr ⟨hs,ht⟩,hx.mul hy h,?_,?_,?_,?_⟩
  · rw [Pi.mul_apply,hx.loc _ _ es,hy.loc _ _ et,hx₁,hy₁,first_mul]
  · have e₁ : X (turn (s ∪ t) z) = X (turn s c) :=
      hx.loc _ _ fun i hi => by simp [turn,hi,es i hi]
    have e₂ : Y (turn (s ∪ t) z) = Y (turn t f) :=
      hy.loc _ _ fun i hi => by simp [turn,hi,et i hi]
    rw [Pi.mul_apply,e₁,e₂,hx₂,hy₂,other_mul]
  · rw [e,Int.cast_add]
    exact hx₃.mul hy₃
  intro p
  obtain ⟨P,Q,hp,hq⟩ := hx₄ p
  obtain ⟨U,V,hu,hv⟩ := hy₄ p
  refine ⟨P*U,Q*V,by rw [Pi.mul_apply,hp,hu,mul_kronecker_mul],?_⟩
  rw [e,excess_union h,Int.cast_add,Int.cast_add]
  convert hq.mul hv using 1
  ring

end DirtyBH.Res
