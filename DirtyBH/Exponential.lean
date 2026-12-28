module

public import DirtyBH.Action

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open scoped Matrix.Norms.Operator
open NormedSpace
variable {I : Type} [Fintype I] [DecidableEq I] {D : Finset I}
  {s : Ports} {X Y : Paint → Twin I} {A B : Twin I}

theorem Stable.limit {F G : ℕ → Paint → Twin I} (h : ∀ n, Stable D s (F n) (G n))
    (hf : ∀ c, Tendsto (fun n => F n c) atTop (𝓝 (X c)))
    (hg : ∀ c, Tendsto (fun n => G n c) atTop (𝓝 (Y c))) : Stable D s X Y := by
  refine ⟨fun c d e => tendsto_nhds_unique (hf c) ?_,
    fun c d e => tendsto_nhds_unique (hg c) ?_,fun {t Z} hz hd => ?_⟩
  · exact (hf d).congr' (.of_forall fun n => ((h n).loc c d e).symm)
  · exact (hg d).congr' (.of_forall fun n => ((h n).loc' c d e).symm)
  · have ct (c : Paint) : Continuous fun U : Twin I => trace (Z c * U) :=
      (continuous_const.mul continuous_id).matrix_trace
    exact Bound.limit (fun n => (h n).test hz hd)
      (fun c => ((ct c).tendsto _).comp (hf c)) (fun c => ((ct c).tendsto _).comp (hg c))

theorem Apply.limit {F G : ℕ → Twin I} (h : ∀ n, Apply D (F n) (G n))
    (hf : Tendsto F atTop (𝓝 A)) (hg : Tendsto G atTop (𝓝 B)) : Apply D A B := by
  intro s X Y hx
  exact Stable.limit (fun n => h n hx)
    (fun c => hf.mul tendsto_const_nhds)
    (fun c => (hf.mul tendsto_const_nhds).add (hg.mul tendsto_const_nhds))

theorem Apply.mul {C E : Twin I} (h : Apply D A B) (k : Apply D C E) :
    Apply D (A*C) (A*E+B*C) := by
  intro s X Y p
  have hh := h (k p)
  have em (R S : Twin I) : same (R*S) = same R * same S := rfl
  have ea (R S : Twin I) : same (R+S) = same R + same S := rfl
  simpa only [ea,em,add_mul,mul_add,mul_assoc,add_assoc] using hh

theorem Apply.one (D : Finset I) : Apply D 1 0 := by
  intro s X Y p
  rw [show same (1 : Twin I) = 1 from rfl,show same (0 : Twin I) = 0 from rfl]
  simpa

section Exponential
variable {α : Type} [Fintype α] [DecidableEq α]

abbrev Sq (α : Type) := Matrix α α ℝ

def tri (A B : Sq α) := fromBlocks A B 0 A

def multi (A B : Sq α) : ℕ → Sq α
  | 0 => 0
  | n+1 => A * multi A B n + B * A^n

theorem tri_pow (A B : Sq α) (n : ℕ) :
    (tri A B)^n = tri (A^n) (multi A B n) := by
  induction n with
  | zero => simp [tri,multi]
  | succ n ih =>
    rw [pow_succ',ih,pow_succ']
    simp [tri,multi,fromBlocks_multiply]

def pol (A : Sq α) (n : ℕ) := ∑ k ∈ range n, (k.factorial : ℝ)⁻¹ • A^k

def offPol (A B : Sq α) (n : ℕ) :=
  ∑ k ∈ range n, (k.factorial : ℝ)⁻¹ • multi A B k

theorem pol_lim (A : Sq α) : Tendsto (pol A) atTop (𝓝 (exp A)) := by
  unfold pol
  simpa only [expSeries_apply_eq] using!
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A).tendsto_sum_nat

theorem tri_pol (A B : Sq α) (n : ℕ) :
    pol (tri A B) n = tri (pol A n) (offPol A B n) := by
  induction n with
  | zero => simp [pol,offPol,tri]
  | succ n ih =>
    unfold pol offPol at *
    rw [sum_range_succ,ih,sum_range_succ,sum_range_succ,tri_pow]
    simp [tri,fromBlocks_smul,fromBlocks_add]

def offExp (A B : Sq α) := (exp (tri A B)).toBlocks₁₂

theorem off_lim (A B : Sq α) : Tendsto (offPol A B) atTop (𝓝 (offExp A B)) := by
  have ct : Continuous (fun x : Sq (α ⊕ α) => x.toBlocks₁₂) :=
    continuous_matrix fun i j => continuous_id.matrix_elem (Sum.inl i) (Sum.inr j)
  have ht := (ct.tendsto _).comp (pol_lim (tri A B))
  exact ht.congr' (.of_forall fun n => by rw [Function.comp_apply,tri_pol]; rfl)

theorem tri_exp (A B : Sq α) : exp (tri A B) = tri (exp A) (offExp A B) := by
  have ct : Continuous fun x : Sq α × Sq α => tri x.1 x.2 := by
    apply continuous_matrix
    rintro (i|i) (j|j) <;> simp [tri] <;> fun_prop
  apply tendsto_nhds_unique (pol_lim (tri A B))
  exact ((ct.tendsto _).comp ((pol_lim A).prodMk_nhds (off_lim A B))).congr'
    (.of_forall fun n => (tri_pol A B n).symm)
end Exponential

theorem Apply.exp (h : Apply D A B) : Apply D (NormedSpace.exp A) (offExp A B) := by
  have pow (n : ℕ) : Apply D (A^n) (multi A B n) := by
    induction n with
    | zero => rw [pow_zero,multi]; exact Apply.one _
    | succ n ih => rw [pow_succ',multi]; exact h.mul ih
  exact Apply.limit (fun n => Apply.sum (range n) (fun k _ =>
    Apply.scale (by positivity) (pow k))) (pol_lim A) (off_lim A B)

end DirtyBH.Wire
