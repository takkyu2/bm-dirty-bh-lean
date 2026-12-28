module

public import DirtyBH.Sites

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


variable {I : Type} [Fintype I] [DecidableEq I] {D : Finset I}

/-- A scalar shift that makes every diagonal entry of the expansion positive or zero. -/
def shift (v : I → ℝ) (μ : ℝ) := ∑ i, |v i - μ|

def localV (i : I) (d : ℝ) : Mat I := diagonal fun m => |d| - d * pop m i

omit [DecidableEq I] in
theorem diagonal_sum (v : I → ℝ) (μ : ℝ) :
    ∑ i, localV i (v i - μ) = shift v μ • (1 : Mat I) - diagonal (diagE v μ) := by
  ext m n
  by_cases h : m = n
  · subst n
    simp [localV,Matrix.sum_apply,shift,diagE,sum_sub_distrib]
  · simp [localV,Matrix.sum_apply,h]

theorem diag_site (i : I) (d : ℝ) :
    first (localV i d) + other (localV i d) =
      site i (diagPair (2*|d|) (2*|d|-d) (2*(|d|-d))) := by
  ext ⟨m,p⟩ ⟨n,q⟩
  rw [site_apply]
  change _ = if ∀ j ≠ i, (m j,p j) = (n j,q j) then
    diagPair _ _ _ (m i,p i) (n i,q i) else 0
  by_cases h : m = n ∧ p = q
  · rcases h with ⟨rfl,rfl⟩
    cases hm : m i <;> cases hp : p i <;>
      simp [first,other,localV,pop,diagPair,hm,hp] <;> ring
  have hh : (∀ j ≠ i, (m j,p j) = (n j,q j)) → (m i,p i) ≠ (n i,q i) := by
    intro h' h''
    have e : ∀ j, (m j,p j) = (n j,q j) := fun j =>
      if he : j = i then he ▸ h'' else h' j he
    exact h ⟨funext fun j => (Prod.mk.inj (e j)).1,funext fun j => (Prod.mk.inj (e j)).2⟩
  have hd : first (localV i d) (m,p) (n,q) + other (localV i d) (m,p) (n,q) = 0 := by
    by_cases hm : m = n
    · have hp : p ≠ q := fun e => h ⟨hm,e⟩
      simp [first,other,localV,hp]
    · simp [first,other,localV,hm]
  rw [Matrix.add_apply,hd]
  split
  · next e => rw [diagPair,diagonal_apply_ne _ (hh e)]
  · rfl

theorem onsite (i : I) (d : ℝ) : Apply D (first (localV i d) + other (localV i d)) 0 := by
  rw [diag_site]
  apply Apply.left0
  have hu : 0 ≤ 2*|d| := by positivity
  have hv : 0 ≤ 2*|d|-d := by linarith [le_abs_self d,abs_nonneg d]
  have hw : 0 ≤ 2*(|d|-d) := by linarith [le_abs_self d]
  apply Probe.site (A := fun _ => diagPair (2*|d|) (2*|d|-d) (2*(|d|-d)))
  refine ⟨fun _ => .diag hu hv hw,fun _ => ⟨rfl,_,rfl,fun m n => ?_⟩⟩
  unfold diagPair
  rw [diagonal_apply]
  split_ifs <;> first | assumption | norm_num

def mark (D : Finset I) (J : I → I → ℝ) : Twin I :=
  ∑ i, ∑ j, if i ∉ D ∧ j ∈ D then J i j • ((lower i)ᵀ ⊗ₖ lower j) else 0

theorem bond (J : I → I → ℝ) (hJ : ∀ i j, 0 ≤ J i j) (i j : I) :
    Apply D (first (J i j • hop i j) + other (restrictJ D J i j • hop i j))
      (if i ∉ D ∧ j ∈ D then J i j • ((lower i)ᵀ ⊗ₖ lower j) else 0) := by
  by_cases hi : i ∈ D <;> by_cases hj : j ∈ D
  · simpa [restrictJ,hi,hj,first,other,smul_kronecker,kronecker_smul,smul_add]
      using Apply.scale (hJ i j) (inner_hop hi hj)
  · simpa [restrictJ,hi,hj,first,other,smul_kronecker]
      using Apply.scale (hJ i j) (cross_in hi hj)
  · simpa [restrictJ,hi,hj,first,other,smul_kronecker]
      using Apply.scale (hJ i j) (cross_out hi hj)
  · simpa [restrictJ,hi,hj,first,other,smul_kronecker]
      using Apply.scale (hJ i j) (out_hop hi hj)

def shiftH (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) := shift v μ • (1 : Mat I) - ham v μ J

omit [DecidableEq I] in
theorem first_sum {α : Type} (q : Finset α) (f : α → Mat I) :
    first (∑ i ∈ q, f i) = ∑ i ∈ q, first (f i) := by
  ext
  simp [first,Matrix.sum_apply,sum_mul]

omit [DecidableEq I] in
theorem other_sum {α : Type} (q : Finset α) (f : α → Mat I) :
    other (∑ i ∈ q, f i) = ∑ i ∈ q, other (f i) := by
  ext
  simp [other,Matrix.sum_apply,mul_sum]

theorem generator (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (hJ : ∀ i j, 0 ≤ J i j) :
    Apply D (first (shiftH v μ J) + other (shiftH v μ (restrictJ D J))) (mark D J) := by
  have h₁ : Apply D (∑ i, (first (localV i (v i - μ)) + other (localV i (v i - μ)))) 0 := by
    simpa only [sum_const_zero] using
      Apply.sum (G := fun _ => 0) univ (fun i _ => onsite (D := D) i (v i - μ))
  have h₂ : Apply D (∑ i, ∑ j, (first (J i j • hop i j) +
      other (restrictJ D J i j • hop i j))) (mark D J) :=
    Apply.sum _ fun i _ => Apply.sum _ fun j _ => bond J hJ i j
  simp only [sum_add_distrib, ← first_sum, ← other_sum,diagonal_sum] at h₁ h₂
  have eq (J : I → I → ℝ) : shiftH v μ J =
      shift v μ • (1 : Mat I) - diagonal (diagE v μ) + ∑ i, ∑ j, J i j • hop i j := by
    unfold shiftH ham; abel
  have hh := Apply.add h₁ h₂
  rw [zero_add,add_add_add_comm] at hh
  simpa only [eq,first,other,add_kronecker,kronecker_add] using hh

end DirtyBH.Wire
