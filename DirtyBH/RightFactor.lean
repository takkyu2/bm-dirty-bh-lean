module

public import DirtyBH.Shield

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Block
variable {O K : Type} [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
    {G : Mat O} {A : Mat K}


variable (e : I ⊕ O ≃ K)

theorem right_lower (i : O) :
    splitM e (lower (R e i)) = (1 : Mat I) ⊗ₖ lower i := by
  ext m n
  obtain ⟨m,rfl⟩ := (dec e).surjective m
  obtain ⟨n,rfl⟩ := (dec e).surjective n
  have hi : Function.Injective (R e) := e.injective.comp Sum.inr_injective
  have hj : R e i ∉ Set.range (L e) := by
    rintro ⟨j,h⟩
    cases e.injective h
  have h : n = Function.update m (R e i) true ↔
      n ∘ L e = m ∘ L e ∧ n ∘ R e = Function.update (m ∘ R e) i true := by
    rw [← (dec e).injective.eq_iff, Prod.ext_iff]
    change (n ∘ L e = Function.update m (R e i) true ∘ L e ∧
      n ∘ R e = Function.update m (R e i) true ∘ R e) ↔ _
    rw [Function.update_comp_eq_of_injective _ hi,
      Function.update_comp_eq_of_notMem_range _ _ hj]
  rw [split_apply,kroneckerMap_apply,Matrix.one_apply]
  change lower (R e i) m n = (if m ∘ L e = n ∘ L e then 1 else 0) * lower i (m ∘ R e) (n ∘ R e)
  simp only [lower,h,Function.comp_apply]
  by_cases hr : m ∘ L e = n ∘ L e
  · simp [hr.symm]
  · simp [hr,Ne.symm hr]

theorem right_hop (i j : O) :
    splitM e (hop (R e i) (R e j)) = (1 : Mat I) ⊗ₖ hop i j := by
  have h : splitM e (lower (R e i))ᵀ = (1 : Mat I) ⊗ₖ (lower i)ᵀ := by
    rw [split_transpose,right_lower]
    change (1 : Mat I)ᵀ ⊗ₖ (lower i)ᵀ = _
    rw [transpose_one]
  rw [hop,map_mul,h,right_lower,← mul_kronecker_mul,one_mul]
  rfl

def decomposed (A : Mat K) (H : Mat I) (G : Mat O) :=
  splitM e A = H ⊗ₖ (1:Mat O) + (1:Mat I) ⊗ₖ G

def apart (J₀ : K → K → ℝ) :=
  ∀ i j, J₀ (L e i) (R e j) = 0 ∧ J₀ (R e j) (L e i) = 0

omit [Fintype I] [Fintype O] [Fintype K] [DecidableEq I] [DecidableEq O] [DecidableEq K] in
theorem apart.of_symm {J₀ : K → K → ℝ} (hs : ∀ i j, J₀ i j = J₀ j i)
    (h : ∀ i j, J₀ (L e i) (R e j) = 0) : apart e J₀ :=
  fun i j => ⟨h i j,(hs _ _).trans (h i j)⟩

end DirtyBH.Res
