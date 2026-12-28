module

public import DirtyBH.Canonical

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {K : Mat I} {B : Basis H} {C : Basis K} {q : ℝ} {i j k l : Conf I}

omit [DecidableEq I] in
theorem inSector.combine {f g : Vec I} (hf : inSector f q) (hg : inSector g q) (a b : ℝ) :
    inSector (a • f + b • g) q := by
  intro m hm
  by_cases h : f m = 0
  · exact hg m fun he => hm (by simp [h,he])
  exact hf m h

theorem pair_norm (B : Basis H) (hn : j ≠ i) (a b : ℝ) :
    let f := a • B.ket i + b • B.ket j
    f ⬝ᵥ f = a^2 + b^2 := by
  simp [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,B.orthogonal,hn,Ne.symm hn,sq]

theorem pair_energy (B : Basis H) (hn : j ≠ i) (a b : ℝ) :
    let f := a • B.ket i + b • B.ket j
    f ⬝ᵥ H *ᵥ f = B.e i*a^2 + B.e j*b^2 := by
  simp only [mulVec_add,mulVec_smul,B.eigen,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,B.orthogonal,smul_eq_mul,hn,Ne.symm hn,ite_false,ite_true]
  ring

theorem Next.trial (h : Next B q i j) (C : Basis K) (k : Conf I) :
    ∃ f, inSector f q ∧ 0 < f ⬝ᵥ f ∧ mode C f k = 0 ∧
      f ⬝ᵥ H *ᵥ f ≤ B.e j * (f ⬝ᵥ f) := by
  have hi : inSector (B.ket i) q := by rw [← h.sector]; exact B.fixed i
  have hj : inSector (B.ket j) q := by rw [← h.same]; exact B.fixed j
  have hl := h.low j h.same
  by_cases he : mode C (B.ket i) k = 0
  · exact ⟨_,hi,by simp,he,by simpa using hl⟩
  let a := mode C (B.ket j) k
  let b := -mode C (B.ket i) k
  have hh := pair_norm B h.diff a b
  have hb : 0 < b^2 := sq_pos_of_ne_zero (neg_ne_zero.mpr he)
  refine ⟨_,hi.combine hj a b,by rw [hh]; linarith [sq_nonneg a],?_,?_⟩
  · simp only [mode,dotProduct_add,dotProduct_smul,smul_eq_mul,a,b]
    ring
  rw [hh,pair_energy B h.diff]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg a)]

theorem Next.copy (h : Next B q i j) (C : Basis K) : ∃ k l, Next C q k l := by
  obtain ⟨k,hk⟩ := h.toFirst.copy C
  obtain ⟨f,hf,hn,hm,_⟩ := h.trial C k
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero ((mode_norm C f).trans_ne hn.ne')
  have hp : mode C f l ≠ 0 := fun he => hl (by simp [he])
  exact Next.exists C ⟨k,l,hk.sector,mode_sector hf hp,fun he => hp (he ▸ hm)⟩

theorem First.bound (h : First B q i) (h' : First C q k) {d : ℝ}
    (hc : ∀ f : Vec I, f ⬝ᵥ K *ᵥ f ≤ f ⬝ᵥ H *ᵥ f + d * (f ⬝ᵥ f)) :
    C.e k ≤ B.e i + d := by
  have he := (h'.energy (f := B.ket i) (h.sector ▸ B.fixed i)).trans (hc _)
  simpa using he

theorem Next.bound (h : Next B q i j) (h' : Next C q k l) {d : ℝ}
    (hc : ∀ f : Vec I, f ⬝ᵥ K *ᵥ f ≤ f ⬝ᵥ H *ᵥ f + d * (f ⬝ᵥ f)) :
    C.e l ≤ B.e j + d := by
  obtain ⟨f,hf,hn,hm,he⟩ := h.trial C k
  apply le_of_mul_le_mul_right _ hn
  rw [add_mul]
  exact (h'.energy hf hm).trans ((hc f).trans (add_le_add_left he _))

end DirtyBH.Res
