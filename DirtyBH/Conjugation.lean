module

public import DirtyBH.Transfer

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Matrix.Norms.Operator
namespace DirtyBH

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The source is exchanged and the diagonal shifts by a scalar. -/
theorem local_holes (v : I → ℝ) (μ : ℝ) (i : I) (m n : Conf I) :
    lower i (holes m) (holes n) = lower i n m ∧
    diagE v μ (holes m) = (∑ j, (v j - μ)) + diagE (-v) (-μ) m := by
  constructor
  · unfold lower
    suffices (holes m i = false ∧ holes n = Function.update (holes m) i true) ↔
        (n i = false ∧ m = Function.update n i true) by simp only [this]
    constructor
    · rintro ⟨h, e⟩
      have f := congrFun e i
      simp [holes] at h f
      refine ⟨f, funext fun j => ?_⟩
      by_cases hji : j = i
      · subst j
        simpa using h
      · have g := congrFun e j
        simp [holes, hji] at g
        simpa [hji] using g.symm
    · rintro ⟨h, rfl⟩
      refine ⟨by simp [holes], funext fun j => ?_⟩
      by_cases hji : j = i <;> simp [holes, hji, h]
  · unfold diagE
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases h : m j <;> simp [pop, holes, h]


namespace Hole
open HC Wire Scale Pressure Optics Charge Spectral
variable {v : I → ℝ} {J : I → I → ℝ} {W β μ t : ℝ}

def reverse (I : Type) : Conf I ≃ Conf I where
  toFun := holes
  invFun := holes
  left_inv m := by ext; simp [holes]
  right_inv m := by ext; simp [holes]

def flipM (I : Type) [Fintype I] [DecidableEq I] := Matrix.reindexAlgEquiv ℝ ℝ (reverse I)

theorem tr (A : Mat I) : trace (flipM I A) = trace A :=
  (reverse I).symm.sum_comp fun m => A m m

theorem lower_eq (i : I) : flipM I (lower i) = (lower i)ᵀ := by
  ext m n
  exact (local_holes (fun _ => 0) 0 i m n).1

theorem upper (i : I) : flipM I ((lower i)ᵀ) = lower i := by
  change (flipM I (lower i))ᵀ = _
  rw [lower_eq,transpose_transpose]

theorem number (i : I) : flipM I (hop i i) = 1 - hop i i := by
  rw [hop,map_mul,lower_eq,upper]
  exact eq_sub_of_add_eq (anticom i)

theorem edge {i j : I} (h : i ≠ j) : flipM I (hop i j) = hop j i := by
  rw [hop,map_mul,lower_eq,upper,hop,upper_eq]
  exact (Mobility.bit_comm h false true).eq

def bias (v : I → ℝ) (μ : ℝ) := ∑ i, (v i - μ)

theorem diagonal_eq (v : I → ℝ) (μ : ℝ) :
    flipM I (diagonal (diagE v μ)) = bias v μ • (1:Mat I) + diagonal (diagE (-v) (-μ)) := by
  rw [← Matrix.diagonal_one,← diagonal_smul,diagonal_add]
  ext m n
  change diagonal (diagE v μ) ((reverse I).symm m) ((reverse I).symm n) = _
  simp only [diagonal_apply,(reverse I).symm.injective.eq_iff]
  by_cases hm : m = n
  · subst n
    simp only [↓reduceIte,Pi.smul_apply,smul_eq_mul,mul_one]
    change diagE v μ (holes m) = _
    unfold diagE bias
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases h : m i <;> simp [pop,holes,h]
  · simp [hm]

theorem hamiltonian (v : I → ℝ) (μ : ℝ) (hs : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) :
    flipM I (ham v μ J) = bias v μ • (1:Mat I) + ham (-v) (-μ) J := by
  rw [ham,ham,map_sub,diagonal_eq,← add_sub_assoc]
  simp only [map_sum,map_smul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j; rw [hd,zero_smul,zero_smul]
  rw [edge h,hs j i]

theorem thermal (v : I → ℝ) (μ : ℝ) (hs : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (β : ℝ) :
    flipM I (heat (ham v μ J) β) =
      Real.exp (-β*bias v μ) • heat (ham (-v) (-μ) J) β := by
  have hc : Continuous (flipM I) :=
    continuous_matrix fun i j => continuous_id.matrix_elem ((reverse I).symm i) ((reverse I).symm j)
  rw [heat]
  erw [NormedSpace.map_exp _ hc]
  rw [map_smul,hamiltonian v μ hs hd]
  exact exp_time_shift _ _ _

theorem partition (v : I → ℝ) (μ : ℝ) (hs : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (β : ℝ) :
    part (ham v μ J) β = Real.exp (-β*bias v μ) * part (ham (-v) (-μ) J) β := by
  rw [part,← tr,thermal v μ hs hd,trace_smul]; rfl

theorem pair (v : I → ℝ) (μ : ℝ) (hs : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (β u : ℝ) (X Y : Mat I) :
    paired (ham v μ J) β u X Y =
      paired (ham (-v) (-μ) J) β u (flipM I X) (flipM I Y) := by
  rw [paired,← tr,map_mul,map_mul,map_mul,thermal v μ hs hd,thermal v μ hs hd,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,smul_smul,
    trace_smul,smul_eq_mul,← Real.exp_add,show -(β-u)*bias v μ + -u*bias v μ =
      -β*bias v μ by ring,partition v μ hs hd,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

end Hole
end DirtyBH
