module

public import DirtyBH.CExp
public import DirtyBH.Peierls

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


open scoped Matrix.Norms.Operator
open NormedSpace

variable {α : Type} [Fintype α] [DecidableEq α]

theorem cx_ct : Continuous (complexify (α := α)) :=
  continuous_matrix fun i j => Complex.continuous_ofReal.comp (continuous_id.matrix_elem i j)

theorem cx_smul (x : ℝ) (M : Sq α) :
    complexify (x • M) = (x:ℂ) • complexify M := by
  ext i j
  change ((x * M i j : ℝ) : ℂ) = (x:ℂ) * M i j
  exact Complex.ofReal_mul _ _

theorem cx_real (x : ℝ) (M : Sq α) :
    x • complexify M = complexify (x • M) := by
  rw [cx_smul]; ext i j; exact Complex.real_smul

theorem cx_trace (M : Sq α) : trace (complexify M) = ((trace M:ℝ) : ℂ) := by
  change (∑ i, (M i i:ℂ)) = ((∑ i, M i i : ℝ):ℂ)
  simp

theorem cx_heat (M : Mat I) (β : ℝ) : exp ((-β) • complexify M) = complexify (heat M β) := by
  rw [cx_real,heat]
  exact (NormedSpace.map_exp (complexify (α := Conf I)) cx_ct ((-β) • M)).symm

def phaseD (J A : I → I → ℝ) (θ : ℝ) : CMat (Conf I) :=
  ∑ i, ∑ j, ((J i j:ℂ) * -(Complex.exp (θ * (A i j:ℂ) * Complex.I) *
    (A i j * Complex.I))) • complexify (hop i j)

theorem phaseD_at (H : Mat I) (J A : I → I → ℝ) (θ : ℝ) :
    HasDerivAt (phased H J A) (phaseD J A θ) θ := by
  have h (a : ℝ) : HasDerivAt (fun x : ℝ => Complex.exp (x * (a:ℂ) * Complex.I))
      (Complex.exp (θ * (a:ℂ) * Complex.I) * (a * Complex.I)) θ := by
    simpa only [Complex.ofReal_one,one_mul] using
      (((hasDerivAt_id' θ).ofReal_comp.mul_const (a:ℂ)).mul_const Complex.I).cexp
  exact (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (((h (A i j)).const_sub 1).const_mul (J i j:ℂ)).smul_const
      (complexify (hop i j))).const_add (complexify H)

theorem phase_zero (H : Mat I) (J A : I → I → ℝ) : phased H J A 0 = complexify H := by
  simp [phased]

theorem phaseD_zero (J A : I → I → ℝ) : phaseD J A 0 = -Complex.I • complexify (flow J A) := by
  simp only [phaseD,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,flow,map_sum,
    cx_smul,Finset.smul_sum,smul_smul,Complex.ofReal_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  ring

theorem phaseDD (J A : I → I → ℝ) :
    HasDerivAt (phaseD J A) (complexify (flow J (A*A))) 0 := by
  have h (a : ℝ) : HasDerivAt (fun x : ℝ => Complex.exp (x * (a:ℂ) * Complex.I))
      (a * Complex.I) 0 := by
    simpa using
      (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (a:ℂ)).mul_const Complex.I).cexp
  have h' (i j : I) := ((((h (A i j)).mul_const (A i j * Complex.I)).neg).const_mul
      (J i j:ℂ)).smul_const (complexify (hop i j))
  have hh (a : ℂ) : -(a * Complex.I * (a * Complex.I)) = a*a := by
    rw [mul_mul_mul_comm,Complex.I_mul_I]; ring
  simp only [hh] at h'
  simp only [flow,map_sum,cx_smul,Pi.mul_apply,Complex.ofReal_mul]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => h' i j

end DirtyBH.Optics
