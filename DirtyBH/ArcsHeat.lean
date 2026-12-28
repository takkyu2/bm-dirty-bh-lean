module

public import DirtyBH.Stitch

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open NormedSpace intervalIntegral
open scoped Matrix.Norms.Operator
variable {I : Type} [Fintype I] [DecidableEq I]

theorem heat_mul (H : Mat I) (s t : ℝ) : heat H s * heat H t = heat H (s+t) := by
  unfold heat
  rw [neg_add,add_smul]
  exact (Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _)).symm

theorem heat_cont (H : Mat I) : Continuous (heat H) :=
  (exp_cont H).comp continuous_neg

theorem raw_cont (H : Mat I) (β : ℝ) (x y : I) : Continuous fun u => rawG H β u x y :=
  (((((heat_cont H).comp (continuous_const.sub continuous_id)).mul
    continuous_const).mul (heat_cont H)).mul continuous_const).matrix_trace

theorem hot_cont (H K : Mat I) : Continuous (hot H K) := by
  apply continuous_matrix
  intro i j
  exact ((heat_cont H).matrix_elem i.1 j.1).mul ((heat_cont K).matrix_elem i.2 j.2)

def traceTest (L R : Twin I) : Twin I →L[ℝ] ℝ where
  toFun X := trace (L * X * R)
  map_add' _ _ := by simp [mul_add,add_mul]
  map_smul' _ _ := by simp
  cont := ((continuous_const.mul continuous_id).mul continuous_const).matrix_trace

theorem mark_eval (H K : Mat I) (L R B : Twin I) (u : ℝ) :
    trace (L * markTime H K B u * R) =
      ∫ s in (0:ℝ)..u, trace (L * (hot H K (u-s) * B * hot H K s) * R) := by
  have h : Continuous fun s => hot H K (u-s) * B * hot H K s :=
    (((hot_cont H K).comp (continuous_const.sub continuous_id)).mul continuous_const).mul
      (hot_cont H K)
  exact ((traceTest L R).intervalIntegral_comp_comm (h.intervalIntegrable 0 u)).symm

theorem first_arc (H K : Mat I) (β u s : ℝ) (x y i j : I) :
    trace (hot H K (β-u) * first (lower y) *
      (hot H K (u-s) * ((lower i)ᵀ ⊗ₖ lower j) * hot H K s) * other ((lower x)ᵀ)) =
    rawG K β s x j * rawG H β (u-s) i y := by
  simp only [hot,first,other,← mul_kronecker_mul,mul_one,trace_kronecker]
  rw [mul_comm]
  congr 1
  · rw [← mul_assoc,← mul_assoc,heat_mul,show β-u+(u-s) = β-s by ring]
    rfl
  · rw [← mul_assoc,Matrix.trace_mul_comm,← mul_assoc,← mul_assoc,← mul_assoc,heat_mul,
      show s+(β-u) = β-(u-s) by ring]
    rfl

theorem second_arc (H K : Mat I) (β u s : ℝ) (x y i j : I) :
    trace (1 * (hot H K (β-u-s) * ((lower i)ᵀ ⊗ₖ lower j) * hot H K s) *
      (first (lower y) * hot H K u * other ((lower x)ᵀ))) =
    rawG K β (s+u) x j * rawG H β (β-s) i y := by
  simp only [one_mul,hot,first,other,← mul_kronecker_mul,mul_one,trace_kronecker]
  rw [mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [mul_assoc,← mul_assoc (heat K s),heat_mul,show β-u-s = β-(s+u) by ring, ← mul_assoc]
    rfl
  · rw [← mul_assoc,Matrix.trace_mul_comm,← mul_assoc,← mul_assoc,← mul_assoc,heat_mul,
        show u+(β-u-s) = β-s by ring, mul_assoc _ (heat H s) (lower y),
        Matrix.trace_mul_comm, ← mul_assoc, rawG, show β-(β-s)=s by ring]

def rawConv (H K : Mat I) (β u : ℝ) (x y i j : I) :=
  (∫ s in (0:ℝ)..u, rawG K β s x j * rawG H β (u-s) i y) +
  (∫ s in (0:ℝ)..β-u, rawG K β (s+u) x j * rawG H β (β-s) i y)

theorem expand_pair (H K : Mat I) (β u : ℝ) (x y i j : I) :
    crossing H K ((lower i)ᵀ ⊗ₖ lower j) β u x y = rawConv H K β u x y i j := by
  unfold crossing rawConv
  rw [mark_eval]
  congr 1
  · simp_rw [first_arc]
  · have h := mark_eval H K 1 (first (lower y) * hot H K u * other ((lower x)ᵀ))
        ((lower i)ᵀ ⊗ₖ lower j) (β-u)
    simp_rw [second_arc] at h
    simpa only [one_mul,mul_assoc] using h

def markMap (H K : Mat I) (u : ℝ) : Twin I →ₗ[ℝ] Twin I where
  toFun B := markTime H K B u
  map_add' B C := by
    have hc (M : Twin I) : Continuous (fun s => hot H K (u-s) * M * hot H K s) :=
      (((hot_cont H K).comp (continuous_const.sub continuous_id)).mul
        continuous_const).mul (hot_cont H K)
    simp only [markTime,mul_add,add_mul]
    exact intervalIntegral.integral_add ((hc B).intervalIntegrable _ _) ((hc C).intervalIntegrable _ _)
  map_smul' r B := by
    simp only [markTime,mul_smul_comm,smul_mul_assoc,intervalIntegral.integral_smul,RingHom.id_apply]

def crossMap (H K : Mat I) (β u : ℝ) (x y : I) : Twin I →ₗ[ℝ] ℝ where
  toFun B := crossing H K B β u x y
  map_add' B C := by
    have eq (w : ℝ) : markTime H K (B+C) w = markTime H K B w + markTime H K C w :=
      map_add (markMap H K w) B C
    simp only [crossing,eq,mul_add,add_mul,trace_add]
    ring
  map_smul' r B := by
    have eq (w : ℝ) : markTime H K (r • B) w = r • markTime H K B w :=
      map_smul (markMap H K w) r B
    simp [crossing,eq,mul_add]

theorem mark_expand (H K : Mat I) (D : Finset I) (J : I → I → ℝ) (β u : ℝ) (x y : I) :
    crossing H K (mark D J) β u x y =
      ∑ i, ∑ j, if i ∉ D ∧ j ∈ D then J i j * rawConv H K β u x y i j else 0 := by
  change crossMap H K β u x y (mark D J) = _
  simp only [mark,map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rw [map_smul,smul_eq_mul]; exact congrArg (_ * ·) (expand_pair ..)
  · exact map_zero _

end DirtyBH.Wire
