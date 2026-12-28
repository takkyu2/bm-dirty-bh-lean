module

public import DirtyBH.Resolve
public import DirtyBH.MatrixUnit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

/-- Finite sums of exponentials. Constants in this section may depend on the box. -/
def rate (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, ∀ u : ℝ, 0 ≤ u → |f u| ≤ K * Real.exp (-u*a)

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem rate.zero (b : ℝ) : rate b (fun _ => 0) :=
  ⟨0,fun _ _ => by simp⟩

theorem rate.add (h : rate a f) (k : rate a g) : rate a (fun u => f u + g u) := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨L,hL⟩ := k
  refine ⟨K+L,fun u hu => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hK u hu) (hL u hu))

theorem rate.sum {α : Type*} (s : Finset α) {F : ℝ → α → ℝ}
    (h : ∀ i ∈ s, rate a (fun u => F u i)) :
    rate a (fun u => ∑ i ∈ s, F u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact rate.zero _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem rate.mul (h : rate a f) (k : rate b g) : rate (a+b) (fun u => f u * g u) := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨L,hL⟩ := k
  refine ⟨K*L,fun u hu => ?_⟩
  rw [abs_mul,mul_add,Real.exp_add,mul_mul_mul_comm K L]
  exact mul_le_mul (hK u hu) (hL u hu) (abs_nonneg _) ((abs_nonneg _).trans (hK u hu))

theorem rate.atom {e c : ℝ} (h : c ≠ 0 → a ≤ e) :
    rate a (fun u => Real.exp (-u*e)*c) := by
  by_cases hc : c = 0
  · simp only [hc,mul_zero]; exact rate.zero _
  refine ⟨|c|,fun u hu => ?_⟩
  rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (h hc) (neg_nonpos.mpr hu))) (abs_nonneg _)

theorem rate.test (h : rate a f) (k : ∀ u : ℝ, 0 ≤ u → Real.exp (-u*b) ≤ f u) : a ≤ b := by
  by_contra! he
  obtain ⟨K,hK⟩ := h
  obtain ⟨u,hu,hl⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr he))).eventually
      (eventually_gt_atTop K))).exists
  change K < Real.exp (u*(a-b)) at hl
  have h₁ := mul_lt_mul_of_pos_right hl (Real.exp_pos (-u*a))
  rw [← Real.exp_add,show u*(a-b) + -u*a = -u*b by ring] at h₁
  exact (not_lt_of_ge ((k _ hu).trans ((le_abs_self _).trans (hK _ hu)))) h₁

variable {E G N : ℝ} {B : Basis H}

theorem Basis.jump_rot (B : Basis H) {A : Mat I} {q : ℝ} (h : jump q A)
    {i j : Conf I} (hij : rotate B.U A i j ≠ 0) : B.q i - B.q j = q := by
  rw [rotate,B.orth,Matrix.mul_apply] at hij
  obtain ⟨n,_,hn⟩ := exists_ne_zero_of_sum_ne_zero hij
  have hnj := B.sector _ _ (right_ne_zero_of_mul hn)
  have hx := left_ne_zero_of_mul hn
  rw [Matrix.mul_apply] at hx
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero hx
  rw [← hnj,← B.sector m i (left_ne_zero_of_mul hm)]
  exact h _ _ (right_ne_zero_of_mul hm)

def tr2 (H X Y : Mat I) (u : ℝ) := trace (heat H u * X * heat H u * Y)

theorem Basis.lines (B : Basis H) (X Y : Mat I) (u : ℝ) :
    tr2 H X Y u = ∑ i, ∑ j, Real.exp (-u*(B.e i+B.e j)) *
      (rotate B.U X i j * rotate B.U Y j i) := by
  rw [tr2,mul_assoc,mul_assoc,trace_form B.form]
  refine sum_congr rfl fun i _ => ?_
  change Real.exp _ * rotate _ _ i i = _
  rw [rotate_mul,rotate_mul,rotate_heat B.form,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [diagonal_mul,mul_add,Real.exp_add]
  ring

/-- Except for a single number sector all energies start at least G above E. -/
def charged (B : Basis H) (E N G : ℝ) : Prop :=
  (∀ i, E ≤ B.e i) ∧ ∀ i, B.q i ≠ N → E + G ≤ B.e i

theorem charged.decay (h : charged B E N G) (X Y : Mat I) :
    rate (2*E) (tr2 H X Y) := by
  rw [funext (B.lines X Y)]
  refine rate.sum _ fun i _ => rate.sum _ fun j _ => rate.atom fun _ => ?_
  linarith [h.1 i,h.1 j]

theorem charged.decay_one (h : charged B E N G) {Y : Mat I} (X : Mat I) (hy : jump 1 Y) :
    rate (2*E+G) (tr2 H X Y) := by
  rw [funext (B.lines X Y)]
  refine rate.sum _ fun i _ => rate.sum _ fun j _ => rate.atom fun hj => ?_
  have hd := B.jump_rot hy (right_ne_zero_of_mul hj)
  by_cases hq : B.q i = N
  · have h' : B.q j ≠ N := by linarith
    linarith [h.2 j h',h.1 i]
  · linarith [h.2 i hq,h.1 j]

theorem charged.twin (h : charged B E N G) {P Q : Mat I} (X Y : Mat I) (hq : jump 1 Q) :
    rate (4*E+G) (fun u => trace
      (hot H H u * (X ⊗ₖ Y * (hot H H u * (P ⊗ₖ Q))))) := by
  simp only [hot,← mul_kronecker_mul,trace_kronecker,← mul_assoc]
  rw [show 4*E+G = 2*E+(2*E+G) by ring]
  exact (h.decay X P).mul (h.decay_one Y hq)

end DirtyBH.Res
