module

public import DirtyBH.StaticBound

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire

open Function HC
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {K : Mat I} {a b c u : ℝ} {D : Finset I}

theorem Switch.wick {f : Fn} (h : Switch {0,1,2,3} f 0)
    (hf : Local {0,1,2,3} f) :
    f (quad true false true false) ≤
      f (quad false true true false) + f (quad false false true true) := by
  let s : Ports := {0,1,2,3}
  let c := quad true false true false
  have he : s \ {0} = {1,2,3} := by ext i; simp [s]; omega
  have hb : f c ≤ cost s {0} f 0 c := h.bound {0} (by simp) c (by norm_num [excess,c,quad])
  have h₁ : f (update (update c 0 false) 1 true) = f (quad false true true false) := by
    apply hf; simp [c,quad]
  have h₂ : f (update (update c 0 false) 3 true) = f (quad false false true true) := by
    apply hf; simp [c,quad]
  have p : c 0 = true := rfl
  have q : c 1 = false := rfl
  have a : c 2 = true := rfl
  have b : c 3 = false := rfl
  simp only [cost,fee,he,excess,sum_singleton,p,↓reduceIte,one_ne_zero,Pi.zero_apply,zero_add,
    sum_insert (by simp : (1:ℕ) ∉ ({2,3}:Ports)),sum_insert (by simp : (2:ℕ) ∉ ({3}:Ports)),
    q,a,b,Bool.false_eq_true,h₁,h₂] at hb
  exact hb

def three (H : Mat I) (a b c : ℝ) (i j q k : I) :=
  trace (heat H a * hop i j * heat H b * lower q * heat H c * (lower k)ᵀ)

def next3 (H : Mat I) (a b c : ℝ) (i j q k : I) :=
  trace (heat H a * lower q * heat H b * hop i j * heat H c * (lower k)ᵀ)

def W₁ (H : Mat I) (a b c : ℝ) (i j q k : I) : Fn := fun r =>
  trace (hot H H a * (choose true i (r 2) * (choose false j (r 3) *
    (hot H H b * (choose false q (r 1) * (hot H H c * choose true k (r 0)))))))

def W₂ (H : Mat I) (a b c : ℝ) (i j q k : I) : Fn := fun r =>
  trace (hot H H a * (choose false q (r 1) * (hot H H b *
    (choose true i (r 2) * (choose false j (r 3) * (hot H H c * choose true k (r 0)))))))

theorem switched (ha : Apply univ (hot H H a) 0) (hb : Apply univ (hot H H b) 0)
    (hc : Apply univ (hot H H c) 0) (i j q k : I) :
    let w := W₁ H a b c i j q k
    let z := W₂ H a b c i j q k
    (w (quad true false true false) ≤ w (quad false true true false) +
      w (quad false false true true)) ∧
    (z (quad true false true false) ≤ z (quad false true true false) +
      z (quad false false true true)) := by
  have h₀ : Stable univ {0} (fun r => choose true k (r 0)) 0 := by
    simpa using! (Stable.one univ).left (choose_probe (mem_univ k) true 0) (by simp)
  have h := hc h₀
  have hz : same (0 : Twin I) = 0 := rfl
  have v := hb (h.left (choose_probe (mem_univ q) false 1) (by simp))
  have w := ha ((v.left (choose_probe (mem_univ j) false 3) (by simp)).left
    (choose_probe (mem_univ i) true 2) (by simp))
  have m := hb ((h.left (choose_probe (mem_univ j) false 3) (by simp)).left
    (choose_probe (mem_univ i) true 2) (by simp))
  have z := ha (m.left (choose_probe (mem_univ q) false 1) (by simp))
  rw [show ({2} ∪ ({3} ∪ ({1} ∪ {0})) : Ports) = {0,1,2,3} by ext; simp; tauto] at w
  rw [show ({1} ∪ ({2} ∪ ({3} ∪ {0})) : Ports) = {0,1,2,3} by ext; simp; tauto] at z
  simp only [hz,mul_zero,zero_mul,add_zero] at w z
  have hw := w.out.switch
  have hz' := z.out.switch
  simp only [Pi.zero_apply,trace_zero] at hw hz'
  exact ⟨Switch.wick (f := W₁ H a b c i j q k) hw (fun _ _ e => congrArg trace (w.loc _ _ e)),
    Switch.wick (f := W₂ H a b c i j q k) hz' (fun _ _ e => congrArg trace (z.loc _ _ e))⟩


theorem expand₁ (H : Mat I) (a b c β : ℝ) (he : a+b+c = β) (i j q k : I) :
    let w := W₁ H a b c i j q k
    w (quad true false true false) = three H a b c i j q k * part H β ∧
    w (quad false true true false) = rawG H β β i j * rawG H β c k q ∧
    w (quad false false true true) = rawG H β (a+c) i q * rawG H β (b+c) k j := by
  dsimp only
  constructor
  · simp [W₁,quad,choose,tool,first,hot,← mul_kronecker_mul,trace_kronecker,part,three,
      ← mul_assoc,heat_mul,← add_assoc,he,hop]
  constructor
  · simp [W₁,quad,choose,tool,first,other,hot,← mul_kronecker_mul,trace_kronecker,rawG,
      ← mul_assoc,heat_zero,heat_mul,show β-c=a+b by linarith]
    left
    rw [trace_mul_comm _ (heat H (b+c)),← mul_assoc,← mul_assoc,heat_mul,
      show b+c+a=β by linarith,trace_mul_comm _ (lower j),← mul_assoc]
  · simp [W₁,quad,choose,tool,first,other,hot,← mul_kronecker_mul,trace_kronecker,rawG,
      ← mul_assoc,heat_mul,show β-(a+c)=b by linarith,show β-(b+c)=a by linarith]
    left
    rw [trace_mul_comm _ (heat H c),← mul_assoc,← mul_assoc,← mul_assoc,heat_mul,
      add_comm c a,mul_assoc _ (heat H b) (lower q),trace_mul_comm,← mul_assoc]

theorem expand₂ (H : Mat I) (a b c β : ℝ) (he : a+b+c = β) (i j q k : I) :
    let w := W₂ H a b c i j q k
    w (quad true false true false) = next3 H a b c i j q k * part H β ∧
    w (quad false true true false) = rawG H β β i j * rawG H β (b+c) k q ∧
    w (quad false false true true) = rawG H β b i q * rawG H β c k j := by
  dsimp only
  constructor
  · simp [W₂,quad,choose,tool,first,hot,← mul_kronecker_mul,trace_kronecker,part,next3,
      ← mul_assoc,heat_mul,← add_assoc,he,hop]
  constructor
  · simp [W₂,quad,choose,tool,first,other,hot,← mul_kronecker_mul,trace_kronecker,rawG,
      ← mul_assoc,heat_zero,heat_mul,show β-(b+c)=a by linarith]
    left
    rw [trace_mul_comm _ (heat H c),← mul_assoc,← mul_assoc,heat_mul,
      show c+(a+b)=β by linarith,trace_mul_comm _ (lower j),← mul_assoc]
  · simp [W₂,quad,choose,tool,first,other,hot,← mul_kronecker_mul,trace_kronecker,rawG,
      ← mul_assoc,heat_mul,show β-b=a+c by linarith,show β-c=a+b by linarith]
    left
    rw [trace_mul_comm _ (heat H c),← mul_assoc,← mul_assoc,← mul_assoc,heat_mul,add_comm c a]


theorem wick_bound (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : a+b+c = β) (i j q k : I) :
    let H := ham v μ J
    three H a b c i j q k ≤ rawG H β c k q + rawG H β (a+c) i q ∧
    next3 H a b c i j q k ≤ rawG H β (b+c) k q + rawG H β b i q := by
  intro H
  obtain ⟨h₁,h₂⟩ := switched (unmarked v μ hJ ha) (unmarked v μ hJ hb) (unmarked v μ hJ hc) i j q k
  obtain ⟨e,f,g⟩ := expand₁ H a b c β he i j q k
  obtain ⟨e',f',g'⟩ := expand₂ H a b c β he i j q k
  rw [e,f,g] at h₁
  rw [e',f',g'] at h₂
  have hl := ham_symm v μ hs
  have hp := part_pos v μ hJ (show 0 ≤ β by linarith)
  have ht := raw_bound hl (show 0 ≤ β by linarith) le_rfl i j
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [add_mul,mul_comm (rawG _ _ c _ _)]
    exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_right ht (raw_nn v μ hJ hc (by linarith) _ _))
      (mul_le_mul_of_nonneg_left (raw_bound hl (by linarith) (by linarith) _ _)
        (raw_nn v μ hJ (by linarith) (by linarith) _ _)))
  · apply le_of_mul_le_mul_right _ hp
    rw [add_mul,mul_comm (rawG _ _ (b+c) _ _)]
    exact h₂.trans (add_le_add (mul_le_mul_of_nonneg_right ht
      (raw_nn v μ hJ (by linarith) (by linarith) _ _))
      (mul_le_mul_of_nonneg_left (raw_bound hl hc (by linarith) _ _)
        (raw_nn v μ hJ hb (by linarith) _ _)))

theorem wick_short (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : a+b+c = β) (i j p l : I) :
    let H := ham v μ J
    trace (heat H a * hop i j * heat H b * (lower p)ᵀ * heat H c * lower l) ≤ 2 * part H β ∧
    trace (heat H a * (lower p)ᵀ * heat H b * hop i j * heat H c * lower l) ≤ 2 * part H β := by
  intro H
  obtain ⟨hw,hz⟩ := wick_bound v μ hJ hs hc hb ha (show c+b+a=β by linarith) j i p l
  have hh : Hᵀ = H := ham_symm v μ hs
  rw [two_mul]
  have hl (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ β) (x y) := raw_bound hh hr hr' x y
  constructor
  · rw [← trace_transpose]
    simp only [transpose_mul,transpose_transpose,heat_symm hh,
      show (hop i j)ᵀ = hop j i by simp [hop],mul_assoc]
    rw [trace_mul_comm (lower l)ᵀ]
    simp only [← mul_assoc]
    exact hz.trans (add_le_add (hl _ (by linarith) (by linarith) _ _)
      (hl _ (by linarith) (by linarith) _ _))
  · rw [← trace_transpose]
    simp only [transpose_mul,transpose_transpose,heat_symm hh,
      show (hop i j)ᵀ = hop j i by simp [hop],mul_assoc]
    rw [trace_mul_comm (lower l)ᵀ]
    simp only [← mul_assoc]
    exact hw.trans (add_le_add (hl _ (by linarith) (by linarith) _ _)
      (hl _ (by linarith) (by linarith) _ _))

end DirtyBH.Wire
