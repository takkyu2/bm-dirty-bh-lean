module

public import DirtyBH.Cut

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open Function

def quad (a b c d : Bool) : Paint :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem Switch.four {f : Fn} (h : Switch {0,1,2,3} f 0)
    (hf : Local {0,1,2,3} f) :
    |f (quad true false true false) - f (quad false true true false)| ≤
      f (quad false false true true) := by
  let s : Ports := {0,1,2,3}
  let d : Ports := {0,1}
  let c := quad true false true false
  let k := quad false true true false
  let r := quad false false true true
  have hd : d ⊆ s := by simp [d,s]
  have he : s \ d = {2,3} := by ext i; simp [s,d]; omega
  have hc : excess d c = 0 := by norm_num [excess,d,c,quad]
  have hk : excess d k = 0 := by norm_num [excess,d,k,quad]
  have h₁ : f c ≤ cost s d f 0 c := h.bound d hd c hc.ge
  have h₂ : f k ≤ cost s d f 0 k := h.bound d hd k hk.ge
  have tc : f (turn d c) = f k := by apply hf; simp [turn,c,k,d,quad]
  have tk : f (turn d k) = f c := by apply hf; simp [turn,c,k,d,quad]
  have rc : f (update (update c 0 false) 3 true) = f r := by apply hf; simp [c,r,quad]
  have rk : f (update (update k 1 false) 3 true) = f r := by apply hf; simp [k,r,quad]
  simp only [cost,hc,hk,↓reduceIte,tc,tk,fee,he] at h₁ h₂
  have p : c 0 = true := rfl
  have q : c 1 = false := rfl
  have a : c 2 = true := rfl
  have b : c 3 = false := rfl
  have p' : k 0 = false := rfl
  have q' : k 1 = true := rfl
  have a' : k 2 = true := rfl
  have b' : k 3 = false := rfl
  unfold d at h₁ h₂
  simp only [sum_insert (by simp : (0:ℕ) ∉ ({1}:Ports)),sum_insert (by simp : (2:ℕ) ∉ ({3}:Ports)),
    sum_singleton,p,q,a,b,p',q',a',b',rc,rk,Pi.zero_apply,↓reduceIte,Bool.false_eq_true,
    zero_add,add_zero] at h₁ h₂
  change |f c - f k| ≤ f r
  rw [abs_le]
  constructor <;> linarith

variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ} {H : Mat I} {β u : ℝ}

theorem unmarked (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ u) :
    Apply univ (hot (ham v μ J) (ham v μ J) u) 0 := by
  have he : restrictJ univ J = J := by ext; simp [restrictJ]
  have hz : mark univ J = 0 := by simp [mark]
  have h := thermal (D := univ) v μ J hJ hu
  simp only [he,hz,markTime,mul_zero,zero_mul,intervalIntegral.integral_zero] at h
  exact h

def fourWeight (H : Mat I) (β u : ℝ) (i j k l : I) : Fn := fun c =>
  trace (hot H H (β-u) * (choose true i (c 2) * (choose false j (c 3) *
    (hot H H u * (choose true k (c 0) * choose false l (c 1))))))

theorem four_switch (hu : Apply univ (hot H H u) 0)
    (hv : Apply univ (hot H H (β-u)) 0) (i j k l : I) :
    let f := fourWeight H β u i j k l
    |f (quad true false true false) - f (quad false true true false)| ≤
      f (quad false false true true) := by
  have h₁ : Stable univ {1} (fun c => choose false l (c 1)) 0 := by
    simpa using! (Stable.one univ).left (choose_probe (mem_univ l) false 1) (by simp)
  have h₀ := hu (h₁.left (choose_probe (mem_univ k) true 0) (by simp))
  have h₃ := h₀.left (choose_probe (mem_univ j) false 3) (by simp)
  have h₂ := hv (h₃.left (choose_probe (mem_univ i) true 2) (by simp))
  rw [show ({2} ∪ ({3} ∪ ({0} ∪ {1})) : Ports) = {0,1,2,3} by ext; simp; tauto] at h₂
  have hz : same (0 : Twin I) = 0 := rfl
  simp only [hz,mul_zero,zero_mul,add_zero] at h₂
  have hh := h₂.out.switch
  simp only [Pi.zero_apply,trace_zero] at hh
  exact Switch.four (f := fourWeight H β u i j k l) hh
    (fun c d e => congrArg trace (h₂.loc c d e))

def rawPair (H : Mat I) (β u : ℝ) (i j k l : I) :=
  trace (heat H (β-u) * hop i j * heat H u * hop k l)

theorem four_expand (H : Mat I) (β u : ℝ) (i j k l : I) :
    let f := fourWeight H β u i j k l
    f (quad true false true false) = rawPair H β u i j k l * part H β ∧
    f (quad false true true false) =
      trace (heat H β * hop i j) * trace (heat H β * hop k l) ∧
    f (quad false false true true) = rawG H β (β-u) i l * rawG H β u k j := by
  dsimp only
  have h : heat H (β-u) * heat H u = heat H β := by rw [heat_mul,sub_add_cancel]
  have h' : heat H u * heat H (β-u) = heat H β := by rw [heat_mul,add_sub_cancel]
  constructor
  · simp [fourWeight,quad,choose,tool,hot,first,← mul_kronecker_mul,trace_kronecker,rawPair,
      part,hop,h,mul_assoc]
  constructor
  · simp [fourWeight,quad,choose,tool,hot,first,other,← mul_kronecker_mul,trace_kronecker,
      hop,← mul_assoc,h]
    left
    rw [trace_mul_cycle _ _ (heat H u),← mul_assoc,h']
  · simp [fourWeight,quad,choose,tool,hot,first,other,← mul_kronecker_mul,trace_kronecker,
      rawG,sub_sub_cancel,← mul_assoc]
    left
    rw [trace_mul_comm _ (lower l),← mul_assoc,← mul_assoc,trace_mul_cycle _ _ (heat H u),← mul_assoc]

theorem quad_cut (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hu : 0 ≤ u) (hb : u ≤ β) (i j k l : I) :
    let H := ham v μ J
    |rawPair H β u i j k l * part H β -
      trace (heat H β * hop i j) * trace (heat H β * hop k l)| ≤
      rawG H β (β-u) i l * rawG H β u k j := by
  have h := four_switch (β := β) (unmarked v μ hJ hu) (unmarked v μ hJ (sub_nonneg.mpr hb))
    i j k l
  obtain ⟨ha,hb,hc⟩ := four_expand (ham v μ J) β u i j k l
  dsimp only at h
  rw [ha,hb,hc] at h
  exact h

end DirtyBH.Wire
