module

public import DirtyBH.Wick

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire

open Function
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {K : Mat I} {a b c u : ℝ} {D : Finset I}


theorem Switch.all4 {f g : Fn} (h : Switch {0,1,2,3} f g)
    (hf : Local {0,1,2,3} f) (hg : Local {0,1,2,3} g) :
    |f (quad true false true false) - f (quad false true false true)| ≤
      g (quad false false true false) + g (quad true false false false) +
      g (quad false false false true) + g (quad false true false false) := by
  let s : Ports := {0,1,2,3}
  let c := quad true false true false
  let k := quad false true false true
  have hc : excess s c = 0 := by norm_num [excess,s,c,quad]
  have hk : excess s k = 0 := by norm_num [excess,s,k,quad]
  have h₁ : f c ≤ cost s s f g c := h.bound s Subset.rfl c hc.ge
  have h₂ : f k ≤ cost s s f g k := h.bound s Subset.rfl k hk.ge
  have tc : f (turn s c) = f k := by apply hf; simp [turn,c,k,s,quad]
  have tk : f (turn s k) = f c := by apply hf; simp [turn,c,k,s,quad]
  have e₀ : g (update c 0 false) = g (quad false false true false) := by apply hg; simp [c,quad]
  have e₁ : g (update k 1 false) = g (quad false false false true) := by apply hg; simp [k,quad]
  have e₂ : g (update c 2 false) = g (quad true false false false) := by apply hg; simp [c,quad]
  have e₃ : g (update k 3 false) = g (quad false true false false) := by apply hg; simp [k,quad]
  have ha := h.mark (quad false false true false)
  have hb := h.mark (quad true false false false)
  have hd := h.mark (quad false false false true)
  have he := h.mark (quad false true false false)
  simp only [cost,hc,hk,↓reduceIte,tc,tk,fee,show s \ s = ∅ by simp,sum_empty,add_zero] at h₁ h₂
  have p : c 0 = true := rfl
  have q : c 1 = false := rfl
  have a : c 2 = true := rfl
  have b : c 3 = false := rfl
  have p' : k 0 = false := rfl
  have q' : k 1 = true := rfl
  have a' : k 2 = false := rfl
  have b' : k 3 = true := rfl
  unfold s at h₁ h₂
  simp only [sum_insert (by simp : (0:ℕ) ∉ ({1,2,3}:Ports)),
    sum_insert (by simp : (1:ℕ) ∉ ({2,3}:Ports)),sum_insert (by simp : (2:ℕ) ∉ ({3}:Ports)),
    sum_singleton,p,q,a,b,p',q',a',b',e₀,e₁,e₂,e₃,↓reduceIte,Bool.false_eq_true,
    zero_add,add_zero] at h₁ h₂
  change |f c - f k| ≤ _
  rw [abs_le]
  constructor <;> linarith

def edgeMark (H K : Mat I) (M : Twin I) (β u : ℝ) (A B : Twin I) :=
  trace (hot H K (β-u) * A * markTime H K M u * B) +
    trace (markTime H K M (β-u) * A * hot H K u * B)

def dual (k l : I) := (lower l) ⊗ₖ (lower k)ᵀ

theorem edge_flip (H K : Mat I) (M : Twin I) (β u : ℝ) (A B : Twin I) :
    edgeMark H K M β u A B = edgeMark H K M β (β-u) B A := by
  rw [edgeMark,edgeMark,sub_sub_cancel,
    mul_assoc _ (markTime H K M u) B,mul_assoc _ (hot H K u) B,
    mul_assoc _ (markTime H K M (β-u)) A,mul_assoc _ (hot H K (β-u)) A,
    trace_mul_comm (hot H K (β-u) * A),trace_mul_comm (markTime H K M (β-u) * A),add_comm]


theorem cross_four {M : Twin I} {i j k l : I} (hi : i ∈ D) (hj : j ∈ D)
    (hk : k ∈ D) (hl : l ∈ D)
    (hu : Apply D (hot H K u) (markTime H K M u))
    (hv : Apply D (hot H K (β-u)) (markTime H K M (β-u))) :
    |stitched H K β u (first (hop i j)) (first (hop k l)) -
      stitched H K β u (other (hop i j)) (other (hop k l))| ≤
      edgeMark H K M β u (first (hop i j)) (dual k l) +
      edgeMark H K M β (β-u) (first (hop k l)) (dual i j) +
      edgeMark H K M β u (other (hop i j)) (dual k l) +
      edgeMark H K M β (β-u) (other (hop k l)) (dual i j) := by
  have h₁ : Stable D {1} (fun c => choose false l (c 1)) 0 := by
    simpa using! (Stable.one D).left (choose_probe hl false 1) (by simp)
  have h₀ := hu (h₁.left (choose_probe hk true 0) (by simp))
  have h₃ := h₀.left (choose_probe hj false 3) (by simp)
  have h₂ := hv (h₃.left (choose_probe hi true 2) (by simp))
  rw [show ({2} ∪ ({3} ∪ ({0} ∪ {1})) : Ports) = {0,1,2,3} by ext; simp; tauto] at h₂
  have hh := h₂.out.switch.all4 (fun c d e => congrArg trace (h₂.loc c d e))
    (fun c d e => congrArg trace (h₂.loc' c d e))
  rw [← edge_flip H K M β u (dual i j) (first (hop k l)),
    ← edge_flip H K M β u (dual i j) (other (hop k l))]
  have e (a b : Mat I) : first a * first b = first (a*b) := by simp [first,← mul_kronecker_mul]
  have g (a b : Mat I) : other a * other b = other (a*b) := by simp [other,← mul_kronecker_mul]
  have h (m n : I) : other ((lower m)ᵀ) * first (lower n) = dual m n := by
    simp [other,first,dual,← mul_kronecker_mul]
  have r (a b : Mat I) (X : Twin I) : first a * (first b * X) = first (a*b) * X :=
    by rw [← mul_assoc,e]
  have s (a b : Mat I) (X : Twin I) : other a * (other b * X) = other (a*b) * X :=
    by rw [← mul_assoc,g]
  have z (m n : I) (X : Twin I) : other ((lower m)ᵀ) * (first (lower n) * X) = dual m n * X :=
    by rw [← mul_assoc,h]
  simp [same,choose,tool,quad,e,g,h,r,s,z,trace_add] at hh
  simpa only [stitched,edgeMark,mul_assoc,hop] using hh

end DirtyBH.Wire
