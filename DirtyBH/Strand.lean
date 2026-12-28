module

public import DirtyBH.ColdWire

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {A B C D : Mat I} {s : Ports} {X : Paint → Twin I}

def legAt (i : I) (n : ℕ) (z : Paint) := choose (decide (n % 2 = 0)) i (z n)

theorem extend {n : ℕ} (hn : n ∉ s) (h : Stable univ s X 0)
    (ha : permitted A) (i : I) :
    Stable univ (insert n s) (same (A ⊗ₖ A) * (legAt i n * X)) 0 := by
  have h' := ha (h.left (choose_probe (mem_univ i) (decide (n % 2 = 0)) n)
    (disjoint_singleton_left.mpr hn))
  have hz : same (0 : Twin I) = 0 := rfl
  simpa only [singleton_union,hz,zero_mul,mul_zero,add_zero] using! h'

def braid (A B C D : Mat I) (i : I) (a b c d : ℕ) : Fn :=
  fun z => trace ((A ⊗ₖ A) * (legAt i a z * ((B ⊗ₖ B) * (legAt i b z *
    ((C ⊗ₖ C) * (legAt i c z * ((D ⊗ₖ D) * legAt i d z)))))))

theorem switched (ha : permitted A) (hb : permitted B) (hc : permitted C)
    (hd : permitted D) (i : I) (a b c d : ℕ)
    (h₁ : a ∉ ({b,c,d} : Ports)) (h₂ : b ∉ ({c,d} : Ports)) (h₃ : c ≠ d)
    (he : ({a,b,c,d} : Ports) = {0,1,2,3}) :
    let f := braid A B C D i a b c d
    |f (quad true false true false) - f (quad false true true false)| ≤
      f (quad false false true true) := by
  have h := extend h₁ (extend h₂ (extend (by simpa using h₃)
    (extend (n := d) (by simp) (Stable.one _) hd i) hc i) hb i) ha i
  rw [he,mul_one] at h
  have h' := h.out.switch
  simp only [Pi.zero_apply,trace_zero] at h'
  exact Switch.four (f := braid A B C D i a b c d) h'
    (fun _ _ hs => congrArg trace (h.loc _ _ hs))

variable {P T : Mat I}

theorem tr_drop (h : T*P = P) (A : Mat I) : trace (P*A*T) = trace (P*A) := by
  rw [trace_mul_cycle,h]

theorem tr_dup (h : T*P = P) (A B C : Mat I) :
    trace (P*A*B*C*T) = trace (P*A*B*C) := by
  rw [mul_assoc P A B,mul_assoc P (A*B) C,tr_drop h]


set_option maxHeartbeats 500000 in
theorem pt_1 (hp : permitted P) (ht : permitted T) (he : P*P = P)
    (ha : P*T = P) (hb : T*P = P) (i : I) :
    let L := lower i
    let R := Lᵀ
    |trace (P*L*P*R*L*T*R) * trace P -
      trace (P*L*T*R) * trace (P*L*P*R)| ≤ trace (P*L*P*R) * trace (P*R*L) := by
  have h := switched hp hp permitted.one ht i 1 0 3 2 (by simp) (by simp) (by decide) (by decide)
  simp [braid,legAt,quad,choose,tool,first,other,← mul_kronecker_mul,trace_kronecker,
    ← mul_assoc,he,ha] at h
  rw [tr_dup hb,mul_assoc P (lower i)ᵀ (lower i),tr_drop hb] at h
  simpa only [mul_assoc] using h

set_option maxHeartbeats 500000 in
theorem pt_0 (hp : permitted P) (ht : permitted T) (he : P*P = P)
    (ha : P*T = P) (hb : T*P = P) (i : I) :
    let L := lower i
    let R := Lᵀ
    |trace (P*L*P*R*T*R*L) * trace P -
      trace (P*R*T*L) * trace (P*L*P*R)| ≤ trace (P*L*P*R) * trace (P*R*L) := by
  have h := switched hp hp ht permitted.one i 1 2 0 3 (by simp) (by simp) (by decide) (by decide)
  simp [braid,legAt,quad,choose,tool,first,other,← mul_kronecker_mul,trace_kronecker,
    ← mul_assoc,he,ha] at h
  rw [tr_dup hb] at h
  exact h

set_option maxHeartbeats 500000 in
theorem pt_g (hp : permitted P) (ht : permitted T) (he : P*P = P)
    (ha : P*T = P) (hb : T*P = P) (i : I) :
    let L := lower i
    let R := Lᵀ
    |trace (P*L*T*R*P*L*T*R) * trace P -
      trace (P*L*T*R) * trace (P*L*T*R)| ≤ trace (P*L*P*R) * trace (P*L*P*R) := by
  have h := switched hp ht hp ht i 1 0 3 2 (by simp) (by simp) (by decide) (by decide)
  simp [braid,legAt,quad,choose,tool,first,other,← mul_kronecker_mul,trace_kronecker,
    ← mul_assoc,he,ha,hb] at h
  rw [tr_dup he,tr_dup hb,mul_assoc (P * (lower i)ᵀ),
    trace_mul_comm (P * (lower i)ᵀ) (P * lower i),← mul_assoc] at h
  exact h

end DirtyBH.Res
