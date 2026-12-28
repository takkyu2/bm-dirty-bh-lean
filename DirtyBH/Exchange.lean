module

public import DirtyBH.Rate

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Function

variable {E G N : ℝ} {B : Basis H} {s r : Ports} {X Y : Paint → Twin I}

def bulk (H : Mat I) (X Y : Paint → Twin I) (u : ℝ) : Fn :=
  fun c => trace (hot H H u * (Y c * (hot H H u * X c)))

theorem switch_bulk (hx : Probe univ s X) (hy : Probe univ r Y)
    (hr : Disjoint r s) {u : ℝ} (hh : Apply univ (hot H H u) 0) :
    Switch (r ∪ s) (bulk H X Y u) 0 := by
  have hf : Stable univ s X 0 := by
    simpa using! (Stable.one univ).left hx (disjoint_empty_right _)
  have he := hh ((hh hf).left hy hr)
  have hz : same (0 : Twin I) = 0 := rfl
  simp only [hz,mul_zero,zero_mul,add_zero] at he
  have ha := he.out.switch
  simp only [Pi.zero_apply,trace_zero] at ha
  exact ha

theorem excess_drop {i : ℕ} (hi : i ∈ s) {c : Paint} (hc : c i = true) :
    excess s (update c i false) = excess s c - 2 := by
  have h := excess_update (s.erase i) c (notMem_erase i s) false
  unfold excess at *
  rw [← add_sum_erase _ (fun j => if update c i false j then (1:ℤ) else -1) hi,
    ← add_sum_erase _ (fun j => if c j then (1:ℤ) else -1) hi,h,update_self,hc]
  simp only [Bool.false_eq_true,↓reduceIte]
  omega

theorem charged.fees (h : charged B E N G) {c z : Paint}
    (hez : excess s z = excess s c)
    (hx : ∀ p, ∃ P Q : Mat I, X p = P ⊗ₖ Q ∧ jump (((excess s c:ℝ) - excess s p)/2) Q)
    (hy : ∀ p, ∃ P Q : Mat I, Y p = P ⊗ₖ Q) (r : Ports) :
    rate (4*E+G) (fun u => ∑ i ∈ s, fee (r ∪ s) s (bulk H X Y u) 0 z i) := by
  refine rate.sum _ fun i hi => ?_
  cases hp : z i
  · simp only [fee,hp,Bool.false_eq_true,↓reduceIte]
    exact rate.zero _
  simp only [fee,hp,↓reduceIte,Pi.zero_apply,zero_add]
  refine rate.sum _ fun j hj => ?_
  cases hq : z j
  · simp only [Bool.false_eq_true,↓reduceIte]
    let p := update (update z i false) j true
    have he : excess s p = excess s c - 2 := by
      rw [show p = _ from (rfl : p = update (update z i false) j true),
        excess_update s _ (mem_sdiff.mp hj).2,excess_drop hi hp,hez]
    obtain ⟨P,Q,hx',hq'⟩ := hx p
    obtain ⟨A,D,hy'⟩ := hy p
    rw [he,Int.cast_sub,Int.cast_ofNat,show ((excess s c:ℝ) - (excess s c - 2))/2=1 by ring] at hq'
    change rate _ (fun u => bulk H X Y u p)
    simp only [bulk,hy',hx']
    exact h.twin A D hq'
  · simp only [↓reduceIte]
    exact rate.zero _

def dominated (a : ℝ) (f : ℝ → ℝ) := ∃ g : ℝ → ℝ, rate a g ∧ ∀ u, 0 ≤ u → f u ≤ g u

theorem dominated.sum {α : Type*} (s : Finset α) {a : ℝ} {F : ℝ → α → ℝ}
    (hf : ∀ i, dominated a (fun u => F u i)) :
    dominated a (fun u => ∑ i ∈ s, F u i) := by
  unfold dominated at hf
  choose g hg h using hf
  exact ⟨fun u => ∑ i ∈ s, g i u,rate.sum s (fun i _ => hg i),fun u hu =>
    sum_le_sum fun i _ => h i u hu⟩

end DirtyBH.Res
