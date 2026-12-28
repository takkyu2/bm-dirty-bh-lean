module

public import DirtyBH.Propagation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {dist : I → I → ℕ} {v : I → ℝ} {B : Basis (ham v μ J)} {i j : Conf I}
    {x y : I} {d r A : ℝ} {L N : ℕ}

def jumpCost (I : Type) [Fintype I] (W μ t : ℝ) := 4 * (Fintype.card I * (W+|μ|+4*t))/t

theorem jump_nn (I : Type) [Fintype I] (hW : 0 ≤ W) (ht : 0 ≤ t) (μ : ℝ) :
    0 ≤ jumpCost I W μ t := by unfold jumpCost; positivity

theorem jump_bound (hi : stays B i d) (hj : stays B j d) (hd : 0 < d)
    (g : Layout dist J t) (hv : ∀ i, |v i| ≤ W) (hW : 0 ≤ W) (ht : 0 < t)
    (hn : x ≠ y) (he : J y x = t) :
    |source B x i j| ≤ jumpCost I W μ t * |source B y i j| := by
  let D := Fintype.card I * (W+|μ|+4*t)
  have ha (m) : diagE v μ m ≤ D := by
    refine ((le_abs_self _).trans (diag_bound hv μ m)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hh := propagate hi hj hd g.nn ha hn
  rw [he] at hh
  have h₁ : |2*D-B.e i-B.e j| ≤ 4*D := by
    have h₁ : |B.e i| ≤ D := B.energy_est i g hv hW
    have h₂ : |B.e j| ≤ D := B.energy_est j g hv hW
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]
  rw [jumpCost,div_mul_eq_mul_div,le_div_iff₀' ht]
  exact hh.trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))

theorem crawl (f : ℕ → ℝ) (ha : 0 ≤ A) (s L : ℕ)
    (h : ∀ m, s ≤ m → m < s+L → f m ≤ A*f (m+1)) :
    f s ≤ A^L * f (s+L) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,← Nat.add_assoc]
    exact (ih (fun m hm hu => h m hm (by omega))).trans (mul_le_mul_of_nonneg_left
      (h _ (by omega) (by omega)) (pow_nonneg ha _))

theorem first_hit (f : ℕ → ℝ) (ha : 0 ≤ A) (h₀ : r < f 0) (hN : f (N*L) ≤ r)
    (h : ∀ m, m < N*L → f m ≤ A*f (m+1)) :
    ∃ k, k < N ∧ f ((k+1)*L) ≤ r ∧ r < A^L*f ((k+1)*L) := by
  have hend : ∃ m, f (m*L) ≤ r := ⟨N,hN⟩
  let l := Nat.find hend
  have hl : f (l*L) ≤ r := Nat.find_spec hend
  have hn : l ≤ N := Nat.find_min' hend hN
  have hp : l ≠ 0 := by intro he; simp [he,h₀.not_ge] at hl
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [hk] at hl hn
  refine ⟨k,by omega,hl,?_⟩
  have hs := lt_of_not_ge (Nat.find_min hend (show k < l by omega))
  rw [Nat.succ_mul]
  apply hs.trans_le (crawl f ha _ _ ?_)
  intro m _ hm
  exact h m (hm.trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hn))

end DirtyBH.Res
