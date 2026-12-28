module

public import DirtyBH.SiteFloor

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {a w : I → ℝ} {R z C D u : ℝ} {x y : I} {S : Finset I}

def coreCost (t D : ℝ) (d N : ℕ) :=
  (1 + (D+5*t)*N*spanCost t D^d)/t

theorem coreCost_pos (ht : 0 < t) (hD : 0 < D) (d N : ℕ) : 0 < coreCost t D d N := by
  unfold coreCost spanCost
  positivity

theorem anchor {dist : I → I → ℕ} {d N : ℕ} (g : Layout dist J t) (ht : 0 < t)
    (hD : 0 < D) (ha : ∀ i, |a i| ≤ D) (hu : ∀ i, i ∉ S → 5*t ≤ a i)
    (hN : S.card ≤ N) (hx : ∀ i ∈ S, Reached J t x d i)
    (hn : ∀ w, 0 ≤ siteForm a J w) : Anchored a J x (coreCost t D d N) := by
  refine ⟨coreCost_pos ht hD d N,hn,fun w => ?_⟩
  have hf := hn w
  have hc : 0 ≤ spanCost t D := by unfold spanCost; positivity
  have hh : (∑ i ∈ S, w i^2) ≤ N*(spanCost t D^d*(w x^2 + siteForm a J w)) := by
    refine (sum_le_sum (g := fun _ => spanCost t D^d*(w x^2+siteForm a J w)) ?_).trans ?_
    · intro i hi
      exact (le_add_of_nonneg_right hf).trans ((hx i hi).bound ht hD g.nn
        (fun j => (le_abs_self _).trans (ha j)) hn w)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
  rw [coreCost,div_mul_eq_mul_div,le_div_iff₀ ht]
  have hb := core_mass g (fun i => (abs_le.mp (ha i)).1) hu w
  linarith only [hb,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ D+5*t),sq_nonneg (w x)]

end DirtyBH.Res
