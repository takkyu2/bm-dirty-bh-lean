module

public import DirtyBH.Ordinary

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {dist : I → I → ℕ} {n m d a N M L H₀ : ℕ} {x : I}
    {v X : I → ℝ} {τ b c w u K σ δ p C r : ℝ}
    {path : ℕ → I} {D : Fin (L+1) → Finset I} {P : Finset I}
    {g : Layout dist J t}

def sample (path : ℕ → I) (M : ℕ) (i : Fin (L+1)) := path (i.val*M)

structure Route (g : Layout dist J t) (path : ℕ → I) (X : I → ℝ)
    (D : Fin (L+1) → Finset I) (P : Finset I) (x : I) (τ : ℝ) (n d N M m : ℕ) where
  grounds : Grounds g D P (sample path M) τ n d N
  start : path 0 = x
  positive : 0 < L
  bonds : ∀ j, j < L*M → path j ≠ path (j+1) ∧ J (path (j+1)) (path j) = t
  positions : ∃ l, (∀ i ∈ D 0, X i ≤ l) ∧ ∀ j, j ≠ 0 → ∀ i ∈ D j, l+1 ≤ X i
  radius : ℕ → ℕ
  wide : 0 < radius 0
  space : ∀ j, radius j + len m < radius (j+1)
  reach : ∀ j, j < L → radius j + len m ≤ dist x (path (L*M))
  clear : ∀ j, j < L → ∀ z, dist x z = radius j → ∀ y ∈ ball dist z (len m), y ∉ P

theorem Route.cross (u₀ : Route g path X D P x τ n d N M m)
    (ht : 0 < t) (hu : 0 ≤ u) (hc : 0 ≤ C)
    (hC : cost t (dist x (path (L*M))) * (2*u) ≤ C)
    (hv : uniformAt dist J t μ (2*u) b m v)
    {F : ℕ} (k : P → Fin (F+1)) (j : Fin (Fintype.card I+1)) (W σ : ℝ) :
    green (ham (v + stepField W b σ D P k j) μ J) (2*u) u x (path (L*M)) ≤
      (C*Scale.rate m)^L := by
  refine green_rings g (len_pos m) ht (rate_pos m).le (by positivity) hc u₀.radius
    u₀.space u₀.reach ?_ ?_ (by rw [g.self]; exact u₀.wide) u hu (by linarith)
  · intro i hi
    have hh : u₀.radius i ≤ dist x (path (L*M)) :=
      (Nat.le_add_right _ _).trans (u₀.reach i hi)
    apply le_trans _ hC
    unfold Scale.cost cap
    gcongr
  exact fun i hi z hz => hv.apply u₀.grounds W σ k j z (u₀.clear i hi z hz)

omit [DecidableEq I] in
theorem Reach.lower {a a' : ℝ} (h : Reach I W μ t b a δ c u r w M) (ha : a' ≤ a) :
    Reach I W μ t b a' δ c u r w M where
  ht := h.ht
  hw := h.hw
  hr := h.hr
  below := h.below
  endPt := h.endPt
  time := h.time
  level := (mul_le_mul_of_nonneg_left (add_le_add_left ha _) h.time).trans h.level
  mass := h.mass
  tail := h.tail
  step := h.step

end DirtyBH.Res
