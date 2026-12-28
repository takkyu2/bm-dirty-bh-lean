module

public import DirtyBH.Drain

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {D E : Finset I} {x y : I} {u w f b c : I → ℝ} {n : ℕ}

/-- A deterministic potential on the site graph, with growth allowing
a factor of 32 per lattice step in a chosen direction. -/
structure Tilt (J : I → I → ℝ) (D : Finset I) (x : I) (w : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  start : w x ≤ 4
  endPt : ∀ i ∉ D, (32:ℝ)^26 ≤ w i
  adj : ∀ i ∈ D, ∑ j ∈ mates J i, w j ≤ 39*w i

def shadow (J : I → I → ℝ) (D : Finset I) (x : I) (u : I → ℝ) :=
  solve (edgeScale J) u D.card D (drain J D) x

def high (J : I → I → ℝ) (D : Finset I) (x : I) (u : I → ℝ) :=
  (2^140:ℝ)⁻¹ < shadow J D x u

theorem Tilt.mean (h : Tilt J D x w) (hW : 0 < W) (hx : x ∈ D) :
    Integrable (fun v => frac (shadow J D x (energy W μ v))) (iid I W) ∧
    (∫ v, frac (shadow J D x (energy W μ v)) ∂iid I W) ≤ 4/32^26 := by
  let r := fun i => w i / 32^26
  let R := fun i => if i ∈ D then r i else 0
  have hr : ∀ i, 0 ≤ r i := fun _ => div_nonneg (h.nn _) (by positivity)
  have ho : ∀ i ∉ D, 1 ≤ r i := fun i hi => (one_le_div (by positivity)).mpr (h.endPt i hi)
  have hp : ∀ i, 0 ≤ R i := fun i => by unfold R; split; exact hr _; exact le_rfl
  have hs (i : I) (hi : i ∈ D) : chargeUp (edgeScale J) (drain J D) R i ≤ R i := by
    refine (frac_guard ho hr).trans ?_
    simp only [R,hi,ite_true,r,← sum_div]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_iff₀' (by norm_num)).mpr (h.adj i hi))
      (by positivity)
  have he := solve_mean (μ := μ) (n := D.card) (x := x) hW (edgeScale_nn _) (drain_nn _ _) hp hs
  exact ⟨he.1,he.2.trans (by simp only [R,hx,ite_true,r]; gcongr; exact h.start)⟩

theorem Tilt.high_prob (h : Tilt J D x w) (hW : 0 < W) (hx : x ∈ D) :
    (iid I W).real {v | high J D x (energy W μ v)} ≤ (2^23:ℝ)⁻¹ := by
  let _ := iid_prob (I := I) hW
  obtain ⟨hi,hh⟩ := h.mean (μ := μ) hW hx
  have hn (v : I → ℝ) : 0 ≤ shadow J D x (energy W μ v) :=
    solve_nn (edgeScale_nn _) (drain_nn _ _)
  have he : frac ((2^140:ℝ)⁻¹) = (2^105:ℝ)⁻¹ := by
    apply (pow_left_inj₀ (frac_nn (by positivity)) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
    rw [frac_four (by positivity)]
    norm_num
  have hp := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun v => frac_nn (hn v)) hi ((2^105:ℝ)⁻¹)).trans hh
  refine (measureReal_mono ?_).trans (((le_div_iff₀' (by positivity)).mpr hp).trans ?_)
  · intro v hv
    exact he.ge.trans (frac_mono (by positivity) (le_of_lt hv))
  · norm_num

end DirtyBH.Barrier
