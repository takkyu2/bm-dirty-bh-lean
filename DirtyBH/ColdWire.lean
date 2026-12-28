module

public import DirtyBH.GapTail

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {A D : Mat I} {v : I → ℝ} {E u : ℝ}

def permitted (A : Mat I) := Apply univ (A ⊗ₖ A) 0

theorem permitted.one : permitted (1 : Mat I) := by
  simpa [permitted] using (Apply.one (univ : Finset I))

theorem permitted.scale {x : ℝ} (h : permitted A) : permitted (x • A) := by
  have hh := Apply.scale (sq_nonneg x) h
  simp only [smul_zero] at hh
  have he : (x • A) ⊗ₖ (x • A) = x^2 • (A ⊗ₖ A) := by
    ext m n
    simp [kroneckerMap_apply]
    ring
  rw [permitted,he]
  exact hh

theorem permitted.lim {F : ℕ → Mat I} (h : ∀ n, permitted (F n))
    (hf : Tendsto F atTop (𝓝 A)) : permitted A := by
  have ht : Continuous (fun P : Mat I => P ⊗ₖ P) :=
    continuous_matrix fun _ _ => (continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _)
  exact Apply.limit (F := fun n => F n ⊗ₖ F n) (G := fun _ => 0) h
    ((ht.tendsto A).comp hf) tendsto_const_nhds

def hot0 (H : Mat I) (E u : ℝ) := Real.exp (u*E) • heat H u

theorem hot0_permitted (hJ : ∀ i j, 0 ≤ J i j) (v : I → ℝ) (μ E : ℝ) (hu : 0 ≤ u) :
    permitted (hot0 (ham v μ J) E u) :=
  permitted.scale (show permitted (heat (ham v μ J) u) from unmarked v μ hJ hu)

theorem hot0_form (B : Basis H) (E u : ℝ) :
    hot0 H E u = B.U.val * diagonal (fun i => Real.exp (-u*(B.e i-E))) * ↑B.U⁻¹ := by
  rw [hot0,heat_form B.form,← smul_mul_assoc,← mul_smul_comm,← diagonal_smul]
  congr 2
  apply congrArg diagonal
  funext i
  rw [Pi.smul_apply,smul_eq_mul,← Real.exp_add]
  congr 1
  ring

open scoped Classical in
def Basis.bottom (B : Basis H) (E : ℝ) :=
  B.U.val * diagonal (fun i => if B.e i = E then (1:ℝ) else 0) * ↑B.U⁻¹

theorem hot0_limit (B : Basis H) (h : ∀ i, E ≤ B.e i) :
    Tendsto (hot0 H E) atTop (𝓝 (B.bottom E)) := by
  classical
  have ht : Tendsto (fun u : ℝ => fun i => Real.exp (-u*(B.e i-E))) atTop
      (𝓝 (fun i => if B.e i = E then (1:ℝ) else 0)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rcases (h i).eq_or_lt with he|he
    · simp [he]
    simp only [he.ne',↓reduceIte]
    have h' := Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos (sub_pos.mpr he)))
    exact h'.congr fun x => by simp only [Function.comp_apply,id_eq,mul_neg,neg_mul]
  have hc : Continuous (fun f : Conf I → ℝ => diagonal f) := by
    apply continuous_matrix
    intro i j
    simp only [diagonal_apply]
    split <;> fun_prop
  have hd : Continuous (fun f : Conf I → ℝ => B.U.val * diagonal f * ↑B.U⁻¹) :=
    (continuous_const.mul hc).mul continuous_const
  exact ((hd.tendsto _).comp ht).congr fun u => (hot0_form B E u).symm

theorem Basis.permitted_bottom (B : Basis (ham v μ J)) (hJ : ∀ i j, 0 ≤ J i j)
    (h : ∀ i, E ≤ B.e i) : permitted (B.bottom E) :=
  permitted.lim (F := fun n => hot0 _ E n)
    (fun n => hot0_permitted hJ v μ E (Nat.cast_nonneg n))
    ((hot0_limit B h).comp tendsto_natCast_atTop_atTop)

end DirtyBH.Res
