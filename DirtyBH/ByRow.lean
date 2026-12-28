module

public import DirtyBH.PivotMean
public import DirtyBH.Refresh

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure

variable {F G : (I → ℝ) → ℝ}

theorem by_row (hW : 0 < W) (x : I) (hf : Measurable F)
    (hp : ∀ v, 0 ≤ F v) (hg : Integrable G (iid I W))
    (h : ∀ v, Integrable (fun d => F (lock x d v)) (flat W) ∧
      (∫ d, F (lock x d v) ∂flat W) ≤ G v) :
    Integrable F (iid I W) ∧ (∫ v, F v ∂iid I W) ≤ ∫ v, G v ∂iid I W := by
  let _ := flat_prob hW
  let _ := iid_prob (I := I) hW
  let T := fun z : ℝ × (I → ℝ) => lock x z.1 z.2
  have ht := resample hW x
  have hm : Measurable (F ∘ T) := hf.comp ht.measurable
  have hh : Integrable (F ∘ T) ((flat W).prod (iid I W)) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun v => (h v).1,hg.mono' ?_ ?_⟩
    · exact (hm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
    · refine ae_of_all _ fun v => ?_
      simp only [Function.comp_apply,T,Real.norm_eq_abs,abs_of_nonneg (hp _)]
      rw [abs_of_nonneg (integral_nonneg fun _ => hp _)]
      exact (h v).2
  refine ⟨(ht.integrable_comp hf.aestronglyMeasurable).mp hh,?_⟩
  have he : (∫ z, (F ∘ T) z ∂(flat W).prod (iid I W)) = ∫ v, F v ∂iid I W := by
    have e := integral_map (μ := (flat W).prod (iid I W)) ht.measurable.aemeasurable hf.aestronglyMeasurable
    rw [ht.map_eq] at e
    exact e.symm
  rw [← he,integral_prod_symm _ hh]
  exact integral_mono hh.integral_prod_right hg fun v => (h v).2

end DirtyBH.Barrier
