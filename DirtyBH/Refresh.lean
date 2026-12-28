module

public import DirtyBH.Geometry

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

def lock (i : I) (p : ℝ) (v : I → ℝ) := Function.update v i p

theorem resample (hW : 0 < W) (i : I) :
    MeasurePreserving (fun z : ℝ × (I → ℝ) => lock i z.1 z.2)
      ((flat W).prod (iid I W)) (iid I W) := by
  let _ := flat_prob hW
  let _ := iid_prob (I := I) hW
  let f := fun z : ℝ × (I → ℝ) => lock i z.1 z.2
  have hf : Continuous f := continuous_snd.update i continuous_fst
  refine ⟨hf.measurable, (Measure.pi_eq ?_).symm⟩
  intro s hs
  let r := Function.update s i Set.univ
  have he : f ⁻¹' Set.univ.pi s = s i ×ˢ Set.univ.pi r := by
    ext z
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ_pi,f,lock]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases e : j = i
      · simp [r,e]
      · simpa [r,e] using h j
    · rintro ⟨h,k⟩ j
      by_cases e : j = i
      · subst j; simpa using h
      · simpa [r,e] using k j
  rw [Measure.map_apply hf.measurable (MeasurableSet.univ_pi hs),he,Measure.prod_prod,
    iid,Measure.pi_pi]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun i => flat W (s i)) (mem_univ i)]
  simp only [r,Function.update_self,measure_univ,one_mul]
  exact congrArg (flat W (s i) * ·) (prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1])

end DirtyBH.Pressure
