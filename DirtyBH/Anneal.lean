module

public import DirtyBH.Grid

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Scale

open HC Wire ProbabilityTheory
variable {I : Type} [Fintype I] [DecidableEq I]
  {d : I → I → ℕ} {J : I → I → ℝ} {t W μ β a b : ℝ} {l : ℕ}

open scoped Matrix.Norms.Operator

theorem green_ct (μ u : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β) (x y : I) :
    Continuous fun v => green (ham v μ J) β u x y := by
  apply Continuous.div _ ((part_ct β).comp (ham_ct μ J)) (fun v => (part_pos v μ hJ hb).ne')
  exact (((((heat_ct (β-u)).comp (ham_ct μ J)).mul continuous_const).mul
    ((heat_ct u).comp (ham_ct μ J))).mul continuous_const).matrix_trace

theorem rare {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {E : Set Ω} {B C p : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hp : P.real E ≤ p) (hf : Integrable f P)
    (hk : ∀ v, f v ≤ C) (he : ∀ v, v ∉ E → f v ≤ B) :
    ∫ v, f v ∂P ≤ B + p*C := by
  have h := measurableSet_toMeasurable P E
  refine (integral_mono hf ((integrable_const B).add ((integrable_const C).indicator h)) ?_).trans ?_
  · intro v
    simp only [Pi.add_apply]
    by_cases hv : v ∈ toMeasurable P E
    · rw [Set.indicator_of_mem hv]
      exact (hk v).trans (le_add_of_nonneg_left hb)
    · rw [Set.indicator_of_notMem hv,add_zero]
      exact he v (fun h => hv (subset_toMeasurable _ _ h))
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const B) ((integrable_const C).indicator h),
      integral_const,probReal_univ,one_smul,integral_indicator_const _ h,smul_eq_mul,
      measureReal_def,measure_toMeasurable]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hp hc) _

theorem two_point_mean (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) (μ : ℝ) (n : ℕ) (hn : 41 ≤ n) (g : Layout d J t)
    (x y : I) (hd : len n ≤ d x y) :
    (∫ v, green (ham v μ J) β u x y ∂iid I W) ≤ rate n + fail n := by
  let _ := iid_prob (I := I) hW
  refine le_trans (rare (rate_pos n).le zero_le_one (near_wide hW ht ht' (hu.trans hb) μ n hn g x)
    (iid_int hW (green_ct μ u g.nn (hu.trans hb) x y))
    (fun v => (green_range v μ g.nn g.symm hu hb x y).2)
    (fun _ hv => outside g ht n (not_not.mp hv) hd hu hb)) ?_
  rw [mul_one]

end DirtyBH.Scale
