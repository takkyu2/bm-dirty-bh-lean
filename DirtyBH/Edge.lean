module

public import DirtyBH.Factor

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.HC

open Wire
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}


theorem green_symm {H : Mat I} (hH : Hᵀ = H) (β u : ℝ) (x y : I) :
    green H β u x y = green H β u y x := by
  unfold green rawG
  rw [← Matrix.trace_transpose (heat H (β-u) * lower y * heat H u * (lower x)ᵀ)]
  simp only [transpose_mul,heat_symm hH,transpose_transpose,← mul_assoc]
  rw [trace_mul_comm _ (heat H (β-u))]
  simp only [← mul_assoc]

theorem susc_symm {H : Mat I} (hH : Hᵀ = H) (β : ℝ) (x y : I) :
    susc H β x y = susc H β y x :=
  intervalIntegral.integral_congr fun u _ => green_symm hH β u x y

omit [Fintype I] in
theorem symm_restrict (D : Finset I) (hs : ∀ i j, J i j = J j i) (i j : I) :
    restrictJ D J i j = restrictJ D J j i := by simp [restrictJ,hs i j,and_comm]

variable {β u : ℝ}

theorem wrap_le (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (D : Finset I)
    (hu : 0 ≤ u) (hb : u ≤ β) (x y i j : I) :
    convolution β (fun s => green (ham v μ (restrictJ D J)) β s x j)
      (fun s => green (ham v μ J) β s i y) u ≤ susc (ham v μ (restrictJ D J)) β x j := by
  let f := fun s => green (ham v μ (restrictJ D J)) β s x j
  let g := fun s => green (ham v μ J) β s i y
  have hf : Continuous f := green_cont _ _ _ _
  have hg : Continuous g := green_cont _ _ _ _
  rw [wrap_eq hf hg hu hb]
  refine intervalIntegral.integral_mono_on (hu.trans hb) (wrap_left hf hg u _ _ _)
    (hf.intervalIntegrable _ _) ?_
  intro s h
  have hp : 0 ≤ f s := (green_range v μ (nonneg_restrict D hJ) (symm_restrict D hs)
    h.1 h.2 x j).1
  unfold wrap
  split <;> apply mul_le_of_le_one_right hp <;> apply
    (green_range v μ hJ hs _ _ i y).2 <;> linarith [h.1,h.2]

theorem edge_cut (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (D : Finset I) {x : I} (hx : x ∈ D)
    (hu : 0 ≤ u) (hb : u ≤ β) (y : I) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    |green H β u x y - (if y ∈ D then green K β u x y else 0)| ≤
      ∑ i, ∑ j, if i ∉ D ∧ j ∈ D then J i j * susc K β x j else 0 := by
  refine (normalized_cut v μ hJ D x y hx hu hb).trans ?_
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · exact mul_le_mul_of_nonneg_left (wrap_le v μ hJ hs D hu hb x y i j) (hJ i j)
  · exact le_rfl

end DirtyBH.HC
