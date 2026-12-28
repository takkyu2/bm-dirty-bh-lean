module

public import DirtyBH.Moment

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Spectral

open scoped NNReal

abbrev K := Set.Icc (0:ℝ) 1

def pw (u : ℝ≥0) : C(K,ℝ) where
  toFun y := (y.val:ℝ) ^ (u:ℝ)
  continuous_toFun := continuous_iff_continuousAt.mpr fun _y =>
    (Real.continuousAt_rpow_const _ _ (Or.inr u.property)).comp
      continuous_subtype_val.continuousAt

def Positive (f : ℝ → ℝ) : Prop :=
  ∀ (s : Finset ℝ≥0) (c : ℝ≥0 → ℝ), (∀ y : K, 0 ≤ ∑ u ∈ s, c u * pw u y) →
    0 ≤ ∑ u ∈ s, c u * f (u:ℝ)

theorem unit_measure {f : ℝ → ℝ} (h : Positive f) :
    ∃ A : Measure K, IsFiniteMeasure A ∧ ∀ u : ℝ≥0, f u = ∫ y, pw u y ∂A := by
  let L := Finsupp.linearCombination ℝ pw
  let S := Finsupp.linearCombination ℝ (fun u : ℝ≥0 => f (u:ℝ))
  have he : L (Finsupp.single 0 1) = 1 := by
    ext y
    simp [L,pw]
  have hp (v) (hv : 0 ≤ L v) : 0 ≤ S v := by
    simp only [S,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
    apply h
    intro y
    have hx : 0 ≤ L v y := hv y
    simpa only [L,Finsupp.linearCombination_apply,Finsupp.sum,ContinuousMap.sum_apply,
      ContinuousMap.smul_apply,smul_eq_mul] using hx
  obtain ⟨A,hA,hf⟩ := represent L S _ he hp
  refine ⟨A,hA,fun u => ?_⟩
  simpa [S,L] using hf (Finsupp.single u 1)

theorem point {d : ℝ} (hd : 0 ≤ d) : Positive (fun u => Real.exp (-d*u)) := by
  intro s c hc
  let y : K := ⟨Real.exp (-d),(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  simpa only [Real.exp_mul,pw,ContinuousMap.coe_mk,y] using hc y

theorem pos_sum {α : Type} [Fintype α] {w : α → ℝ} {f : α → ℝ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < w i → Positive (f i)) :
    Positive (fun u => ∑ i, w i * f i u) := by
  intro s c hc
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_nonneg fun i _ => ?_
  simp_rw [mul_left_comm (c _) (w i)]
  rw [← Finset.mul_sum]
  rcases (hw i).eq_or_lt with hi|hi
  · rw [← hi,zero_mul]
  · exact mul_nonneg hi.le (hp i hi s c hc)

theorem pos_integral {α : Type} [MeasurableSpace α] {A : Measure α} {f : α → ℝ → ℝ}
    (hf : ∀ u, 0 ≤ u → Integrable (fun x => f x u) A) (hp : ∀ x, Positive (f x)) :
    Positive (fun u => ∫ x, f x u ∂A) := by
  intro s c hc
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum s (f := fun i x => c i * f x i) fun i _ => (hf i i.property).const_mul (c i)]
  exact integral_nonneg fun x => hp x s c hc

theorem pos_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hl : ∀ u, 0 ≤ u → Tendsto (fun n => f n u) atTop (𝓝 (g u))) (hp : ∀ n, Positive (f n)) :
    Positive g := by
  intro s c hc
  exact ge_of_tendsto (tendsto_finsetSum s fun i _ => (hl i i.property).const_mul (c i))
    (Eventually.of_forall fun n => hp n s c hc)

end DirtyBH.Spectral
