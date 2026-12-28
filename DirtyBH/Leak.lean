module

public import DirtyBH.MarkEdges

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire

open Function
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {K : Mat I} {a b c u : ℝ} {D : Finset I}


open HC

def leak (K : Mat I) (β : ℝ) (D : Finset I) (J : I → I → ℝ) (k : I) :=
  ∑ p, ∑ q, if p ∉ D ∧ q ∈ D then J p q * susc K β k q else 0

theorem four_leak (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (D : Finset I) (hu : 0 ≤ u) (hb : u ≤ β)
    (i j k l : I) (hi : i ∈ D) (hj : j ∈ D) (hk : k ∈ D) (hl : l ∈ D) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    |paired H β u (hop i j) (hop k l) - paired K β u (hop i j) (hop k l)| ≤
      4 * (leak K β D J k + leak K β D J i) := by
  intro H K
  have ht := hu.trans hb
  have hP := nonneg_restrict D hJ
  have hps := symm_restrict D hs
  have hp : 0 < part H β := part_pos v μ hJ ht
  have hr : 0 < part K β := part_pos v μ hP ht
  have he : stitched H K β u (first (hop i j)) (first (hop k l)) =
      trace (heat H (β-u) * hop i j * heat H u * hop k l) * part K β := by
    simp [stitched,hot,first,← mul_kronecker_mul,trace_kronecker,heat_mul,part]
  have hf : stitched H K β u (other (hop i j)) (other (hop k l)) =
      part H β * trace (heat K (β-u) * hop i j * heat K u * hop k l) := by
    simp [stitched,hot,other,← mul_kronecker_mul,trace_kronecker,heat_mul,part]
  have h := cross_four hi hj hk hl (thermal v μ J hJ hu) (thermal v μ J hJ (sub_nonneg.mpr hb))
  rw [he,hf] at h
  rw [paired,paired,div_sub_div _ _ hp.ne' hr.ne',abs_div,abs_of_pos (mul_pos hp hr),
    div_le_iff₀ (mul_pos hp hr)]
  refine h.trans ?_
  simp only [edge_expand,leak,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
  split
  · have h₁ := edge_first_bound v μ hJ hs hP hu hb i j k l p q
    have h₂ := edge_first_bound v μ hJ hs hP (sub_nonneg.mpr hb)
      (by linarith : β-u ≤ β) k l i j p q
    have h₃ := edge_other_bound v μ hJ hs hP hps hu hb i j k l p q
    have h₄ := edge_other_bound v μ hJ hs hP hps (sub_nonneg.mpr hb)
      (by linarith : β-u ≤ β) k l i j p q
    refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (hJ p q))
        (mul_le_mul_of_nonneg_left h₂ (hJ p q))) (mul_le_mul_of_nonneg_left h₃ (hJ p q)))
        (mul_le_mul_of_nonneg_left h₄ (hJ p q))).trans_eq ?_
    simp only [susc,green,intervalIntegral.integral_div]
    unfold K H at *
    field_simp
    ring
  · simp

theorem link_leak (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (D : Finset I) (hu : 0 ≤ u) (hb : u ≤ β)
    (i j k l : I) (hi : i ∈ D) (hj : j ∈ D) (hk : k ∈ D) (hl : l ∈ D) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    |Optics.link H β u i j k l - Optics.link K β u i j k l| ≤
      5 * (leak K β D J k + leak K β D J i) := by
  intro H K
  have hP := nonneg_restrict D hJ
  have hps := symm_restrict D hs
  have ht := hu.trans hb
  have he (x y : I) (hx : x ∈ D) (hy : y ∈ D) :
      |oneBody H β x y - oneBody K β x y| ≤ leak K β D J x := by
    rw [Scale.equal_time,Scale.equal_time]
    simpa only [hy,↓reduceIte,H,K,leak] using edge_cut v μ hJ hs D hx ht le_rfl y
  have h₁ : |oneBody H β i j| ≤ 1 := by
    have h := green_range v μ hJ hs ht le_rfl i j
    rw [Scale.equal_time,abs_of_nonneg h.1]; exact h.2
  have h₂ : |oneBody K β k l| ≤ 1 := by
    have h := green_range v μ hP hps ht le_rfl k l
    rw [Scale.equal_time,abs_of_nonneg h.1]; exact h.2
  have h₃ := mul_le_mul h₁ (he k l hk hl) (abs_nonneg _) zero_le_one
  have h₄ := mul_le_mul_of_nonneg_right (he i j hi hj) (abs_nonneg (oneBody K β k l))
  have hg := (abs_nonneg _).trans (he i j hi hj)
  have h₅ := h₄.trans (mul_le_of_le_one_right hg h₂)
  rw [← abs_mul,one_mul] at h₃
  rw [← abs_mul] at h₅
  have hh := four_leak v μ hJ hs D hu hb i j k l hi hj hk hl
  simp only [Optics.link]
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,
    (abs_le.mp h₃).1,(abs_le.mp h₃).2,(abs_le.mp h₅).1,(abs_le.mp h₅).2]

end DirtyBH.Wire
