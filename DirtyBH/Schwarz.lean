module

public import DirtyBH.HardCore

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.HC

open Wire
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}


variable {H : Mat I} {β u : ℝ}

def arc (H : Mat I) (β u : ℝ) (x : I) :=
  heat H ((β-u)/2) * lower x * heat H (u/2)

theorem arc_eq (hH : Hᵀ = H) (β s t : ℝ) (x y : I) :
    trace (arc H β s y * (arc H β t x)ᵀ) = rawG H β ((s+t)/2) x y := by
  unfold arc rawG
  rw [transpose_mul,transpose_mul,heat_symm hH,heat_symm hH]
  simp only [← mul_assoc]
  rw [trace_mul_comm _ (heat H ((β-t)/2))]
  simp only [← mul_assoc,heat_mul,show (β-t)/2+(β-s)/2 = β-(s+t)/2 by ring]
  rw [mul_assoc _ (heat H (s/2)),heat_mul,add_div]

theorem hs_bound (A B : Mat I) :
    2 * trace (A * Bᵀ) ≤ trace (A * Aᵀ) + trace (B * Bᵀ) := by
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,← sum_add_distrib,
    Finset.mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by nlinarith [sq_nonneg (A i j - B i j)]

theorem raw_mid (hH : Hᵀ = H) (β s t : ℝ) (x y : I) :
    2 * rawG H β ((s+t)/2) x y ≤ rawG H β s y y + rawG H β t x x := by
  have h := hs_bound (arc H β s y) (arc H β t x)
  simpa only [arc_eq hH,add_self_div_two] using h

theorem diag_bound (hH : Hᵀ = H) (hb : 0 ≤ β) (hu : u ∈ Set.Icc 0 β) (x : I) :
    rawG H β u x x ≤ part H β := by
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hb)
    (raw_cont H β x x).continuousOn
  have hm' : ∀ t ∈ Set.Icc 0 β, rawG H β t x x ≤ rawG H β a x x :=
    fun _ ht => hm ht
  have hn (s : ℝ) : 0 ≤ rawG H β s x x := by
    rw [← show (s+s)/2 = s by ring,← arc_eq hH]
    simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _
  refine (hm' _ hu).trans ?_
  have he := raw_ends H β x
  by_cases h : 2*a ≤ β
  · have k := raw_mid hH β 0 (2*a) x x
    rw [show ((0:ℝ)+2*a)/2 = a by ring] at k
    linarith [hn β,hm' (2*a) ⟨by linarith [ha.1],h⟩]
  · have k := raw_mid hH β β (2*a-β) x x
    rw [show (β+(2*a-β))/2 = a by ring] at k
    linarith [hn 0,hm' (2*a-β) ⟨by linarith,by linarith [ha.2]⟩]

theorem raw_bound (hH : Hᵀ = H) (hu : 0 ≤ u) (hb : u ≤ β) (x y : I) :
    rawG H β u x y ≤ part H β := by
  have h := raw_mid hH β u u x y
  rw [add_self_div_two] at h
  have ha := hu.trans hb
  linarith [diag_bound hH ha ⟨hu,hb⟩ x,diag_bound hH ha ⟨hu,hb⟩ y]

theorem green_range (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hb : u ≤ β) (x y : I) :
    green (ham v μ J) β u x y ∈ Set.Icc (0:ℝ) 1 := by
  have hp := part_pos v μ hJ (hu.trans hb)
  exact ⟨div_nonneg (raw_nn v μ hJ hu hb x y) hp.le,
    (div_le_one hp).mpr (raw_bound (ham_symm v μ hs) hu hb x y)⟩

theorem susc_nonneg (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 ≤ β) (x y : I) : 0 ≤ susc (ham v μ J) β x y :=
  intervalIntegral.integral_nonneg hb (fun _ hu => div_nonneg (raw_nn v μ hJ hu.1 hu.2 x y)
    (part_pos v μ hJ hb).le)

theorem susc_le_time (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hb : 0 ≤ β) (x y : I) : susc (ham v μ J) β x y ≤ β := by
  have h := intervalIntegral.integral_mono_on hb ((green_cont (ham v μ J) β x y).intervalIntegrable
    _ _ (μ := volume)) (intervalIntegrable_const (c := (1:ℝ)))
    (fun _ hu => (green_range v μ hJ hs hu.1 hu.2 x y).2)
  simpa [susc] using h

end DirtyBH.HC
