module

public import DirtyBH.First

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



variable {d : I → I → ℕ} {p : ℝ}

variable {σ : ℝ}

def siteG (J : I → I → ℝ) (β σ : ℝ) (x : I) (μ : ℝ) (v : I → ℝ) :=
  green (ham v μ J) β σ x x

def integralG (W : ℝ) (J : I → I → ℝ) (β σ : ℝ) (x : I) (μ : ℝ) :=
  ∫ v, siteG J β σ x μ v ∂iid I W

/-- A local comparison in the original basis. It also applies on a face of the cube. -/
theorem trim_at (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (hu : 0 ≤ σ) (hb : σ ≤ β)
    (n : ℕ) (x : I) {f : (I → ℝ) → I → ℝ} (hf : Continuous f) {q : ℝ}
    (h : (iid I W).real {v | ¬near d J t μ β (len n) (aa n) (f v) x} ≤ q) :
    (∫ v, |siteG J β σ x μ (f v) - siteG (restrictJ (ball d x (len n)) J) β σ x μ (f v)|
      ∂iid I W) ≤ aa n + q := by
  let _ := iid_prob (I := I) hW
  let D := ball d x (len n)
  have hj := nonneg_restrict D g.nn
  have hi := iid_int hW (((green_ct μ σ g.nn (hu.trans hb) x x).comp hf).sub
    ((green_ct μ σ hj (hu.trans hb) x x).comp hf)).abs
  refine le_trans (rare (aa_pos n).le zero_le_one h hi ?_ ?_) (by rw [mul_one])
  · intro v
    have h₁ := green_range (f v) μ g.nn g.symm hu hb x x
    have h₂ := green_range (f v) μ hj (symm_restrict D g.symm) hu hb x x
    change |green _ β σ x x - green _ β σ x x| ≤ _
    rw [abs_le]; constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  · intro v hv
    have hx := step_time g (len_pos n) ht (aa_pos n).le hu hb
      (v := f v) (x := x) (μ := μ) (not_not.mp hv) x
    rw [ite_eq_left (inside g (len_pos n) x)] at hx
    exact hx

theorem trim_at_mean (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (hu : 0 ≤ σ) (hb : σ ≤ β)
    (n : ℕ) (x : I) {f : (I → ℝ) → I → ℝ} (hf : Continuous f) {q : ℝ}
    (h : (iid I W).real {v | ¬near d J t μ β (len n) (aa n) (f v) x} ≤ q) :
    |(∫ v, siteG J β σ x μ (f v) ∂iid I W) -
     (∫ v, siteG (restrictJ (ball d x (len n)) J) β σ x μ (f v) ∂iid I W)| ≤ aa n + q := by
  have h₁ : Integrable (fun v => siteG J β σ x μ (f v)) (iid I W) :=
    iid_int hW ((green_ct μ σ g.nn (hu.trans hb) x x).comp hf)
  have h₂ : Integrable (fun v => siteG (restrictJ (ball d x (len n)) J) β σ x μ (f v)) (iid I W) :=
    iid_int hW ((green_ct μ σ (nonneg_restrict _ g.nn) (hu.trans hb) x x).comp hf)
  rw [← integral_sub h₁ h₂,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (trim_at g hW ht hu hb n x hf h)

theorem trim_mean (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (hb : 0 ≤ β)
    (n : ℕ) (x : I) {f : (I → ℝ) → I → ℝ} (hf : Continuous f) {q : ℝ}
    (h : (iid I W).real {v | ¬near d J t μ β (len n) (aa n) (f v) x} ≤ q) :
    |(∫ v, rho J β x μ (f v) ∂iid I W) -
     (∫ v, rho (restrictJ (ball d x (len n)) J) β x μ (f v) ∂iid I W)| ≤ aa n + q :=
  trim_at_mean g hW ht hb le_rfl n x hf h

theorem trim_dm (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hb : 0 < β) (hc : 32 ≤ β * W) (hm : |μ| ≤ W/2) (hi : ∀ i, J i i = 0)
    (n : ℕ) (x : I) :
    |dm W J β x μ - dm W (restrictJ (ball d x (len n)) J) β x μ| ≤
      (Fintype.card I:ℝ) * tiny n / W := by
  let K := restrictJ (ball d x (len n)) J
  have hh (i : I) (p : ℝ) (hp : p = W ∨ p = -W) :
      |pm W i p J β x μ - pm W i p K β x μ| ≤ tiny n :=
    trim_mean g hW ht hb.le n x (lock_ct i p) (near_lock hW ht ht' hb hc hm hp n g (hi i) x)
  unfold dm
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _ : I, tiny n/W) ?_ ?_)
  · refine sum_le_sum fun i _ => ?_
    have h₁ := abs_le.mp (hh i (-W) (.inr rfl))
    have h₂ := abs_le.mp (hh i W (.inl rfl))
    change |(pm W i (-W) J β x μ - pm W i W J β x μ)/(2*W) -
      (pm W i (-W) K β x μ - pm W i W K β x μ)/(2*W)| ≤ _
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*W),
      div_le_iff₀ (by positivity), show tiny n/W*(2*W) = 2*tiny n by field_simp,abs_le]
    constructor <;> linarith
  · simp [mul_div_assoc]

variable {K : Type} [Fintype K] [DecidableEq K] {D : Finset I}
    {J' : K → K → ℝ} {e : K → I}

theorem transport_at (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (he : Function.Injective e) (hr : ∀ j, j ∈ D ↔ j ∈ Set.range e)
    (h : ∀ i j, J (e i) (e j) = J' i j) (x : K) :
    integralG W (restrictJ D J) β σ (e x) = integralG W J' β σ x := by
  have heq : (fun i j => J (e i) (e j)) = J' := funext fun i => funext (h i)
  have hh (i j) : 0 ≤ J' i j := (hJ _ _).trans_eq (h i j)
  ext μ
  unfold integralG
  have hp := restrict_law he hW
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable]
  · refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have hj := (Block.embedding v μ J he hr hb x x).1 σ
    rw [heq] at hj
    exact hj
  · exact (green_ct μ σ hh hb x x).aestronglyMeasurable

theorem transport_m (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (he : Function.Injective e) (hr : ∀ j, j ∈ D ↔ j ∈ Set.range e)
    (h : ∀ i j, J (e i) (e j) = J' i j) (x : K) :
    m W (restrictJ D J) β (e x) = m W J' β x :=
  transport_at (σ := β) hW hJ hb he hr h x

theorem transport_dm (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (he : Function.Injective e) (hr : ∀ j, j ∈ D ↔ j ∈ Set.range e)
    (h : ∀ i j, J (e i) (e j) = J' i j) (x : K) (μ : ℝ) :
    dm W (restrictJ D J) β (e x) μ = dm W J' β x μ := by
  have hh (i j) : 0 ≤ J' i j := (hJ _ _).trans_eq (h i j)
  have hd := m_deriv hW (nonneg_restrict D hJ) hb (e x) μ
  rw [transport_m hW hJ hb he hr h] at hd
  exact hd.unique (m_deriv hW hh hb x μ)

end DirtyBH.Pressure
