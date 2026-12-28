module

public import DirtyBH.Cold

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



def center (W : ℝ) := {μ : ℝ | |μ| < W/2}

theorem center_open (W : ℝ) : IsOpen (center W) :=
  isOpen_lt continuous_id.abs continuous_const

omit [Fintype I] in
theorem lu_sum {F : I → ℝ → ℝ → ℝ} {f : I → ℝ → ℝ} {S : Set ℝ}
    (h : ∀ i, TendstoLocallyUniformlyOn (F i) (f i) atTop S) (s : Finset I) :
    TendstoLocallyUniformlyOn (fun β y => ∑ i ∈ s, F i β y) (fun y => ∑ i ∈ s, f i y) atTop S := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε he x _ => ⟨Set.univ,univ_mem,?_⟩
    exact Eventually.of_forall fun _ _ _ => by simpa using he
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem lu_div {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {S : Set ℝ} {c : ℝ} (hc : 0 < c)
    (h : TendstoLocallyUniformlyOn F f atTop S) :
    TendstoLocallyUniformlyOn (fun β y => F β y/c) (fun y => f y/c) atTop S := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε he x hx
  obtain ⟨t,ht,hl⟩ := h (ε*c) (by positivity) x hx
  refine ⟨t,ht,?_⟩
  filter_upwards [hl] with β hb y hy
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hc,div_lt_iff₀ hc,← Real.dist_eq]
  exact hb y hy

theorem lu_from_modulus {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {S : Set ℝ}
    (h : ∀ y, Tendsto (fun β => F β y) atTop (𝓝 (f y)))
    (hu : ∀ x ∈ S, ∀ ε > 0, ∃ t ∈ 𝓝 x, ∀ᶠ β in atTop, ∀ y ∈ t, |F β y - F β x| < ε) :
    TendstoLocallyUniformlyOn F f atTop S := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he x hx
  have he' : 0 < ε/3 := by positivity
  obtain ⟨t,ht,hl⟩ := hu x hx _ he'
  refine ⟨t,mem_nhdsWithin_of_mem_nhds ht,?_⟩
  filter_upwards [hl,(Metric.tendsto_nhds.mp (h x)) _ he'] with β hb ha y hy
  have hc : |f y - f x| ≤ ε/3 := le_of_tendsto ((h y).sub (h x)).abs
    (hl.mono fun _ h => (h y hy).le)
  rw [Real.dist_eq] at ha ⊢
  have hd := hb y hy
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp hc,abs_lt.mp ha,abs_lt.mp hd]

variable {d : I → I → ℕ}

theorem pinned_lu (g : Layout d J t) (hW : 0 < W) (ht : t ≤ W/2^64)
    {i : I} (hi : J i i = 0) {p : ℝ} (hp : p = W ∨ p = -W) (x : I) :
    TendstoLocallyUniformlyOn (fun β => pm W i p J β x) (cpm W i p J x) atTop (center W) := by
  apply lu_from_modulus (pm_limit hW g.nn g.symm i p x)
  intro μ hm ε he
  have hu : Tendsto (fun η : ℝ => 4 * ((Fintype.card I:ℝ)^2 * (η/W))) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun η : ℝ => 4 * ((Fintype.card I:ℝ)^2 * (η/W))) := by fun_prop
    simpa using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have h₀ : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  have h₁ : ∀ᶠ η : ℝ in 𝓝[>] 0, η < W/4 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  obtain ⟨η,hη,hw,hd⟩ := (h₀.and (h₁.and
      (hu.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))))).exists
  change 0 < η at hη
  refine ⟨Metric.ball μ (η/2),Metric.ball_mem_nhds _ (by positivity),?_⟩
  have hf : Tendsto (fun β : ℝ => β*η) atTop atTop := tendsto_id.atTop_mul_const hη
  have hj : Tendsto (fun β : ℝ => β*W) atTop atTop := tendsto_id.atTop_mul_const hW
  filter_upwards [eventually_gt_atTop 0,hj.eventually (eventually_ge_atTop 32),
    hf.eventually (eventually_ge_atTop 2),((tendsto_const_nhds (x := (12:ℝ))).div_atTop hf).eventually
      (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with β hb hc ha hr ν hν
  rw [Metric.mem_ball,Real.dist_eq] at hν
  exact (pm_modulus g hW ht hb hc (le_of_lt hm) hη (le_of_lt hw) hi hp ha hν.le x).trans_lt
    ((add_lt_add hr hd).trans_eq (add_halves _))

theorem derivative_lu (g : Layout d J t) (hW : 0 < W) (ht : t ≤ W/2^64)
    (hi : ∀ i, J i i = 0) (x : I) :
    TendstoLocallyUniformlyOn (fun β => dm W J β x) (cdm W J x) atTop (center W) :=
  lu_sum (fun i => lu_div (by positivity : 0 < 2*W)
    ((pinned_lu g hW ht (hi i) (.inr rfl) x).sub
      (pinned_lu g hW ht (hi i) (.inl rfl) x))) univ

theorem cm_deriv (g : Layout d J t) (hW : 0 < W) (ht : t ≤ W/2^64)
    (hi : ∀ i, J i i = 0) (x : I) (hm : |μ| < W/2) :
    HasDerivAt (cm W J x) (cdm W J x μ) μ := by
  refine hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun β => m W J β x)
    (center_open W) (derivative_lu g hW ht hi x) ?_ (fun v _ => m_limit hW g.nn g.symm x v) hm
  filter_upwards [eventually_ge_atTop 0] with β hb v _
  exact m_deriv hW g.nn hb x v

end DirtyBH.Pressure
