module

public import DirtyBH.Offsets

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


variable {X : Type} {l : Filter X} {f : X → ℝ} {s b : ℕ → ℝ}

theorem approx {a : ℝ} (hs : Tendsto s atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 a))
    (h : ∀ᶠ n in atTop, ∀ᶠ x in l, |f x - b n| ≤ s n) : Tendsto f l (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨n,hn,h₁,h₂⟩ := (h.and ((hs.eventually (gt_mem_nhds (half_pos he))).and
    (Metric.tendsto_nhds.mp hb _ (half_pos he)))).exists
  filter_upwards [hn] with x hx
  rw [Real.dist_eq] at h₂ ⊢
  linarith [abs_sub_le (f x) (b n) a]

theorem approx_exists [l.NeBot] (hs : Tendsto s atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ᶠ x in l, |f x - b n| ≤ s n) :
    Tendsto b atTop (𝓝 (limUnder atTop b)) ∧
    Tendsto f l (𝓝 (limUnder atTop b)) := by
  have hc : CauchySeq b := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (hs.eventually (gt_mem_nhds (half_pos he))))
    refine ⟨N,fun m hm n hn => ?_⟩
    obtain ⟨x,hx,hy⟩ := ((hN m hm).1.and (hN n hn).1).exists
    rw [Real.dist_eq]
    linarith [(hN m hm).2,(hN n hn).2,abs_sub_le (b m) (f x) (b n),abs_sub_comm (b m) (f x)]
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  rw [ha.limUnder_eq]
  exact ⟨ha,approx hs ha h⟩

theorem approx_limit {a : ℝ} {g : ℕ → X → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 a))
    (h : ∀ᶠ n in atTop, ∀ᶠ x in l, |f x - g n x| ≤ s n)
    (hg : ∀ᶠ n in atTop, Tendsto (g n) l (𝓝 (b n))) : Tendsto f l (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨n,hn,hm,h₁,h₂⟩ := (h.and (hg.and ((hs.eventually (gt_mem_nhds he')).and
    (Metric.tendsto_nhds.mp hb _ he')))).exists
  filter_upwards [hn,Metric.tendsto_nhds.mp hm _ he'] with x hx hy
  rw [Real.dist_eq] at h₂ hy ⊢
  linarith [abs_sub_le (f x) (g n x) a,abs_sub_le (g n x) (b n) a]

theorem eps_lim : Tendsto eps atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact (h.comp (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide))).inv_tendsto_atTop

theorem eps_lim' (a : ℝ) : Tendsto (fun n => a * eps n) atTop (𝓝 0) := by
  simpa only [mul_zero] using eps_lim.const_mul a

end DirtyBH.Optics
