module

public import DirtyBH.ThermalJ

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


open Spectral

theorem thermal_choices (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) (a : Bool) :
    ∃ S : ℝ → Measure ℝ, ∀ β > 0, realizes β (fun u => bulkJ W t μ β u a) (S β) := by
  let _ := quenched_prob hW
  apply Classical.axiom_of_choice (β := fun _ : ℝ => Measure ℝ)
    (r := fun β B => 0 < β → realizes β (fun u => bulkJ W t μ β u a) B)
  intro β
  by_cases hb : 0 < β
  · obtain ⟨ω,hw⟩ := (dom_ae hW ht ht' μ hb a).exists
    obtain ⟨B,hB,_⟩ := therm_cluster ht hb hw
    exact ⟨B,fun _ => hB⟩
  exact ⟨0,fun h => (hb h).elim⟩

theorem cooled_measure (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) (a : Bool)
    {S : ℝ → Measure ℝ} (hS : ∀ β > 0, realizes β (fun u => bulkJ W t μ β u a) (S β)) :
    ∃ R : Measure ℝ, IsFiniteMeasure R ∧ (∀ᵐ E ∂R, 0 ≤ E) ∧
      (∀ u > 0, lap R u = coldJ W t μ u a) ∧
      (∀ u > 0, Tendsto (fun β => lap (S β) u) atTop (𝓝 (lap R u))) ∧
      ∀ f, admissible 1 f → Tendsto (fun β => ∫ E, f E ∂S β) atTop (𝓝 (∫ E, f E ∂R)) := by
  have h (b : ℝ) (hb : 0 < b) : ∀ᶠ β in atTop,
      Integrable (weight b) (S β) ∧ (∫ E, weight b E ∂S β) ≤ 2 * coef t := by
    filter_upwards [eventually_gt_atTop b] with β hv
    have hs := hS β (hb.trans hv)
    exact ⟨weight_small hs.1 hb.le hv.le,thermal_mass hW ht ht' (hb.trans hv) hs hb hv⟩

  have h' (u : ℝ) (hu : 0 < u) :
      Tendsto (fun β => lap (S β) u) atTop (𝓝 (coldJ W t μ u a)) := by
    refine (current_cool hW ht ht' μ hu.le a).congr' ?_
    filter_upwards [eventually_gt_atTop u] with β hb
    exact (therm_lap hW ht ht' (hu.trans hb) (hS _ (hu.trans hb)) hu hb).symm
  obtain ⟨R,hR,hi,hc,hm⟩ := all_temperatures (c := fun u => coldJ W t μ u a) h h'
  refine ⟨R,hR,lap_support (M := coef t) hi ?_,hc,fun u hu => by rw [hc u hu]; exact h' u hu,hm⟩
  intro u hu
  rw [hc u hu]
  apply le_of_tendsto (current_cool hW ht ht' μ hu.le a)
  filter_upwards [eventually_ge_atTop u] with β hb
  exact (le_abs_self _).trans (bulk_bound hW ht ht' μ hu.le hb a)

theorem optical_law (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) (a : Bool) :
    ∃ R, transport W t μ a (coldDia W t μ a) R ∧
      ∀ u > 0, lap R u = coldJ W t μ u a := by
  obtain ⟨S,hS⟩ := thermal_choices hW ht ht' μ a
  obtain ⟨R,hR,hr,he,hc,hf⟩ := cooled_measure hW ht ht' μ a hS
  refine ⟨R,⟨hR,hr,fun β => bulkDia W t μ β a,S,?_,
    dia_cool hW ht ht' μ a,hc,fun ν hν => ?_⟩,he⟩
  · intro β hb
    have hs := hS β hb
    refine ⟨finite_weight hs.1,fun u hu => exp_int hs.1 hu.1 hu.2,ae_iff.mp ?_⟩
    filter_upwards [dom_ae hW ht ht' μ hb a,dia_limit hW ht ht' μ hb.le a] with ω hw hd
    obtain ⟨B,hB,A,hA,ha⟩ := therm_cluster ht hb hw
    rw [realizes_unique hb hs hB]
    refine ⟨A,hA,hd,fun u hu => ?_,fun ν hν => ?_⟩
    · exact (ha _ (admissible_exp hu.1 hu.2)).congr fun L => lines_lap ht hb.le (hA L) u
    · exact hd.sub (tendsto_const_nhds.mul (ha _ (kernel_admit β hν)))
  · exact (dia_cool hW ht ht' μ a).sub (tendsto_const_nhds.mul (hf _ (kernel_admit 1 hν)))


theorem identified (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {a : Bool} {K : ℝ} {R : Measure ℝ} (hs : transport W t μ a K R) :
    K = coldDia W t μ a ∧ ∀ u > 0, lap R u = coldJ W t μ u a := by
  let _ := quenched_prob hW
  obtain ⟨_,_,k,S,h,kc,sc,_⟩ := hs
  constructor
  · apply tendsto_nhds_unique kc
    refine (dia_cool hW ht ht' μ a).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with β hb
    obtain ⟨ω,hd,_,_,hk,_⟩ := ((dia_limit hW ht ht' μ hb.le a).and
      (ae_iff.mpr (h β hb).2.2)).exists
    exact tendsto_nhds_unique hd hk
  intro u hu
  apply tendsto_nhds_unique (sc u hu)
  refine (current_cool hW ht ht' μ hu.le a).congr' ?_
  filter_upwards [eventually_gt_atTop u] with β hb
  obtain ⟨ω,hd,_,_,_,hc,_⟩ := ((current_limit hW ht ht' μ hu.le hb.le a).and
    (ae_iff.mpr (h β (hu.trans hb)).2.2)).exists
  exact tendsto_nhds_unique hd (hc u ⟨hu,hb⟩)

theorem unique_transport (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {a : Bool} {K K' : ℝ} {R R' : Measure ℝ} (h : transport W t μ a K R)
    (h' : transport W t μ a K' R') : K = K' ∧ R = R' := by
  have h₁ := identified hW ht ht' h
  have h₂ := identified hW ht ht' h'
  have hi (D : Measure ℝ) [IsFiniteMeasure D] (hd : ∀ᵐ E ∂D, 0 ≤ E) : Integrable (weight 1) D :=
    (integrable_const _).add ((integrable_const (1:ℝ)).mono' (ker_ct _).aestronglyMeasurable
      (hd.mono fun _ he => ker_le he zero_le_one))
  have := h.1
  have := h'.1
  refine ⟨h₁.1.trans h₂.1.symm,unique_strip one_pos (hi R h.2.1) (hi R' h'.2.1) fun n => ?_⟩
  have hn := (half_pos one_pos).trans (times_mem one_pos n).1
  exact (h₁.2 _ hn).trans (h₂.2 _ hn).symm

end DirtyBH.Optics
