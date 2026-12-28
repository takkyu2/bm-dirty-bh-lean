module

public import DirtyBH.Cut

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open intervalIntegral
variable {β : ℝ} {f g : ℝ → ℝ}

def wrap (β : ℝ) (f g : ℝ → ℝ) (u s : ℝ) :=
  if s ≤ u then f s * g (u-s) else f s * g (β + u-s)

theorem piecewise_integrable {a b : ℝ} {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun x => if p x then f x else g x) volume a b := by
  have h := (hf.intervalIntegrable a b (μ := volume))
  have k := (hg.intervalIntegrable a b (μ := volume))
  exact ⟨Integrable.piecewise hp.nullMeasurableSet h.1.integrable.integrableOn k.1.integrable.integrableOn,
    Integrable.piecewise hp.nullMeasurableSet h.2.integrable.integrableOn k.2.integrable.integrableOn⟩

theorem wrap_left (hf : Continuous f) (hg : Continuous g) (u a b β : ℝ) :
    IntervalIntegrable (wrap β f g u) volume a b := by
  apply piecewise_integrable (p := fun s => s ≤ u) measurableSet_Iic <;> fun_prop

theorem wrap_right (_hf : Continuous f) (hg : Continuous g) (s a b β : ℝ) :
    IntervalIntegrable (fun u => wrap β f g u s) volume a b := by
  apply piecewise_integrable (p := fun u => s ≤ u) measurableSet_Ici <;> fun_prop

theorem wrap_eq (hf : Continuous f) (hg : Continuous g) {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) :
    convolution β f g u = ∫ s in (0:ℝ)..β, wrap β f g u s := by
  rw [← integral_add_adjacent_intervals (wrap_left hf hg u 0 u β) (wrap_left hf hg u u β β)]
  unfold convolution
  congr 1
  · apply integral_congr; rw [Set.uIcc_of_le hu]
    exact fun s hs => by simp [wrap,hs.2]
  · have h := integral_comp_add_right (a := 0) (b := β-u) (wrap β f g u) u
    rw [zero_add,sub_add_cancel] at h
    rw [← h, integral_of_le (sub_nonneg.mpr hb),integral_of_le (sub_nonneg.mpr hb)]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro s hs
    have he : ¬s + u ≤ u := by linarith [hs.1]
    simp [wrap,he,show β+u-(s+u) = β-s by ring]

theorem inner_right (hf : Continuous f) (hg : Continuous g) {s : ℝ}
    (hs : 0 ≤ s) (hb : s ≤ β) :
    (∫ u in (0:ℝ)..β, wrap β f g u s) = f s * ∫ u in (0:ℝ)..β, g u := by
  rw [← integral_add_adjacent_intervals (wrap_right hf hg s 0 s β) (wrap_right hf hg s s β β)]
  have h : (∫ u in (0:ℝ)..s, wrap β f g u s) = f s * ∫ u in (β-s)..β, g u := by
    have he : (∫ u in (0:ℝ)..s, wrap β f g u s) =
        ∫ u in (0:ℝ)..s, f s * g (u + (β-s)) := by
      rw [integral_of_le hs,integral_of_le hs,integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo ?_
      intro u hu
      simp [wrap,not_le.mpr hu.2,show β+u-s = u+(β-s) by ring]
    rw [he,intervalIntegral.integral_const_mul,integral_comp_add_right,zero_add,show s+(β-s)=β by ring]
  have k : (∫ u in s..β, wrap β f g u s) = f s * ∫ u in (0:ℝ)..β-s, g u := by
    have he : (∫ u in s..β, wrap β f g u s) =
        ∫ u in s..β, f s * g (u + -s) := by
      apply integral_congr; rw [Set.uIcc_of_le hb]
      exact fun u hu => by simp [wrap,hu.1,sub_eq_add_neg]
    rw [he,intervalIntegral.integral_const_mul,integral_comp_add_right,add_neg_cancel,sub_eq_add_neg]
  rw [h,k,← mul_add,add_comm,integral_add_adjacent_intervals
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]

theorem wrap_int (hf : Continuous f) (hg : Continuous g) (β : ℝ) :
    let m := volume.restrict (Set.Ioc (0:ℝ) β)
    Integrable (Function.uncurry (wrap β f g)) (m.prod m) := by
  have hi (F : ℝ × ℝ → ℝ) (h : Continuous F) :
      Integrable F ((volume.restrict (Set.Ioc 0 β)).prod (volume.restrict (Set.Ioc 0 β))) := by
    rw [Measure.prod_restrict]
    exact (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have h := hi (fun p => f p.2 * g (p.1-p.2)) (by fun_prop)
  have k := hi (fun p => f p.2 * g (β+p.1-p.2)) (by fun_prop)
  exact Integrable.piecewise (measurableSet_le measurable_snd measurable_fst).nullMeasurableSet
    h.integrableOn k.integrableOn

theorem conv_int (hf : Continuous f) (hg : Continuous g) (hb : 0 ≤ β) :
    IntervalIntegrable (convolution β f g) volume 0 β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  have h := (wrap_int hf hg β).integral_prod_left
  refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioc ?_)
  intro u hu
  change (∫ s in Set.Ioc (0:ℝ) β, wrap β f g u s) = _
  rw [wrap_eq hf hg hu.1.le hu.2,intervalIntegral.integral_of_le hb]

theorem conv_product (hf : Continuous f) (hg : Continuous g) (hb : 0 ≤ β) :
    (∫ u in (0:ℝ)..β, convolution β f g u) =
      (∫ s in (0:ℝ)..β, f s) * ∫ r in (0:ℝ)..β, g r := by
  rw [← intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_of_le hb]
  refine Eq.trans ?_ ((integral_integral_swap (wrap_int hf hg β)).trans ?_)
  · refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rw [wrap_eq hf hg hu.1.le hu.2,intervalIntegral.integral_of_le hb]
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simpa only [intervalIntegral.integral_of_le hb] using inner_right hf hg hs.1.le hs.2

variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}

theorem green_cont (H : Mat I) (β : ℝ) (x y : I) : Continuous fun u => green H β u x y :=
  (raw_cont H β x y).div_const _

theorem sum_int {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ}
    (h : ∀ i, IntervalIntegrable (f i) volume 0 β) :
    IntervalIntegrable (fun u => ∑ i, f i u) volume 0 β := by
  rw [show (fun u => ∑ i, f i u) = ∑ i, f i by ext u; rw [Finset.sum_apply]]
  exact IntervalIntegrable.sum univ (f := f) (fun i _ => h i)

theorem integrated_cut (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (D : Finset I) (x y : I) (hx : x ∈ D) {β : ℝ} (hb : 0 ≤ β) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    |susc H β x y - (if y ∈ D then susc K β x y else 0)| ≤
      ∑ i, ∑ j, if i ∉ D ∧ j ∈ D then J i j * (susc K β x j * susc H β i y) else 0 := by
  intro H K
  let a := fun u => green H β u x y
  let b := fun u => if y ∈ D then green K β u x y else 0
  let e := fun i j u => if i ∉ D ∧ j ∈ D then J i j *
      convolution β (fun s => green K β s x j) (fun s => green H β s i y) u else 0
  have ha : Continuous a := green_cont _ _ _ _
  have hb' : Continuous b := by
    unfold b
    by_cases hy : y ∈ D <;> simp only [hy, ↓reduceIte]
    · exact green_cont _ _ _ _
    · exact continuous_const
  have hi (i j : I) : IntervalIntegrable (e i j) volume 0 β := by
    unfold e
    by_cases hij : i ∉ D ∧ j ∈ D
    · simp only [ite_eq_left hij]
      exact (conv_int (green_cont _ _ _ _) (green_cont _ _ _ _) hb).const_mul _
    · simp [ite_eq_right hij]
  have hr (i : I) : IntervalIntegrable (fun u => ∑ j, e i j u) volume 0 β := sum_int (hi i)
  have hs : IntervalIntegrable (fun u => ∑ i, ∑ j, e i j u) volume 0 β :=
    sum_int (f := fun i u => ∑ j, e i j u) hr
  have ht : susc H β x y - (if y ∈ D then susc K β x y else 0) =
      ∫ u in (0:ℝ)..β, a u - b u := by
    rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb'.intervalIntegrable _ _)]
    by_cases hy : y ∈ D <;> simp [a,b,hy,susc]
  rw [ht]
  refine (intervalIntegral.abs_integral_le_integral_abs hb).trans
    ((intervalIntegral.integral_mono_on hb ((ha.sub hb').intervalIntegrable _ _).abs
      hs (fun u hu => normalized_cut v μ hJ D x y hx hu.1 hu.2)).trans_eq ?_)
  rw [intervalIntegral.integral_finsetSum (f := fun i u => ∑ j, e i j u) (fun i _ => hr i)]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (f := e i) (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold e
  by_cases hij : i ∉ D ∧ j ∈ D
  · simp only [ite_eq_left hij,intervalIntegral.integral_const_mul]
    rw [conv_product (green_cont _ _ _ _) (green_cont _ _ _ _) hb]
    rfl
  · simp [ite_eq_right hij]

end DirtyBH.Wire
