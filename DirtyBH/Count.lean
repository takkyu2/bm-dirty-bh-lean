module

public import DirtyBH.TorusResponse

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


open ProbabilityTheory

theorem field_variance {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} (hm : 0 ≤ m) {r : ℕ}
    (F : Torus L → Ω → ℝ) (hi : ∀ x y, Integrable (fun v => F x v * F y v) P)
    (hc : ∀ x y, (∫ v, F x v * F y v ∂P) ≤ m)
    (hz : ∀ x y, 2*r ≤ radius x y → (∫ v, F x v * F y v ∂P) = 0) :
    Integrable (fun v => (∑ x, F x v)^2) P ∧
    (∫ v, (∑ x, F x v)^2 ∂P) ≤ (L:ℝ)^2 * (cap (2*r) * m) := by
  have he (v) : (∑ x, F x v)^2 = ∑ x, ∑ y, F x v * F y v := by rw [sq,sum_mul_sum]
  simp_rw [he]
  have hI (x) : Integrable (fun v => ∑ y, F x v * F y v) P :=
    integrable_finsetSum _ fun y _ => hi x y
  refine ⟨integrable_finsetSum _ fun x _ => hI x,?_⟩
  rw [integral_finsetSum _ fun x _ => hI x]
  simp_rw [integral_finsetSum _ fun y _ => hi _ y]
  have h (x : Torus L) : (∑ y, ∫ v, F x v * F y v ∂P) ≤ (cap (2*r):ℝ) * m := by
    rw [← sum_subset (subset_univ (ball radius x (2*r))) (fun y _ hy =>
      hz x y (le_of_not_gt fun h => hy (mem_ball.mpr h)))]
    refine (sum_le_sum (fun y _ => hc x y)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (torus_size x _)) hm
  refine (sum_le_sum fun x _ => h x).trans_eq ?_
  simp [Torus,sq]

def excess {Ω : Type} (E : Torus L → Set Ω) (p : ℝ) :=
  {v | 2 * p * (L:ℝ)^2 < ∑ x, (E x).indicator (fun _ => (1:ℝ)) v}

theorem excess_prob (hW : 0 < W) {p δ : ℝ} (hp : 0 ≤ p) (hd : 0 < δ) (hpd : p ≤ δ)
    {r : ℕ} (D : Torus L → Finset (Torus L))
    (hD : ∀ x y, 2*r ≤ radius x y → Disjoint (D x) (D y))
    (E : ∀ x, Set (D x → ℝ)) (hE : ∀ x, (iid (D x) W).real (E x) ≤ p)
    (hl : 0 < L) :
    (iid (Torus L) W).real (excess (fun x => draw (D x) ⁻¹' E x) δ) ≤
      (cap (2*r):ℝ) * p / δ^2 * (1/(L:ℝ)^2) := by
  let _ := iid_prob (I := Torus L) hW
  let P := iid (Torus L) W
  let A := fun x => toMeasurable (iid (D x) W) (E x)
  have hm (x) : MeasurableSet (A x) := measurableSet_toMeasurable _ _
  let B := fun x => draw (D x) ⁻¹' A x
  have hb (x) : MeasurableSet (B x) := (show Measurable (draw (D x)) from
    Measurable.of_eval fun _ => measurable_pi_apply _) (hm x)
  let c := fun x => P.real (B x)
  have hc (x) : c x ≤ p := by
    have h : MeasurePreserving (draw (D x)) P (iid (D x) W) :=
      restrict_law Subtype.val_injective hW
    refine (h.measureReal_preimage (hm x).nullMeasurableSet).le.trans ?_
    simpa [A,measureReal_def] using hE x
  let R := fun x => (B x).indicator (fun _ => (1:ℝ))
  let F := fun x v => R x v - c x
  have hi (x) : Integrable (R x) P := (integrable_const _).indicator (hb x)
  have hi' (x) : Integrable (F x) P := (hi x).sub (integrable_const _)
  have hr (x) : (∫ v, R x v ∂P) = c x := integral_indicator_one (hb x)
  have hf (x) : (∫ v, F x v ∂P) = 0 := by
    simp only [F,integral_sub (hi x) (integrable_const _),hr,integral_const,probReal_univ,
      one_smul,sub_self]
  have hbound (x v) : |F x v| ≤ 1 := by
    have h₁ : 0 ≤ c x := measureReal_nonneg
    have h₂ : c x ≤ 1 := measureReal_le_one
    simp only [F,R,Set.indicator,abs_le]
    split <;> constructor <;> linarith
  have hi₂ (x y) : Integrable (fun v => F x v * F y v) P :=
    (hi' x).mul_bdd (hi' y).aestronglyMeasurable
      (ae_of_all _ fun v => (Real.norm_eq_abs _).le.trans (hbound y v))
  have hnear (x y) : (∫ v, F x v * F y v ∂P) ≤ p := by
    have hn (v) : F x v * F y v ≤ R x v - c x * F y v := by
      have hg : 0 ≤ R x v := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have he := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound y v)) hg
      change (R x v - c x) * F y v ≤ _
      linarith
    refine (integral_mono (hi₂ x y) ((hi x).sub ((hi' y).const_mul (c x))) hn).trans ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (hi x) ((hi' y).const_mul _),hr,integral_const_mul,hf,mul_zero,sub_zero]
    exact hc x
  have hfar (x y) (h : 2*r ≤ radius x y) : (∫ v, F x v * F y v ∂P) = 0 := by
    have hh : IndepFun (draw (D x)) (draw (D y)) P :=
      (independent hW).indepFun_finset _ _ (hD x y h) (fun i => measurable_pi_apply i)
    let G := fun x v => (A x).indicator (fun _ => (1:ℝ)) v - c x
    have hg (x) : Measurable (G x) := (measurable_const.indicator (hm x)).sub measurable_const
    have he (x) : F x = G x ∘ draw (D x) := by
      ext v
      simp only [F,R,B,G,Function.comp_apply,Set.indicator,Set.mem_preimage]
      split_ifs <;> first | rfl | contradiction
    have hxy : IndepFun (F x) (F y) P := by rw [he x,he y]; exact hh.comp (hg x) (hg y)
    rw [hxy.integral_fun_mul_eq_mul_integral (hi' x).aestronglyMeasurable
      (hi' y).aestronglyMeasurable,hf,zero_mul]
  obtain ⟨hint,hv⟩ := field_variance hp F hi₂ hnear hfar
  let U := {v | (δ*(L:ℝ)^2)^2 ≤ (∑ x, F x v)^2}
  have hs : excess (fun x => draw (D x) ⁻¹' E x) δ ⊆ U := by
    intro v h
    change (δ*(L:ℝ)^2)^2 ≤ (∑ x, F x v)^2
    apply pow_le_pow_left₀ (by positivity)
    have hc' : (∑ x, c x) ≤ (L:ℝ)^2 * δ := by
      refine (sum_le_sum fun x _ => (hc x).trans hpd).trans_eq ?_
      simp [Torus,sq]
    change 2 * δ * (L:ℝ)^2 < ∑ x, (draw (D x) ⁻¹' E x).indicator (fun _ => (1:ℝ)) v at h
    have hr' : 2 * δ * (L:ℝ)^2 < ∑ x, R x v :=
      lt_of_lt_of_le h (sum_le_sum fun x _ => by
        by_cases hx : draw (D x) v ∈ E x
        · have h' : draw (D x) v ∈ A x := subset_toMeasurable _ _ hx
          simp [R,B,Set.indicator,Set.mem_preimage,hx,h']
        · simp [R,B,Set.indicator,Set.mem_preimage,hx]; split <;> norm_num)
    simp only [F,sum_sub_distrib]
    linarith
  have hu := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
    hint ((δ*(L:ℝ)^2)^2)).trans hv
  refine (measureReal_mono hs).trans ?_
  rw [← mul_le_mul_iff_right₀ (show 0 < (δ*(L:ℝ)^2)^2 by positivity)]
  exact hu.trans_eq (by field_simp)

end DirtyBH.Optics
