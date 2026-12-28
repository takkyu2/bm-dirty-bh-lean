module

public import DirtyBH.Duhamel

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open Wire

open scoped Matrix.Norms.Operator
open NormedSpace
variable {α : Type} [Fintype α] [DecidableEq α]

def mixed (A B M : Sq α) (u : ℝ) := exp ((1-u) • A) * B * exp (u • M)

theorem mixed_ct (A B M : Sq α) : Continuous (mixed A B M) :=
  (((exp_cont A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (exp_cont M)

theorem product_diff (A M : Sq α) (u : ℝ) :
    HasDerivAt (fun v : ℝ => exp ((1-v) • A) * exp (v • M)) (mixed A (M-A) M u) u := by
  have hl := (hasDerivAt_exp_smul_const A (1-u)).scomp u ((hasDerivAt_id' u).const_sub 1)
  have hr := hasDerivAt_exp_smul_const' M u
  convert hl.mul hr using 1
  all_goals try rfl
  simp only [mixed,Function.comp_apply,neg_one_smul,neg_mul,Matrix.mul_assoc,
    Matrix.sub_mul,Matrix.mul_sub,neg_add_eq_sub]
  rfl

theorem perturb (A B : Sq α) (h : ℝ) :
    exp (A + h • B) - exp A = h • ∫ u in (0:ℝ)..1, mixed A B (A+h • B) u := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => product_diff A (A+h • B) u) ((mixed_ct _ _ _).intervalIntegrable 0 1)
  simp only [add_sub_cancel_left,sub_self,sub_zero,zero_smul,one_smul,exp_zero,mul_one,one_mul]
    at he
  rw [← he,← intervalIntegral.integral_smul]
  simp [mixed]

theorem exp_var {F : ℝ → Sq α} (x : ℝ) (B : Sq α) (h : ∀ r, F (x+r) = F x + r • B) :
    HasDerivAt (fun r => exp (F r)) (∫ u in (0:ℝ)..1, mixed (F x) B (F x) u) x := by
  let f := fun (r : ℝ) => mixed (F x) B (F x+r • B)
  have hc : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f mixed
    exact (((exp_cont (F x)).comp (continuous_const.sub continuous_snd)).mul continuous_const).mul
      (exp_continuous.comp (show Continuous (fun z : ℝ × ℝ => z.2 • (F x+z.1 • B)) by fun_prop))
  have hi : Continuous fun r => ∫ u in (0:ℝ)..1, f r u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have ht := (hi.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hf : f 0 = mixed (F x) B (F x) := by simp [f]
  rw [hf] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change _ = r⁻¹ • (exp (F (x+r)) - exp (F x))
  rw [h,perturb,inv_smul_smul₀ (show r ≠ 0 from hr)]

def tr : Sq α →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (traceLinearMap α ℝ ℝ)

theorem tr_mixed (A B : Sq α) :
    tr (∫ u in (0:ℝ)..1, mixed A B A u) = trace (exp A * B) := by
  have he (u : ℝ) : tr (mixed A B A u) = trace (exp A * B) := by
    change trace (exp ((1-u) • A) * B * exp (u • A)) = _
    rw [trace_mul_cycle,← Matrix.exp_add_of_commute _ _
      (((Commute.refl A).smul_left _).smul_right _),← add_smul,
      show u + (1-u) = 1 by ring,one_smul]
  erw [← (tr (α := α)).intervalIntegral_comp_comm ((mixed_ct A B A).intervalIntegrable 0 1 (μ := volume))]
  change (∫ u in (0:ℝ)..1, tr (mixed A B A u)) = _
  simp_rw [he]
  simp

theorem trace_var {F : ℝ → Sq α} (x : ℝ) (B : Sq α) (h : ∀ r, F (x+r) = F x + r • B) :
    HasDerivAt (fun r => trace (exp (F r))) (trace (exp (F x) * B)) x := by
  rw [← tr_mixed]
  exact tr.hasFDerivAt.comp_hasDerivAt _ (exp_var x B h)

end DirtyBH.Pressure
