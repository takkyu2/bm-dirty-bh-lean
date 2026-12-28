module

public import DirtyBH.Approx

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

variable {n : ℕ}

def patchAt (x : Torus L) (i : Patch n) := shift x i.val

theorem patch_at (x : Torus L) (hl : 4 * len n < L) :
    Function.Injective (patchAt (n := n) x) ∧ patchAt x (root n) = x ∧
      (∀ z : Patch n, disp x (patchAt x z) = z.val) ∧
      (∀ y, y ∈ ball radius x (len n) ↔ y ∈ Set.range (patchAt (n := n) x)) ∧
      ∀ i j : Patch n, bond t (patchAt x i) (patchAt x j) = localJ t n i j := by
  obtain ⟨e,he,hx,hd,hr,hj⟩ := located (t := t) x hl
  have hh : patchAt x = e := funext fun i => shift_eq (hd i)
  rw [hh]
  exact ⟨he,hx,hd,hr,hj⟩

def spatial (F : Torus L → ℝ) := (∑ x, F x)/(L:ℝ)^2

def patchMean (F : (Patch n → ℝ) → ℝ) (v : Torus L → ℝ) :=
  spatial fun x => F (v ∘ patchAt x)

theorem iid_patch (hW : 0 < W) (hl : 4 * len n < L) (x : Torus L)
    (F : (Patch n → ℝ) → ℝ) (hc : Continuous F) :
    (∫ v, F (v ∘ patchAt x) ∂iid (Torus L) W) = ∫ v, F v ∂iid (Patch n) W := by
  have hi := (patch_at (t := 0) x hl).1
  have hr : MeasurePreserving (fun v => v ∘ patchAt x) (iid (Torus L) W) (iid (Patch n) W) :=
    restrict_law hi hW
  have hh := integral_map (μ := iid (Torus L) W) hr.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hr.map_eq] at hh
  exact hh.symm

theorem patch_hist (hW : 0 < W) {F : (Patch n → ℝ) → ℝ} (hc : Continuous F)
    (hb : ∀ v, |F v| ≤ 1) (hl : 4 * len n < L) :
    let P := iid (Torus L) W
    let m := ∫ v, F v ∂iid (Patch n) W
    Integrable (fun v => (patchMean F v - m)^2) P ∧
    (∫ v, (patchMean F v - m)^2 ∂P) ≤ (cap (2*len n):ℝ)*4/(L:ℝ)^2 := by
  intro P m
  let _ := iid_prob (I := Torus L) hW
  let _ := iid_prob (I := Patch n) hW
  have hm : |m| ≤ 1 := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono
      (iid_int hW hc.abs) (integrable_const _) hb).trans_eq (by simp))
  let G := fun x (v : Torus L → ℝ) => F (v ∘ patchAt x) - m
  have hg (x) : Continuous (G x) :=
    (hc.comp (continuous_pi fun _ => continuous_apply _)).sub continuous_const
  have hi (x y) : Integrable (fun v => G x v * G y v) P := iid_int hW ((hg x).mul (hg y))
  have hd (x y) : (∫ v, G x v * G y v ∂P) ≤ 4 := by
    have hu (x v) : |G x v| ≤ 2 := (abs_sub _ _).trans ((add_le_add (hb _) hm).trans_eq (by norm_num))
    refine (integral_mono (hi x y) (integrable_const 4) (fun v => ?_)).trans_eq (by simp)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (hu x v) (hu y v) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hz (x y : Torus L) (h : 2*len n ≤ radius x y) : (∫ v, G x v * G y v ∂P) = 0 := by
    let D := fun x : Torus L => ball radius x (len n)
    have hx (x : Torus L) (i : Patch n) : patchAt x i ∈ D x :=
      ((patch_at (t := 0) x hl).2.2.2.1 _).mpr ⟨i,rfl⟩
    let f := fun x (v : D x → ℝ) => F (fun i => v ⟨patchAt x i,hx x i⟩) - m
    have hf (x) : Measurable (f x) :=
      ((hc.comp (continuous_pi fun _ => continuous_apply _)).sub continuous_const).measurable
    have he : IndepFun (draw (D x)) (draw (D y)) P :=
      (independent hW).indepFun_finset _ _ (disjoint_balls (torus (t := 0) le_rfl) h)
        (fun i => measurable_pi_apply i)
    have he' : IndepFun (G x) (G y) P := he.comp (hf x) (hf y)
    rw [he'.integral_fun_mul_eq_mul_integral (hg x).aestronglyMeasurable
      (hg y).aestronglyMeasurable]
    have hm' : (∫ v, G x v ∂P) = 0 := by
      unfold G P
      have hc' : Continuous (fun v : Torus L → ℝ => F (v ∘ patchAt x)) :=
        hc.comp (continuous_pi fun _ => continuous_apply _)
      rw [integral_sub (iid_int hW hc')
        (integrable_const _),iid_patch hW hl x F hc,integral_const,probReal_univ,one_smul]
      exact sub_self _
    rw [hm',zero_mul]
  obtain ⟨hint,hvar⟩ := field_variance (by norm_num : (0:ℝ) ≤ 4) G hi hd hz
  have hp : 0 < L := by omega
  have he (v : Torus L → ℝ) : (patchMean F v - m)^2 = (∑ x, G x v)^2 / ((L:ℝ)^2)^2 := by
    rw [← div_pow]
    congr 1
    simp only [patchMean,spatial,G,sum_sub_distrib,sum_const,card_univ,Torus,
      Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    field_simp
  simp_rw [he]
  refine ⟨hint.div_const _,?_⟩
  rw [integral_div]
  exact (div_le_div_of_nonneg_right hvar (by positivity)).trans_eq (by field_simp)

theorem sample_patch (hW : 0 < W) {F : (Patch n → ℝ) → ℝ} (hc : Continuous F)
    (hb : ∀ v, |F v| ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ ω ∂quenched W, ∀ᶠ L in atTop, |patchMean F (window L ω) - ∫ v, F v ∂iid (Patch n) W| < ε := by
  let _ := quenched_prob hW
  let E := fun L => {v : Torus L → ℝ | ε^2 ≤ (patchMean F v - ∫ x, F x ∂iid (Patch n) W)^2}
  have hl (L : ℕ) (hL : 4*len n < L) :
      (quenched W).real {ω | window L ω ∈ E L} ≤ ((cap (2*len n):ℝ)*4/ε^2)*(1/(L:ℝ)^2) := by
    let _ := iid_prob (I := Torus L) hW
    obtain ⟨hi,hv⟩ := patch_hist hW hc hb hL
    have hh := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
      hi (ε^2)).trans hv
    refine (field_prob inject_place hW (E L)).trans ?_
    rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos he)]
    exact hh.trans_eq (by field_simp)
  have hs : Summable fun L => (quenched W).real {ω | window L ω ∈ E L} := by
    apply Summable.of_norm_bounded_eventually
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left ((cap (2*len n):ℝ)*4/ε^2))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop (4*len n)] with L hL
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact hl L hL
  filter_upwards [aefin hs] with ω h
  filter_upwards [h] with L hL
  have h' : (patchMean F (window L ω) - ∫ v, F v ∂iid (Patch n) W)^2 < ε^2 := lt_of_not_ge hL
  exact (sq_lt_sq.mp h').trans_eq (abs_of_pos he)


theorem few_faults (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) (hn : Enough W t n) :
    ∀ᵐ ω ∂quenched W, ∀ᶠ L in atTop,
      window L ω ∉ excess (centred W t μ β radius (bond t) n) (eps n) := by
  let _ := quenched_prob hW
  let E := fun L => excess (centred W t μ β (radius (L := L)) (bond t) n) (eps n)
  apply aefin (s := fun L => {ω | window L ω ∈ E L})
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
      ((cap (2*len (n+1)):ℝ)*eps n/(eps n)^2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0] with L hl
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  refine (field_prob inject_place hW (E L)).trans ?_
  let D := fun x : Torus L => ball radius x (len (n+1))
  let g := torus (L := L) ht.le
  exact excess_prob hW (eps_pos n).le (eps_pos n) le_rfl D
    (fun _ _ he => disjoint_balls g he)
    (fun x => flaw W t μ β (sub radius (D x)) (sub (bond t) (D x)) n)
    (fun x => flaw_prob (g.subgraph _) hW ht ht' hb μ hn (size g (len_pos (n+1)) x)) hl

end DirtyBH.Optics
