module

public import DirtyBH.UniformAt

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {dist : I → I → ℕ} {m : ℕ} {b : ℝ}

theorem margin_prob (I : Type) [Fintype I] (hW : 0 < W) (he : 0 ≤ η) (hw : η ≤ W) :
    1 - Fintype.card I*(η/W) ≤ (iid I W).real (box I (-W+η) (W-η)) := by
  have hm : MeasurableSet (box I (-W+η) (W-η)) := measurableSet_Icc
  have hh : box I (-W+η) (W-η) ⊆ box I (-W) W :=
    Set.Icc_subset_Icc (fun _ => le_add_of_nonneg_right he) (fun _ => sub_le_self _ he)
  rw [iid_eq I hW,measureReal_def,_root_.smul_apply,smul_eq_mul,Measure.restrict_apply hm,
    Set.inter_eq_self_of_subset_left hh,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),← measureReal_def,vol_box _
      (by linarith : -W+η ≤ W-η),inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  rw [show W-η-(-W+η)=2*W-2*η by ring]
  linarith only [diff_pow hW he hw (Fintype.card I)]

theorem uniform_prob (g : Layout dist J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ b : ℝ) (m : ℕ) (hm : 41 ≤ m) :
    (iid I W).real {v | ¬ uniformAt dist J t μ β b m v} ≤
      ((Fintype.card I:ℝ)+1) * (Fintype.card I*fail m) := by
  let _ := iid_prob (I := I) hW
  let E := fun (j : Fin (Fintype.card I+1)) (x : I) =>
    {v | ¬near dist J t (μ-2*(j.val:ℝ)*(64*b)) β (len m) (Scale.rate m) v x}
  rw [show {v | ¬ uniformAt dist J t μ β b m v} = ⋃ j, ⋃ x, E j x by
    ext v; simp [E,uniformAt]]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hh (j) := (measureReal_iUnion_fintype_le (μ := iid I W) (E j)).trans
    (sum_le_sum (fun i _ => near_wide hW ht ht' hb _ m hm g i))
  refine (sum_le_sum (fun j _ => hh j)).trans_eq ?_
  simp

def ordinary (dist : I → I → ℕ) (J : I → I → ℝ) (W t μ β b : ℝ) (m : ℕ) :=
  {v | (∀ i, |v i| ≤ W-allowance I b) ∧ uniformAt dist J t μ β b m v}

theorem ordinary_prob (g : Layout dist J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hβ : 0 ≤ β) (μ : ℝ) (hdeep : 41 ≤ m) (hb : 0 < b) (ha : allowance I b ≤ W)
    (ha' : Fintype.card I*(allowance I b/W) ≤ 1/4)
    (hm : ((Fintype.card I:ℝ)+1) * (Fintype.card I*fail m) ≤ 1/4) :
    1/2 ≤ (iid I W).real (ordinary dist J W t μ β b m) := by
  let _ := iid_prob (I := I) hW
  let e := allowance I b
  have hi : box I (-W+e) (W-e) ⊆ ordinary dist J W t μ β b m ∪
      {v | ¬ uniformAt dist J t μ β b m v} := by
    intro v hv
    by_cases hh : uniformAt dist J t μ β b m v
    · exact .inl ⟨fun i => abs_le.mpr ⟨by change -(W-e) ≤ v i; linarith only [hv.1 i],hv.2 i⟩,hh⟩
    exact .inr hh
  have he := (margin_prob I hW (by unfold allowance; positivity) ha).trans
    ((measureReal_mono hi).trans (measureReal_union_le _ _))
  linarith only [he,ha',hm,uniform_prob g hW ht ht' hβ μ b m hdeep]

end DirtyBH.Res
