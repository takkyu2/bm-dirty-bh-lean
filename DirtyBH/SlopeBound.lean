module

public import DirtyBH.GridBase
public import DirtyBH.LocalTest

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {d : I → I → ℕ}

omit [DecidableEq I] in
theorem sparse_grid (g : Layout d J t) : Sparse J where
  self := g.diag
  sym := g.symm
  deg i := by
    obtain ⟨f,_,_,ha⟩ := g.charts i
    obtain ⟨u,hu,h⟩ := ha i
    rw [← show spokes.card = 4 by decide]
    exact card_le_card_of_injOn u (fun _ hj => (spokes_spec _).mpr
      (h _ (mem_filter.mp hj).2).1) hu.injOn

def tiltZ (z : ℤ) := (32:ℝ)^z + (32:ℝ)^(-z)

theorem tiltZ_nn (z : ℤ) : 0 ≤ tiltZ z := by unfold tiltZ; positivity

theorem tiltZ_nat (z : ℤ) : tiltZ z = (32:ℝ)^z.natAbs + ((32:ℝ)^z.natAbs)⁻¹ := by
  rw [← zpow_natCast,← _root_.zpow_neg]
  rcases le_total 0 z with h|h
  · rw [show (z.natAbs:ℤ) = z by omega]; rfl
  · rw [show (z.natAbs:ℤ) = -z by omega,neg_neg,add_comm]; rfl

theorem tiltZ_le {z w : ℤ} (h : z.natAbs ≤ w.natAbs) : tiltZ z ≤ tiltZ w := by
  rw [tiltZ_nat,tiltZ_nat]
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) h
  have he : 1 ≤ (32:ℝ)^z.natAbs * (32:ℝ)^w.natAbs :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr he)]

theorem tiltZ_step (z : ℤ) :
    tiltZ (z+1) + tiltZ (z + -1) = (32 + 1/32)*tiltZ z := by
  unfold tiltZ
  simp only [neg_add,neg_neg,zpow_add₀ (by norm_num : (32:ℝ) ≠ 0),_root_.zpow_neg_one,zpow_one]
  ring

def tilt2 (z : Site) := tiltZ z.1 + tiltZ z.2

theorem tilt2_nn (z : Site) : 0 ≤ tilt2 z := add_nonneg (tiltZ_nn _) (tiltZ_nn _)

theorem tilt_spokes (z : Site) : ∑ e ∈ spokes, tilt2 (z+e) ≤ 39 * tilt2 z := by
  simp [spokes,tilt2]
  linarith only [tiltZ_step z.1,tiltZ_step z.2,tiltZ_nn z.1,tiltZ_nn z.2]

omit [DecidableEq I] in
theorem slope_grid (g : Layout d J t) : Slopes d J := by
  intro x
  obtain ⟨f,hf,_,ha⟩ := g.charts x
  refine ⟨fun i => tilt2 (f i),fun i => tilt2_nn _,?_,?_,?_⟩
  · have h := hf x
    rw [g.self] at h
    rw [show f x = (0,0) by ext <;> simp only <;> omega]
    norm_num [tilt2,tiltZ]
  · intro i hi
    rw [mem_ball,← hf] at hi
    unfold tilt2
    rcases le_total (f i).1.natAbs (f i).2.natAbs with h|h
    · refine le_add_of_nonneg_of_le (tiltZ_nn _) ?_
      rw [tiltZ_nat]
      exact le_add_of_le_of_nonneg (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    · refine le_add_of_le_of_nonneg ?_ (tiltZ_nn _)
      rw [tiltZ_nat]
      exact le_add_of_le_of_nonneg (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  · intro i _
    obtain ⟨u,hu,h⟩ := ha i
    have hs : (mates J i).image u ⊆ spokes := by
      intro e he
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      exact (spokes_spec _).mpr (h j (mem_mates.mp hj)).1
    refine le_trans ?_ (tilt_spokes (f i))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => tilt2_nn _))
    rw [sum_image hu.injOn]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨h₁,h₂⟩ := (h j (mem_mates.mp hj)).2
    exact add_le_add (tiltZ_le h₁) (tiltZ_le h₂)

end DirtyBH.Barrier
