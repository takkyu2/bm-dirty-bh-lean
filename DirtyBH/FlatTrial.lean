module

public import DirtyBH.SiteEnergy

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v v' : I → ℝ} {B : Basis (ham v μ J)} {C : Basis (ham v' μ J)}
    {i j : Conf I} {x : I} {z : ℝ} {dist : I → I → ℕ}

variable {S T : Finset I} {a : I → ℝ} {τ : ℝ}

def flatVec (S : Finset I) := fun i => if i ∈ S then (1 : ℝ) else 0

theorem flat_form (S : Finset I) (a : I → ℝ) (J : I → I → ℝ) :
    siteForm a J (flatVec S) = ∑ i ∈ S, a i - ∑ i ∈ S, ∑ j ∈ S, J i j := by
  have hh (f : I → ℝ) : (∑ i, f i * flatVec S i) = ∑ i ∈ S, f i := by
    simp [flatVec]
  have he (i : I) : flatVec S i ^ 2 = flatVec S i := by unfold flatVec; split <;> norm_num
  rw [siteForm]
  simp_rw [he,hh]
  congr 1
  simp_rw [← sum_mul,hh]

omit [DecidableEq I] in
theorem lost_bonds (g : Layout dist J t) (ht : T ⊆ S)
    (hi : ∀ i ∈ T, 4*t ≤ ∑ j ∈ S, J i j) :
    T.card * (4*t) ≤ ∑ i ∈ S, ∑ j ∈ S, J i j := by
  calc
    _ = ∑ _i ∈ T, 4*t := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, ∑ j ∈ S, J i j := sum_le_sum hi
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => sum_nonneg fun j _ => g.nn i j)

theorem siteEnergy.upper (g : Layout dist J t) (x : I)
    (hp : 0 < S.card) (ht : T ⊆ S) (hi : ∀ i ∈ T, 4*t ≤ ∑ j ∈ S, J i j)
    (hv : ∀ i ∈ S, v i ≤ μ+4*t)
    (hτ : S.card*(4*t-τ) ≤ T.card*(4*t)) : siteEnergy μ g.symm x v ≤ τ := by
  obtain ⟨B,i,hi',he⟩ := siteEnergy.get μ g.symm x v
  have hn := hi'.variational (flatVec S)
  rw [flat_form,he] at hn
  have hu : (∑ j ∈ S, detune v μ (siteEnergy μ g.symm x v) j) ≤
      S.card*(4*t-siteEnergy μ g.symm x v) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun j hj => by unfold detune; linarith only [hv j hj]
  apply le_of_mul_le_mul_left _ (show 0 < (S.card:ℝ) by exact_mod_cast hp)
  linarith only [hn,hu,lost_bonds g ht hi,hτ]

end DirtyBH.Res
