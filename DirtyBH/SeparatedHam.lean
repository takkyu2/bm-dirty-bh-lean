module

public import DirtyBH.RightFactor

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Block
variable {O K : Type} [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
    {G : Mat O} {A : Mat K}


variable {e : I ⊕ O ≃ K} {J₀ : K → K → ℝ}

def pull {α β : Type} (J : β → β → ℝ) (f : α → β) : α → α → ℝ :=
  fun i j => J (f i) (f j)

theorem apart.ham_split (h : apart e J₀) (v : K → ℝ) (μ : ℝ) :
    decomposed e (ham v μ J₀) (ham (v ∘ L e) μ (pull J₀ (L e)))
      (ham (v ∘ R e) μ (pull J₀ (R e))) := by
  have hs (f : K → Mat K) : (∑ i, f i) = ∑ i, f (L e i) + ∑ i, f (R e i) := by
    rw [← e.sum_comp f,Fintype.sum_sum_type]
    rfl
  have hh : (∑ i, ∑ j, J₀ i j • hop i j) =
      (∑ i, ∑ j, pull J₀ (L e) i j • hop (L e i) (L e j)) +
      (∑ i, ∑ j, pull J₀ (R e) i j • hop (R e i) (R e j)) := by
    rw [hs]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [hs]
      simp [fun j => (h i j).1,pull]
    · refine sum_congr rfl fun i _ => ?_
      rw [hs]
      simp [fun j => (h j i).2,pull]
  have hl (U V : Mat I) : (U-V) ⊗ₖ (1:Mat O) = U ⊗ₖ (1:Mat O) - V ⊗ₖ (1:Mat O) :=
    map_sub (liftL O) U V
  have hr (U V : Mat O) : (1:Mat I) ⊗ₖ (U-V) = (1:Mat I) ⊗ₖ U - (1:Mat I) ⊗ₖ V :=
    map_sub (liftR I) U V
  rw [decomposed,ham,hh,map_sub,map_add,split_diag,ham,ham,hl,hr]
  simp only [map_sum,map_smul,split_hop,right_hop]
  ext m n
  simp only [Matrix.sum_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    kroneckerMap_apply,smul_eq_mul,mul_sum,sum_mul]
  simp only [mul_assoc, mul_left_comm]
  abel

end DirtyBH.Res
