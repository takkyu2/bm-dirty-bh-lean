module

public import DirtyBH.Anchor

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

def siteEnergy (μ : ℝ) (hs : ∀ x y, J x y = J y x) (x : I) (v : I → ℝ) :=
  let B := resolveAt μ hs v
  B.e (Classical.choose (B.atOne x))

theorem siteEnergy.get (μ : ℝ) (hs : ∀ x y, J x y = J y x) (x : I) (v : I → ℝ) :
    ∃ (B : Basis (ham v μ J)) (i : Conf I), First B 1 i ∧ B.e i = siteEnergy μ hs x v :=
  ⟨resolveAt μ hs v,_,Classical.choose_spec ((resolveAt μ hs v).atOne x),rfl⟩

theorem First.compare (hi : First B 1 i) (hj : First C 1 j)
    (hv : ∀ x, v x ≤ v' x+z) : B.e i ≤ C.e j+z := by
  have hh := sum_nonneg (s := univ) (fun m _ => hi.variational (rowAt (C.ket j) m))
  have hf (w : I → ℝ) : siteForm (detune v μ (B.e i)) J w ≤
      siteForm (detune v' μ (B.e i-z)) J w := by
    unfold siteForm
    exact sub_le_sub_right (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
      (by unfold detune; linarith only [hv x]) (sq_nonneg (w x))) _
  have he := hh.trans (sum_le_sum (fun m _ => hf _))
  rw [ket_deficit,hj.sector] at he
  linarith only [he]

theorem siteEnergy.compare (μ : ℝ) (hs : ∀ x y, J x y = J y x) (x : I)
    (hv : ∀ y, v y ≤ v' y+z) : siteEnergy μ hs x v ≤ siteEnergy μ hs x v'+z := by
  obtain ⟨B,i,hi,he⟩ := siteEnergy.get μ hs x v
  obtain ⟨C,j,hj,hf⟩ := siteEnergy.get μ hs x v'
  rw [← he,← hf]
  exact hi.compare hj hv

theorem siteEnergy.lower (μ : ℝ) (g : Layout dist J t) (x : I)
    (hv : ∀ y, μ+4*t ≤ v y) : 0 ≤ siteEnergy μ g.symm x v := by
  obtain ⟨B,i,hi,he⟩ := siteEnergy.get μ g.symm x v
  rw [← he,← B.energy,ham_rows]
  refine sum_nonneg fun m _ => le_trans ?_ (site_floor g.nn g.symm g.weight _ _)
  exact sum_nonneg fun y _ => mul_nonneg (by unfold detune; linarith only [hv y]) (sq_nonneg _)

end DirtyBH.Res
