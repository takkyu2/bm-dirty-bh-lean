module

public import DirtyBH.Exchange

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Function
variable {E G N : ℝ} {B : Basis H} {A D : Mat I}

def defect (H A D : Mat I) (u : ℝ) :=
  tr2 H D A u * part H (u+u) -
    trace (heat H (u+u)*D) * trace (heat H (u+u)*A)

theorem bulk_id (H A D : Mat I) (u : ℝ) :
    trace (hot H H u * (first D * (hot H H u * first A))) -
    trace (hot H H u * (first D * (hot H H u * other A))) = defect H A D u := by
  simp only [hot,first,other,← mul_kronecker_mul,trace_kronecker,mul_one,one_mul,
    defect,tr2,part,← heat_mul,← mul_assoc]
  rw [trace_mul_cycle _ _ (heat H u)]

theorem charged.defect_le (h : charged B E N G) (hh : ∀ u, 0 ≤ u → Apply univ (hot H H u) 0)
    (hA : word A) (hD : word D) {m n : Conf I} (ha : A m n ≠ 0)
    (hm : mass n ≤ mass m) :
    dominated (4*E+G) (defect H A D) := by
  obtain ⟨s,X,c,_,hx,hx₁,hx₂,hx₃,hx₄⟩ := hA ∅
  obtain ⟨r,Y,f,hr,hy,hy₁,_,_,hy₄⟩ := hD s
  let z := splice s c f
  have es : ∀ i ∈ s, z i = c i := fun i hi => ite_eq_left hi
  have er : ∀ i ∈ r, z i = f i := fun i hi => ite_eq_right (disjoint_left.mp hr hi)
  have ec := excess_loc s z c es
  have he : 0 ≤ excess s z := by
    rw [ec]
    have he' : (0:ℝ) ≤ excess s c := by rw [← hx₃ _ _ ha]; linarith
    exact_mod_cast he'
  refine ⟨_,h.fees (Y := Y) ec hx₄ (fun p => ?_) r,fun u hu => ?_⟩
  · obtain ⟨U,V,hv,_⟩ := hy₄ p
    exact ⟨U,V,hv⟩
  have hs := switch_bulk hx hy hr (hh u hu)
  have hb := hs.bound s subset_union_right z he
  have hz := hs.pos (turn s z)
  have h' : bulk H X Y u z - bulk H X Y u (turn s z) ≤
      ∑ i ∈ s, fee (r ∪ s) s (bulk H X Y u) 0 z i := by
    unfold Wire.cost at hb
    split at hb <;> linarith
  have h₁ : X (turn s z) = other A :=
    (hx.loc _ _ fun i hi => by simp [turn,hi,es i hi]).trans hx₂
  have h₂ : Y (turn s z) = first D :=
    (hy.loc _ _ fun i hi => by simp [turn,disjoint_left.mp hr hi,er i hi]).trans hy₁
  rw [← bulk_id]
  simpa only [bulk,hx.loc _ _ es,hy.loc _ _ er,hx₁,hy₁,h₁,h₂] using h'

end DirtyBH.Res
