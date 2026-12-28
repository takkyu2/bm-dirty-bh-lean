module

public import DirtyBH.Branch

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {F : ℝ → Mat I} {D : ∀ z, Basis (F z)} {a : ℝ} {x : I} {l : ℝ → Conf I}

theorem Branch.cont_coords (hl : Branch D l a) (hf : shiftAt F x a) (k : Conf I) :
    ContinuousAt (fun z => coords D l a z k) a := by
  by_cases h : k = l a
  · subst k
    rw [show (fun z => coords D l a z (l a)) = _ from funext (coords_main D l a)]
    apply ContinuousAt.sqrt
    apply ContinuousAt.sub continuousAt_const
    exact tendsto_finsetSum (univ.erase (l a)) fun k hk => (hl.cont_other hf (mem_erase.mp hk).1).tendsto.pow 2
  · exact hl.cont_other hf h

theorem Branch.cont_row (hl : Branch D l a) (hf : shiftAt F x a) (k : Conf I) :
    ContinuousAt (fun z => row D l x a z k) a :=
  tendsto_finsetSum univ fun r _ => tendsto_const_nhds.mul (hl.cont_coords hf r).tendsto

theorem derive_mul_offset {f g : ℝ → ℝ} (hc : ContinuousAt g a) (h : f a = 0)
    (he : ∀ᶠ z in 𝓝 a, f z = (z-a)*g z) : HasDerivAt f (g a) a := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply hc.continuousWithinAt.tendsto.congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
  change z ≠ a at hn
  rw [slope_def_field,hz,h,sub_zero,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]

def tangent (B : Basis H) (x : I) (i k : Conf I) :=
  occ B x i k / (B.e i-B.e k)

theorem Branch.deriv_other (hl : Branch D l a) (hf : shiftAt F x a)
    {k : Conf I} (h : k ≠ l a) :
    HasDerivAt (fun z => coords D l a z k) (tangent (D a) x (l a) k) a := by
  by_cases he : level D l a = (D a).e k
  · unfold level at he
    rw [tangent,he,sub_self,div_zero]
    exact (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq (hl.other h he)
  have hn : ContinuousAt (fun z => level D l z - (D a).e k) a := hl.cont.sub continuousAt_const
  have hc := (hl.cont_row hf k).div hn (sub_ne_zero.mpr he)
  have hh := derive_mul_offset (f := fun z => coords D l a z k) hc
    (by simp [coords_base,h])
  simp only [Pi.div_apply,row_base,occ_comm _ x k (l a)] at hh
  apply hh
  filter_upwards [hf.eq D l k,hn.eventually_ne (sub_ne_zero.mpr he)] with z hz hnz
  rw [← mul_div_assoc,← hz,mul_div_cancel_left₀ _ hnz]

theorem Branch.deriv_coords (hl : Branch D l a) (hf : shiftAt F x a) (k : Conf I) :
    HasDerivAt (fun z => coords D l a z k) (tangent (D a) x (l a) k) a := by
  by_cases h : k = l a
  · subst k
    have hs (k) (hk : k ∈ univ.erase (l a)) :
        HasDerivAt (fun z => coords D l a z k ^ 2) 0 a := by
      have hn := (mem_erase.mp hk).1
      simpa [coords_base,hn] using! (hl.deriv_other hf hn).pow 2
    have hd := ((hasDerivAt_const a (1:ℝ)).sub (HasDerivAt.fun_sum hs)).sqrt
      (by simp [coords_base])
    rw [show (fun z => coords D l a z (l a)) = _ from funext (coords_main D l a)]
    simpa [tangent] using hd
  · exact hl.deriv_other hf h

end DirtyBH.Res
