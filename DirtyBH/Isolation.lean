module

public import DirtyBH.Counts

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : I → ℝ} {G : ℝ}

def swing0 (J : I → I → ℝ) (μ G : ℝ) (v : I → ℝ) :=
  count0 (ham v (μ+G) J) - count0 (ham v (μ-G) J)

theorem swing_limit (μ G : ℝ) (hs : ∀ i j, J i j = J j i) (v : I → ℝ) :
    Tendsto (fun β => swing J μ β G v) atTop (𝓝 (swing0 J μ G v)) :=
  (count0_lim (ham_symm v (μ+G) hs)).sub (count0_lim (ham_symm v (μ-G) hs))

theorem Basis.cone (B : Basis (ham v μ J)) (hg : 0 < G) (hs : swing0 J μ G v < 1)
    {i : Conf I} (hi : ∀ k, B.e i ≤ B.e k) (k : Conf I) :
    B.e i + G*|B.q k - B.q i| ≤ B.e k := by
  obtain ⟨p,_,hp,_,hm,_⟩ := B.straddle G
  obtain ⟨_,m,_,hn,_,hl⟩ := B.straddle (-G)
  rw [← sub_eq_add_neg] at hn
  have hp' : B.q i ≤ B.q p := by
    apply le_of_mul_le_mul_left _ hg
    linarith only [hm i,hi p]
  have hm' : B.q m ≤ B.q i := by
    apply le_of_mul_le_mul_left _ hg
    linarith only [hl i,hi m]
  have he : B.q p ≤ B.q m := by
    by_contra! h
    unfold swing0 at hs
    linarith only [hp,hn,hs,B.unit_step h]
  have e₁ : B.q i = B.q p := by linarith only [hp',hm',he]
  have e₂ : B.q i = B.q m := by linarith only [hp',hm',he]
  rcases le_total (B.q i) (B.q k) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),e₁]
    linarith only [hm k,hi p]
  · rw [abs_of_nonpos (sub_nonpos.mpr h),e₂]
    linarith only [hl k,hi m]

theorem Basis.isolate (B : Basis (ham v μ J)) (hg : 0 < G) (hs : swing0 J μ G v < 1)
    {i : Conf I} (hi : ∀ k, B.e i ≤ B.e k) :
    charged B (B.e i) (B.q i) G := by
  refine ⟨hi,fun j hj => le_trans ?_ (B.cone hg hs hi j)⟩
  refine add_le_add_right (le_mul_of_one_le_right hg.le ?_) _
  rcases hj.lt_or_gt with h|h
  · linarith [B.unit_step h,neg_le_abs (B.q j-B.q i)]
  · linarith [B.unit_step h,le_abs_self (B.q j-B.q i)]

theorem isolated (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hg : 0 < G) (hw : swing0 J μ G v < 1) :
    ∃ B : Basis (ham v μ J), ∃ i, (∀ j, j ≠ i → B.e i + G ≤ B.e j) ∧
      (∀ j, B.e i + G*|B.q j - B.q i| ≤ B.e j) := by
  obtain ⟨B⟩ := resolved (ham_symm v μ hs) (charge_ham v μ J)
  obtain ⟨i,_,hi⟩ := exists_min_image univ B.e univ_nonempty
  have hi' := fun j => hi j (mem_univ j)
  exact ⟨B,i,fun _ h => full_gap hJ (B.isolate hg hw hi') rfl h,B.cone hg hw hi'⟩

end DirtyBH.Res
