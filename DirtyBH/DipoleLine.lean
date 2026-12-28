module

public import DirtyBH.Position

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Band
variable {v : I → ℝ} {B : Basis (ham v μ J)} {j k : Conf I} {F : Vec I} {x : I} {g d C : ℝ}

theorem Second.force (h : Second B j k g) (hJ : ∀ a b, 0 ≤ J a b) (hg : 0 < g)
    (hd : B.e k - B.e j ≤ d^2*g) (hd₀ : 0 ≤ d) (hs : d ≤ 1)
    (hf : ∀ m, |F m| ≤ C) (hc : 0 ≤ C)
    (he : 0 ≤ η) (ht : 3*d*C ≤ η^3/2) (hx : η ≤ |occ B x j k|)
    (hy : η ≤ |rotate B.U (diagonal F) k k - rotate B.U (diagonal F) j j|) :
    η^3/4 ≤ |rotate B.U (diagonal F) j k| := by
  have hu := pow_le_pow_left₀ he hx 2
  rw [sq_abs] at hu
  have hv := (mul_le_mul hu hy he (sq_nonneg _)).trans (h.contrast hJ hg hd hd₀ hs hf hc x)
  linarith only [ht,hv]

theorem Second.force_root (h : Second B j k g) (hJ : ∀ a b, 0 ≤ J a b) (hg : 0 < g)
    (hd : B.e k - B.e j ≤ d^2*g) (hd₀ : 0 ≤ d) (hs : d ≤ 1) (y : I)
    (he : 0 ≤ η) (ht : 3*d ≤ η^3/2) (hx : η ≤ |occ B x j k|)
    (hy : η ≤ |density B y k - density B y j|) : η^3/4 ≤ |occ B y j k| := by
  simp only [density,occ,hop,occupied] at hy ⊢
  exact h.force hJ hg hd hd₀ hs (F := fun m => pop m y)
    (fun m => by unfold pop; split <;> norm_num) zero_le_one he (by simpa using ht) hx hy

variable {n p : ℕ} {δ : ℝ} {w : Packet p}
    {z : Patch (n+1) → ℝ} {D : Basis (ham z μ (localJ t (n+1)))}
    {r l : Conf (Patch (n+1))} {a : Bool} {b : Patch (n+1)}

theorem Second.dipole (h : Second D r l g) (hj : uniqueLow D r)
    (hw : windowed w) (ht : 0 < t) (hg : 0 < g)
    (hd : D.e l - D.e r ≤ d^2*g) (hd₀ : 0 ≤ d) (hs : d ≤ 1)
    (he : 0 ≤ η) (hε : 3*d*budget n ≤ η^3/2)
    (hx : η ≤ |occ D b r l|) (hy : η ≤ |density D (root _) l - density D (root _) r|)
    (hz : η ≤ |rotate D.U (diagonal (Res.position a n)) l l -
      rotate D.U (diagonal (Res.position a n)) r r|)
    (ha : η ≤ wave w (D.e l - D.e r)) (hb : ∀ E, g ≤ E → |wave w E| ≤ δ)
    (hδ : 0 ≤ δ) (hr : budget n * δ ≤ η^7/32) :
    η^7/32 ≤ |localDip w t μ a n z| := by
  have hJ := (patch_g ht (n+1)).nn
  have hx' := h.force_root hJ hg hd hd₀ hs (root _) he
    ((le_mul_of_one_le_right (by positivity) (budget_one n)).trans hε) hx hy
  have hz' := h.force hJ hg hd hd₀ hs (position_le a n) (budget_pos n).le he hε hx hz
  have h₁ := mul_le_mul hx' hz' (by positivity) (abs_nonneg _)
  have h₂ := mul_le_mul h₁ (ha.trans (le_abs_self _)) he (by positivity)
  rw [← abs_mul,← abs_mul] at h₂
  have h₃ := h.position hj hw hb hδ a
  have h₄ := (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).le.trans h₃)
  linarith only [h₄,hr,h₂]

end DirtyBH.Res
