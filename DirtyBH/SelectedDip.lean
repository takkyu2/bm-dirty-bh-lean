module

public import DirtyBH.Mesh

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

section
variable {v : I → ℝ}

theorem moved_occ (B : Basis (ham v μ J)) (z : ℝ) (x : I) (j k : Conf I) :
    occ (B.move z) x j k = occ B x j k := rfl

theorem moved_source (B : Basis (ham v μ J)) (z : ℝ) (x : I) (j k : Conf I) :
    source (B.move z) x j k = source B x j k := rfl

theorem moved_density (B : Basis (ham v μ J)) (z : ℝ) (x : I) (j : Conf I) :
    density (B.move z) x j = density B x j := rfl

theorem moved_unit (B : Basis (ham v μ J)) (z : ℝ) : (B.move z).U = B.U := rfl
theorem forced_at {B : Basis (ham v μ J)} {j k i : Conf I} {b : I} {g c s u : ℝ}
    (h : Second B j k g) (hJ : ∀ m n, 0 ≤ J m n) (hs : Cross (B.move s) i j)
    (hn : source B b i j ≠ 0)
    (h₁ : density B b i + density B b j ≤ c) (h₂ : 8*c ≤ source B b i k^2)
    (hu : 0 ≤ u) (h₄ : u*(B.e k-B.e j) ≤ 1/2)
    (h₅ : Real.exp (-u*g) ≤ |source B b i j| * c) :
    |source B b i j| * c ≤ |occ B b j k| := by
  have hh := hs.forced (moved_second h s) hJ (x := b) (a := c)
    (by rwa [moved_source]) (by rwa [moved_density,moved_density])
    (by rwa [moved_source]) hu (by rwa [moved_diff h.sector]) (by rwa [moved_source])
  rwa [moved_occ,moved_source] at hh

end

open Band
variable {n p : ℕ} {w : Packet p} {v : Patch (n+1) → ℝ}
    {B : Basis (ham v μ (localJ t (n+1)))} {i j k : Conf (Patch (n+1))}
    {a : Bool} {b : Patch (n+1)} {g d c u s z δ : ℝ}

theorem shifted_dip (w : Packet p) (v : Patch (n+1) → ℝ) (t μ s : ℝ) (a : Bool) :
    localDip w t μ a n (v + fun _ => -s) = localDip w t (μ+s) a n v := by
  simp only [localDip,dip,localGram,shift_pot,sub_neg_eq_add]

set_option maxHeartbeats 550000 in
/-- Use the crossing at s to produce mixing, and the nearby chemical shift z
to select the single charge sector in the actual spectral probe. -/
theorem selected_dip (h : Second B j k g)
    (hs : Cross (B.move s) i j) (hz : uniqueLow (B.move z) j)
    (hw : windowed w) (ht : 0 < t) (hg : 0 < g)
    (hd : B.e k - B.e j ≤ d^2*g) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (he : 0 < η) (hε : 3*d*budget n ≤ η^3/2)
    (h₁ : density B b i + density B b j ≤ c) (h₂ : 8*c ≤ source B b i k^2)
    (h₃ : η ≤ |source B b i j| * c) (hu : 0 ≤ u) (h₄ : u*(B.e k-B.e j) ≤ 1/2)
    (h₅ : Real.exp (-u*g) ≤ |source B b i j| * c)
    (hy : η ≤ |density B (root _) k - density B (root _) j|)
    (hF : η ≤ |rotate B.U (diagonal (Res.position a n)) k k -
      rotate B.U (diagonal (Res.position a n)) j j|)
    (ha : η ≤ wave w (B.e k - B.e j)) (hb : ∀ E, g ≤ E → |wave w E| ≤ δ)
    (hδ : 0 ≤ δ) (hr : budget n * δ ≤ η^7/32) :
    η^7/32 ≤ |localDip w t μ a n (v + fun _ => -z)| := by
  have hJ := (patch_g ht (n+1)).nn
  have hn : source B b i j ≠ 0 := fun h' => by simp [h',he.not_ge] at h₃
  have h₆ := forced_at h hJ hs hn h₁ h₂ hu h₄ h₅
  rw [shifted_dip]
  refine (moved_second h z).dipole (a := a) (b := b) hz hw ht hg
    (by rwa [moved_diff h.sector]) hd₀ hd₁ he.le hε ?_ ?_ ?_ ?_ hb hδ hr
  · rw [moved_occ]; exact h₃.trans h₆
  · simp only [moved_density]; exact hy
  · simp only [moved_unit]; exact hF
  · rw [moved_diff h.sector]; exact ha

end DirtyBH.Res
