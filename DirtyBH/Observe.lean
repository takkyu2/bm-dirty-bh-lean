module

public import DirtyBH.Land

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Set Band
variable {n P N : ℕ} {g : Packet P} {v : ℝ → Patch (n+1) → ℝ}
    {D : ∀ z, Basis (ham (v z) μ (localJ t (n+1)))}
    {i j k l : ℝ → Conf (Patch (n+1))}
    {x : Patch (n+1)} {a : Bool} {f : ℝ → ℝ} {δ p q b c K r w d z l₀ : ℝ}

structure Visible (n : ℕ) (g : Packet P) (h : Tolerances b p c K r w d η) where
  σ : ℝ
  time : ℝ
  leak : ℝ
  window : windowed g
  inBand : ∀ E ∈ Icc r (r+2*d), η ≤ wave g E
  outBand : ∀ E, 4*b ≤ E → |wave g E| ≤ leak
  nn : 0 ≤ leak
  residual : budget n * leak ≤ η^7/32
  positive : 0 < η
  half : η ≤ 1/2
  small : η ≤ c
  position : 4*h.ε*budget n ≤ 1/2
  splitting : r + 2*d ≤ σ^2*(4*b)
  ratio : σ ∈ Icc (0:ℝ) 1
  error : 3*σ*budget n ≤ η^3/2
  past : 0 ≤ time
  short : time*(r+2*d) ≤ 1/2
  tiny : Real.exp (-time*(4*b)) ≤ η

variable {h : Tolerances b p c K r w d η}

set_option maxHeartbeats 600000 in
theorem Series.see (s : Series D q i j k l) (o : Visible n g h)
    (ht : 0 < t)
    (hp : picture (D z) x (root _) (position a n) q b l₀ δ p c)
    (hΔ : splitting D j k z ∈ Icc r (r+2*d)) (hv : h.m ≤ spacing D i j l z)
    (hT : Res.transfer D i j x z ≤ h.T) (hr : η ≤ Res.transfer D i j x z * c)
    (hn : 3*b ≤ N*d) :
    ∃ u : Fin (N+1), |up (2*b) d u| ≤ 3*b ∧
      η^7/32 ≤ |localDip g t μ a n (v z + fun _ => -up (2*b) d u)| := by
  obtain ⟨hc,u,hu,hl⟩ := s.sample h hp hΔ hv hn
  obtain ⟨hd,-,-,-,h₂,hy,hF⟩ := hp.near h.prec (s.zero z) (s.one z) (s.two z) hT
    (h.positive.trans_le hΔ.1) (hΔ.2.trans h.band)
  have h₁ := (hp.scarce h.prec (s.zero z) (s.one z).toFirst hT).trans h.prec.narrow
  exact ⟨u,hu,selected_dip hd hc hl o.window ht (by linarith only [h.pos])
    (hΔ.2.trans o.splitting) o.ratio.1 o.ratio.2 o.positive o.error h₁ h₂ hr o.past
    ((mul_le_mul_of_nonneg_left hΔ.2 o.past).trans o.short) (o.tiny.trans hr)
    (o.small.trans hy) (o.half.trans (hF _ (position_le _ _) (budget_pos _).le o.position))
    (o.inBand _ hΔ) o.outBand o.nn o.residual⟩

theorem Series.observe (s : Series D q i j k l) (o : Visible n g h)
    (ht : 0 < t) (hf : pencil (fun z => ham (v z) μ (localJ t (n+1))) x)
    (hl : l₀ ≤ 0) (hw : -l₀ ≤ K*b) (he : f l₀ ≤ -b/2) (hb : 2*b ≤ f 0)
    (hp : ∀ z ∈ Icc l₀ 0, picture (D z) x (root _) (position a n) q b (f z) δ p c)
    (hi : r*w ≤ Res.transfer D i j x 0) (hj : Res.transfer D i j x 0 ≤ r)
    (hn : K*b ≤ N*d) (hn' : 3*b ≤ N*d) :
    ∃ u v' : Fin (N+1), down d u ∈ Icc l₀ 0 ∧ |up (2*b) d v'| ≤ 3*b ∧
      η^7/32 ≤ |localDip g t μ a n (v (down d u) + fun _ => -up (2*b) d v')| := by
  obtain ⟨z,hz,⟨u,rfl⟩,hd,hv,hT,hr⟩ := s.land h (patch_g ht _).nn hf hl hw he hb hp hi hj hn
  obtain ⟨v',hu,hv'⟩ := s.see o ht (hp _ hz) hd hv hT hr hn'
  exact ⟨u,v',hz,hu,hv'⟩

end DirtyBH.Res
