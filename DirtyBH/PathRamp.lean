module

public import DirtyBH.BiasRamp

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
variable {n P N M D L : ℕ} {g : Packet P} {v : Patch (n+1) → ℝ} {a : Bool}
    {δ p q b c K r w d u z : ℝ} {h : Tolerances b p c K r w d η}

set_option maxHeartbeats 650000 in
theorem path_ramp (o : Visible n g h) (path : ℕ → Patch (n+1)) (hL : 0 < L)
    (hy : path 0 = root _) (hv : ∀ x, |v x| ≤ W)
    (hc : ∀ m, m < L*M → path m ≠ path (m+1) ∧ localJ t _ (path (m+1)) (path m) = t)
    (hr : Resolution (Patch (n+1)) t b δ p D) (hz : 2*δ ≤ z)
    (hs : Reach (Patch (n+1)) W μ t b z δ c u r w M)
    (hg : green (ham v μ (localJ t _)) (2*u) u (root _) (path (L*M)) ≤ r^2)
    (hp : ∀ i < L, ramp (localD _) (localJ t _) v μ t D (path ((i+1)*M)) (root _)
      (lever a n) q b z c K)
    (hn : K*b ≤ N*d) (hn' : 3*b ≤ N*d) :
    ∃ i : Fin L, ∃ j k : Fin (N+1), down d j ∈ Icc (-(K*b)) 0 ∧ |up (2*b) d k| ≤ 3*b ∧
      η^7/32 ≤ |localDip g t μ a n
        (adjust v (path ((i.val+1)*M)) (down d j) + fun _ => -up (2*b) d k)| := by
  let B := resolveAt μ (patch_g hs.ht (n+1)).symm
  have hi := (hp 0 hL).ready hr h.prec hz (B v)
  obtain ⟨i,hi',i₀,i₁,i₂,i₃,h₀,h₁,h₂,h₃,h₄,h₅⟩ :=
    hi.find h.pos (patch_g hs.ht _) hv path hy hc hs hg
  let x := path ((i+1)*M)
  obtain ⟨i',j',k',l',s,hs'⟩ := adjusted_series B x v h₀ h₁ h₂ h.pos h₃ h₄
  obtain ⟨t₀,f,J₀,hl,hw,he,hb,ha⟩ := hp i hi'
  have hq (t' : ℝ) (ht' : t' ∈ Icc t₀ 0) : picture (B (adjust v x t')) x (root _)
      (position a n) q b (f t') δ p c := by
    rw [← lever_position]
    exact (ha t' ht').2.picture (ha t' ht').1 hr _
  obtain ⟨j,k,hj,hk,hu⟩ := s.observe o hs.ht (adjust_pencil v x μ _) hl hw he hb hq
    (h₅.1.trans_eq hs'.symm) (hs'.trans_le h₅.2) hn hn'
  exact ⟨⟨i,hi'⟩,j,k,⟨by linarith only [hw,hj.1],hj.2⟩,hk,hu⟩

end DirtyBH.Res
