module

public import DirtyBH.CellAddress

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
variable {n m d N M L F U P₀ : ℕ} {τ b c w u K σ h δ p C r : ℝ}
    {a : Bool} {v : Patch (n+1) → ℝ} {path : ℕ → Patch (n+1)}
    {P : Finset (Patch (n+1))} {D : Fin (L+1) → Finset (Patch (n+1))}
    {g : Packet P₀} {g₀ : Layout (localD (n+1)) (localJ t (n+1)) t}
    {s : Tolerances b p c K r w h η}

structure Sampling (I : Type) [Fintype I] (W μ t τ b c w u K σ h δ p C r : ℝ)
    (d N m a M L F U : ℕ) : Prop where
  scale : WellScale W t τ d N b c K σ
  residual : Resolution I t b δ p a
  reach : Reach I W μ t b (4*σ) δ c u r w M
  small : δ ≤ σ
  inside : allowance I b ≤ τ
  cover : 4*W ≤ F*σ
  steps : K*b ≤ U*h
  positive : 0 ≤ C
  endpoint : (C*Scale.rate m)^L ≤ r^2
  ordinary : Fintype.card I*(allowance I b/W) ≤ 1/4
  uniform : ((Fintype.card I:ℝ)+1) * (Fintype.card I*fail m) ≤ 1/4

variable {a₀ : ℕ}

theorem Route.in_P (u₀ : Route g₀ path (lever a n) D P (root _) τ a₀ d N M m)
    (i : Fin L) : path ((i.val+1)*M) ∈ P := by
  obtain ⟨hx,-⟩ := u₀.grounds.cells i.succ
  exact u₀.grounds.cover _ hx

set_option maxHeartbeats 800000 in
theorem Route.select (u₀ : Route g₀ path (lever a n) D P (root _) τ a₀ d N M m)
    (o : Visible n g s) (hw : Interior W μ t τ)
    (hs : Sampling (Patch (n+1)) W μ t τ b c w u K σ h δ p C r d N m a₀ M L F U)
    (hc : Scale.cost t (localD _ (root _) (path (L*M))) * (2*u) ≤ C)
    (hv : v ∈ ordinary (localD _) (localJ t _) W t μ (2*u) b m) :
    ∃ key : Address P F L U,
      η^7/32 ≤ |localDip g t μ a n (v + keyShift W b σ h D P path M key)| ∧
      v + keyShift W b σ h D P path M key ∈ box (Patch (n+1)) (-W) W := by
  obtain ⟨k,j,q,hr,hp⟩ := u₀.grounds.prepare hw hs.scale hs.cover hv.1 hs.inside u₀.positions
  obtain ⟨A,hA,hf⟩ := hp.ramps hw hs.scale
  have he := hs.reach.lower hA.2
  have hh := (u₀.cross hw.ht he.time hs.positive hc hv.2 k j W σ).trans hs.endpoint
  have hn : 3*b ≤ U*h :=
    (mul_le_mul_of_nonneg_right hs.scale.reach hs.scale.gap.le).trans hs.steps
  obtain ⟨i,y,z,hy,hz,hu⟩ := path_ramp (a := a) o path u₀.positive u₀.start
    (hr.bound hs.scale.gap) u₀.bonds hs.residual
    (by linarith only [hs.small,hA.1] : 2*δ ≤ A) he hh
    (fun i hi => by
      have hh' := hf (Fin.succ ⟨i,hi⟩) (Fin.succ_ne_zero _)
      simpa only [sample,Fin.val_zero,zero_mul,u₀.start,Fin.val_succ] using hh')
    hs.steps hn
  refine ⟨(k,j,i,y,z),?_⟩
  rw [keyShift_eq]
  exact ⟨hu,hr.boxed (by linarith only [hs.scale.gap,hs.scale.small]) (u₀.in_P i)
    (abs_le.mpr ⟨by linarith only [hy.1,hs.scale.gentle],hy.2.trans hw.pos.le⟩) hz⟩

end DirtyBH.Res
