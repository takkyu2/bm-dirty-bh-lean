module

public import DirtyBH.JumpWeight
public import DirtyBH.ResonantSignal

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Jump

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res FacePin
variable {v : I → ℝ} {d : I → I → ℕ}

variable {τ b c K σ p δ T ζ ε : ℝ} {n a N F : ℕ}
variable {g : Layout d J t} {D : Fin 2 → Finset I} {P : Finset I} {pt : Fin 2 → I}

theorem one_jump {q A : ℝ} {y : I} {B : Basis (ham v μ J)}
    (h : Res.ready B y q b A δ c) (hb : 0 < b) (ha : A+2*δ < b) :
    1 ≤ swing0 J μ b v := by
  obtain ⟨i,j,_,_,-,-,-,hi,hj,-⟩ := h
  by_contra! hv
  have he := B.cone hb hv hi.low j
  rw [hi.next,add_sub_cancel_left,abs_one,mul_one] at he
  linarith only [he,hj,ha]

theorem jump_ready (u : Prepared g v (fun x => if x ∈ D 0 then 0 else 1)
    D 0 pt W μ τ b σ η n a N) (h : Interior W μ t τ)
    (r : WellScale W t τ a N b c K σ) (hr : Resolution I t b δ p n)
    (s : Precision p T c ζ ε) (hd : δ ≤ σ) :
    1 ≤ swing0 J μ b v := by
  obtain ⟨A,hA,hh⟩ := u.ramps h r
  have hu := hh 1 (by decide)
  have hf := hu.ready hr s (by linarith only [hd,hA.1]) (resolveAt μ g.symm v)
  exact one_jump hf r.gap (by linarith only [hA.2,r.fine,hd,r.gap])

theorem jump_cost (u : Grounds g D P pt τ n a N) (h : Interior W μ t τ)
    (hm : |μ| < 2*W) (hi : linked J t) (r : WellScale W t τ a N b c K σ)
    (hr : Resolution I t b δ p n) (s : Precision p T c ζ ε) (hd : δ ≤ σ)
    (hF : 4*W ≤ F*σ) (hτ : allowance I b ≤ τ)
    (hw : Fintype.card I*(allowance I b/W) ≤ 1/4) :
    1/2 ≤ ((F:ℝ)+1)^P.card * ((Fintype.card I:ℝ)+1) * (4*b*∑ i, cdm W J i μ) := by
  let α := (P → Fin (F+1)) × Fin (Fintype.card I+1)
  let U := fun z : α => stepField W b σ D P z.1 z.2
  let e := allowance I b
  have hb := r.gap
  have ha : e ≤ W := hτ.trans (by linarith only [h.weak,h.ht,h.small])
  have hh := margin_prob I h.width (by unfold e allowance; positivity) ha
  have hx : 1/2 ≤ (iid I W).real (box I (-W+e) (W-e)) := by
    apply le_trans _ hh
    unfold e
    linarith only [hw]
  let X := fun x => if x ∈ D 0 then (0:ℝ) else 1
  have hf : ∃ l, (∀ x ∈ D 0, X x ≤ l) ∧ ∀ i, i ≠ 0 → ∀ x ∈ D i, l+1 ≤ X x := by
    refine ⟨0,fun x hx => by simp [X,hx],fun i hi x hx => ?_⟩
    have hn : x ∉ D 0 := fun h₀ => hi (u.cut i 0 x hx h₀)
    simp [X,hn]
  have he (v : I → ℝ) (hv : v ∈ box I (-W+e) (W-e)) :
      ∃ z, crossing W J μ b (v+U z) := by
    have hv' (i : I) : |v i| ≤ W-e :=
      abs_le.mpr ⟨by linarith only [show -W+e ≤ v i from hv.1 i],hv.2 i⟩
    obtain ⟨k,j,q,hroom,hp⟩ := u.prepare h r hF hv' hτ hf
    exact ⟨(k,j),jump_ready hp h r hr s hd,fun i => (hroom.1 i).trans (by linarith only [hb])⟩
  have hcard : (Fintype.card α:ℝ) = ((F:ℝ)+1)^P.card * ((Fintype.card I:ℝ)+1) := by
    simp [α]
  have hk := derivative_price g h.width h.ht hm hi hb U he
  rw [hcard] at hk
  exact hx.trans hk

end DirtyBH.Jump
