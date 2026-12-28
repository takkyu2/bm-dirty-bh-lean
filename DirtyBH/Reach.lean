module

public import DirtyBH.Ready

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {dist : I → I → ℕ} {v : I → ℝ} {B : Basis (ham v μ J)} {y : I}
    {q b δ a c u r w : ℝ} {M N : ℕ}

structure Reach (I : Type) [Fintype I] (W μ t b a δ c u r w : ℝ) (M : ℕ) : Prop where
  ht : 0 < t
  hw : 0 < W
  hr : 0 < r
  below : r < c
  endPt : Real.exp 1 * (4*r^2) ≤ c*r
  time : 0 ≤ u
  level : u*(a+2*δ) ≤ 1
  mass : (2:ℝ)^(Fintype.card I) * Real.exp (-u*b) ≤ 1
  tail : ((2:ℝ)^(Fintype.card I))^2 * Real.exp (-u*b) ≤ r^2
  step : jumpCost I W μ t ^ M*w ≤ 1

theorem ready.find (h : ready B y q b a δ c) (hb : 0 < b)
    (g : Layout dist J t) (hv : ∀ x, |v x| ≤ W) (path : ℕ → I) (hy : path 0 = y)
    (hc : ∀ m, m < N*M → path m ≠ path (m+1) ∧ J (path (m+1)) (path m) = t)
    (s : Reach I W μ t b a δ c u r w M)
    (hg : green (ham v μ J) (2*u) u y (path (N*M)) ≤ r^2) :
    ∃ n < N, ∃ i j k l, First B q i ∧ Next B (q+1) j k ∧ First B (q+2) l ∧
      stays B i b ∧ stays B j b ∧ |source B (path ((n+1)*M)) i j| ∈ Set.Icc (r*w) r := by
  obtain ⟨i,j,k,l,hi,hj,hl,h₀,he,h₁,h₂,h₃⟩ := h
  have ht := (mul_le_mul_of_nonneg_left he s.time).trans s.level
  have ha := h₀.far g.nn g.symm s.time hb.le ht s.mass s.tail hg
  let f := fun m => |source B (path m) i j|
  have hstart : r < f 0 := by unfold f; rw [hy]; exact s.below.trans_le h₃
  have hend : f (N*M) ≤ r := by
    apply le_of_mul_le_mul_left _ (s.hr.trans s.below)
    exact (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)).trans (ha.trans s.endPt)
  have hn := jump_nn I s.hw.le s.ht.le μ
  obtain ⟨n,hn',hf,hg'⟩ := first_hit f hn hstart hend (fun m hm =>
    jump_bound h₁ h₂ hb g hv s.hw.le s.ht (hc m hm).1 (hc m hm).2)
  refine ⟨n,hn',i,j,k,l,hi,hj,hl,h₁,h₂,?_,hf⟩
  by_contra! hd
  have hh := mul_le_mul_of_nonneg_left hd.le (pow_nonneg hn M)
  unfold f at hg'
  linarith only [hg',hh,mul_le_mul_of_nonneg_right s.step s.hr.le]

end DirtyBH.Res
