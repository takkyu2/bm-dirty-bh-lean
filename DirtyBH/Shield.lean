module

public import DirtyBH.Observe

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {J₀ : I → I → ℝ} {dist : I → I → ℕ} {n : ℕ} {δ p E b : ℝ}
    {v : I → ℝ} {B : Basis (ham v μ J)} {C : Basis (ham v μ J₀)}

structure Shield (dist : I → I → ℕ) (v : I → ℝ) (μ t : ℝ) (J J₀ : I → I → ℝ)
    (n : ℕ) : Prop where
  full : Layout dist J t
  cut : Layout dist J₀ t
  pos : 0 < t
  edges : ∀ x y, |J x y-J₀ x y| ≤ t
  high : ∀ x y, J x y ≠ J₀ x y → ∀ z, dist y z < n → 9*t ≤ v z-μ

structure Resolution (I : Type) [Fintype I] (t b δ p : ℝ) (n : ℕ) : Prop where
  barrier : (102+5*(Fintype.card I:ℝ))*b ≤ t
  error : (Fintype.card I:ℝ)^2*t*(1/2:ℝ)^n ≤ δ
  small : δ ≤ b/100
  projection : δ^2 ≤ (b/8)^2*p
  tiny : p < 1/4

omit [DecidableEq I] in
theorem Shield.reverse (h : Shield dist v μ t J J₀ n) : Shield dist v μ t J₀ J n :=
  ⟨h.cut,h.full,h.pos,fun x y => by rw [abs_sub_comm]; exact h.edges x y,
    fun x y hn => h.high x y (Ne.symm hn)⟩

theorem Shield.close (h : Shield dist v μ t J J₀ n) (r : Resolution I t b δ p n)
    (B : Basis (ham v μ J)) (C : Basis (ham v μ J₀))
    (he : ∀ k, E ≤ B.e k) : closeLow B C (E+t) δ := by
  intro i hi
  rw [almost_iff]
  have ht := h.pos
  exact (cut_residual B h.full ht he i ht.le h.edges (fun x y hy z hz => by
    linarith only [hi,h.high x y hy z hz])).trans (pow_le_pow_left₀ (by positivity) r.error 2)

theorem Shield.minimum (h : Shield dist v μ t J J₀ n) (r : Resolution I t b δ p n)
    (B : Basis (ham v μ J)) (he : ∀ k, E ≤ C.e k) (i : Conf I) : E-δ ≤ B.e i := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ B.e univ_nonempty
  have hh := h.close r B C (fun m => hj m (mem_univ _))
  have ht := h.pos
  have hδ : 0 ≤ δ := (by positivity : 0 ≤ (Fintype.card I:ℝ)^2*t*(1/2:ℝ)^n).trans r.error
  obtain ⟨k,_,hk⟩ := hh.near (i := j) hδ (le_add_of_nonneg_right ht.le)
  linarith only [he k,(abs_le.mp hk).2,hj i (mem_univ _)]

theorem Quartet.below (Q : Quartet C) (k : Conf I) : Q.E-Q.b ≤ C.e k := by
  by_cases ho : k = Q.o
  · rw [ho,Q.eo]; linarith only [Q.pos]
  by_cases hu : k = Q.u
  · rw [hu,Q.eu]; linarith only [Q.a₀,Q.pos]
  by_cases hw : k = Q.w
  · rw [hw,Q.ew]; linarith only [Q.f₀]
  by_cases hr : k = Q.r
  · rw [hr,Q.er]; linarith only [Q.a₀,Q.f₀]
  linarith only [Q.floor _ ho hu hw hr,Q.pos]

theorem Shield.accurate (h : Shield dist v μ t J J₀ n) (Q : Quartet C)
    (r : Resolution I t Q.b δ p n) (B : Basis (ham v μ J)) : Accurate Q B δ p := by
  have ht := h.pos
  refine ⟨?_,?_,(by positivity : 0 ≤ (Fintype.card I:ℝ)^2*t*(1/2:ℝ)^n).trans r.error,
    r.small,r.projection,r.tiny⟩
  · intro i hi
    apply h.close r B C (h.minimum r B Q.below) i
    unfold Quartet.limit at hi
    linarith only [r.barrier,r.small,Q.pos,hi]
  · intro i hi
    apply h.reverse.close r C B Q.below i
    unfold Quartet.limit at hi
    linarith only [r.barrier,Q.pos,hi]

end DirtyBH.Res
