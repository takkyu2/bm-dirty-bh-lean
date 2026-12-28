module

public import DirtyBH.EmptyEnergy

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {f g : Vec I} {q : ℝ} {v : I → ℝ} {B : Basis (ham v μ J)}
    {i j : Conf I} {x : I}
variable {a : I → ℝ} {R z : ℝ}
variable {b c : ℝ}

/-- Hard-core exclusion converts one-coordinate coercivity into an
energy cost linear in particle number beyond the first particle. -/
theorem Anchored.clear (h : Anchored (detune v μ (B.e i)) J x R)
    (hi : B.q i = 1) (hb : 0 ≤ b) (hz : -b ≤ B.e i)
    (he : 160*b*(R*(R+1)) ≤ 1) (ho : B.q j ≠ 0) (hu : j ≠ i) :
    64*b*(1+B.q j) ≤ B.e j := by
  have hp := h.positive
  by_cases hj : B.q j = 1
  · have ha : 160*b*R ≤ 1 := le_trans (le_mul_of_one_le_right
      (by positivity) (show 1 ≤ R+1 by linarith)) (by rwa [mul_assoc])
    have hd := h.next hi hj hu
    have hh : 160*b ≤ B.e j-B.e i := le_of_mul_le_mul_left
      ((mul_comm _ _).le.trans (ha.trans hd)) hp
    rw [hj]; linarith only [hh,hb,hz]
  have hn := B.many ho hj
  have hw := h.many hn
  have hy := mul_le_mul_of_nonneg_right he (B.range j).1
  have ha : 160*b*B.q j ≤ B.e j-B.e i*B.q j :=
    le_of_mul_le_mul_left (by linarith only [hw,hy]) (show 0 < R*(R+1) by positivity)
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hn hb,mul_le_mul_of_nonneg_right hz (B.range j).1]

theorem Anchored.well (h : Anchored (detune v μ (B.e i)) J x R)
    (hi : B.q i = 1) (hb : 0 ≤ b) (hz : -b ≤ B.e i)
    (he : 160*b*(R*(R+1)) ≤ 1) (hc : 32*c*R ≤ 1) :
    ∃ w : Well B b (B.e i), w.u = i ∧ 32*c ≤ density B x w.u := by
  obtain ⟨o,ho⟩ := B.atZero
  have hr (k) (ho' : k ≠ o) (hu : k ≠ i) : 64*b*(1+B.q k) ≤ B.e k :=
    h.clear hi hb hz he (fun hk => ho' (empty_unique hk ho)) hu
  refine ⟨⟨o,i,ho,hi,empty_energy ho,rfl,hr⟩,rfl,?_⟩
  have hd := h.mass B i
  rw [hi] at hd
  change 32*c ≤ density B x i
  exact le_of_mul_le_mul_right (by linarith only [hd,hc]) h.positive

end DirtyBH.Res
