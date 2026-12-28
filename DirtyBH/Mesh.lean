module

public import DirtyBH.Calibration

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Set
variable {d C x y : ℝ} {n : ℕ}

theorem mesh_below (hd : 0 < d) (hx : 0 ≤ x) (hn : x ≤ n*d) :
    ∃ i : Fin (n+1), (i.val:ℝ)*d ≤ x ∧ x < (i.val:ℝ)*d+d := by
  have hf := Nat.floor_le (show 0 ≤ x/d from div_nonneg hx hd.le)
  have hh := (le_div_iff₀ hd).mp hf
  have hk : ⌊x/d⌋₊ ≤ n := (Nat.cast_le (α := ℝ)).mp
    (le_of_mul_le_mul_right (hh.trans hn) hd)
  refine ⟨⟨_,Nat.lt_succ_of_le hk⟩,hh,?_⟩
  have h₀ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x/d))
  simpa only [add_mul,one_mul] using h₀

def down (d : ℝ) {n : ℕ} (i : Fin (n+1)) : ℝ := -((i.val:ℝ)*d)
def up (C d : ℝ) {n : ℕ} (i : Fin (n+1)) : ℝ := -C + (i.val:ℝ)*d + d

theorem round_down (hd : 0 < d) (hx : x ≤ 0) (hn : -x ≤ n*d) :
    ∃ i : Fin (n+1), down d i ∈ Icc x 0 ∧ down d i < x+d := by
  obtain ⟨i,hi,h⟩ := mesh_below hd (neg_nonneg.mpr hx) hn
  refine ⟨i,⟨?_,?_⟩,?_⟩ <;> unfold down <;> first | linarith | exact neg_nonpos.mpr (by positivity)

theorem round_up (hd : 0 < d) (hx : -C ≤ x) (hn : x+C ≤ n*d) :
    ∃ i : Fin (n+1), x < up C d i ∧ up C d i ≤ x+d := by
  obtain ⟨i,hi,h⟩ := mesh_below hd (by linarith : 0 ≤ x+C) hn
  exact ⟨i,by unfold up; linarith,by unfold up; linarith⟩

variable {v : ℝ → I → ℝ} {D : ∀ z, Basis (ham (v z) μ J)} {i j k l : ℝ → Conf I}
    {q r z : ℝ} {b : I}

theorem Series.lip (s : Series D q i j k l) (h : pencil (fun z => ham (v z) μ J) b)
    {x y : ℝ} (hxy : x ≤ y) : splitting D j k y ≤ splitting D j k x + 2*(y-x) := by
  have h₁ := (s.one x).bound (s.one y) (h.form x y)
  have h₂ := (s.one y).toFirst.bound (s.one x).toFirst (h.form y x)
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h₁
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)] at h₂
  unfold splitting level
  linarith only [h₁,h₂]

theorem Series.round (s : Series D q i j k l) (h : pencil (fun z => ham (v z) μ J) b)
    {P : ℝ → Prop} (hd : 0 < d) (hz : z ≤ 0) (hn : -z ≤ n*d)
    (ht : splitting D j k z = r) (hu : ∀ x ∈ Icc z 0, P x) :
    ∃ i : Fin (n+1), P (down d i) ∧ splitting D j k (down d i) ≤ r + 2*d := by
  obtain ⟨i,hi,he⟩ := round_down hd hz hn
  exact ⟨i,hu _ hi,(s.lip h hi.1).trans (by linarith only [he,ht])⟩

end DirtyBH.Res
