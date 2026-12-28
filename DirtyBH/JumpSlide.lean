module

public import DirtyBH.PinSlope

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

variable {b r : ℝ}

theorem flat_count (hs : ∀ x y, J x y = J y x) (hb : 0 < b)
    (hv : swing0 J μ b v < 1) {s : ℝ} (h : |s| < b) :
    count0 (ham v (μ+s) J) = count0 (ham v μ J) := by
  obtain ⟨B⟩ := resolved (ham_symm v μ hs) (charge_ham v μ J)
  obtain ⟨i,_,hi⟩ := exists_min_image univ B.e univ_nonempty
  have hi' (k) := hi k (mem_univ _)
  have hh (u : ℝ) (hu : |u| < b) :
      count0 (ham v (μ+u) J) = B.q i := by
    obtain ⟨x,y,hx,hy,h₀,h₁⟩ := B.straddle u
    have he (k) (hk : B.e k-u*B.q k ≤ B.e i-u*B.q i) : B.q k = B.q i := by
      by_contra hn
      have hg := B.cone hb hv hi' k
      have hl := mul_lt_mul_of_pos_right hu (abs_pos.mpr (sub_ne_zero.mpr hn))
      have hw := le_abs_self (u*(B.q k-B.q i))
      rw [abs_mul] at hw
      linarith only [hg,hl,hw,hk]
    rw [he x (h₀ i)] at hx
    rw [he y (h₁ i)] at hy
    exact le_antisymm hy hx
  rw [hh s h]
  simpa only [add_zero] using (hh 0 (by rwa [abs_zero])).symm

theorem flat_window (hs : ∀ x y, J x y = J y x) (hr : 0 < r)
    (h : swing0 J μ (2*r) v < 1) :
    count0 (ham v (μ+r) J) = count0 (ham v (μ-r) J) := by
  rw [sub_eq_add_neg,flat_count hs (by positivity : 0 < 2*r) h
    (by rw [abs_of_pos hr]; linarith : |r| < 2*r),
    flat_count hs (by positivity : 0 < 2*r) h (by rw [abs_neg,abs_of_pos hr]; linarith)]

def slide (b : ℝ) (k : ℕ) (j : Fin (k+1)) :=
  b - (2*(j.val:ℝ)+1)*(b/((k:ℝ)+1))

theorem slide_mem (hb : 0 < b) (k : ℕ) (j : Fin (k+1)) : |slide b k j| ≤ b := by
  have hj : (j.val:ℝ) ≤ k := by exact_mod_cast (show j.val ≤ k by omega)
  have hr : 0 < b/((k:ℝ)+1) := by positivity
  unfold slide
  rw [abs_le]
  have hh : ((k:ℝ)+1)*(b/((k:ℝ)+1)) = b := by field_simp
  constructor
  · linarith only [hr,hh,mul_le_mul_of_nonneg_right hj hr.le]
  · exact sub_le_self _ (by positivity)

theorem slide_hits (hs : ∀ x y, J x y = J y x) (hb : 0 < b) (k : ℕ)
    (hv : 1 ≤ swing0 J μ b v) :
    ∃ j : Fin (k+1), 1 ≤ swing0 J μ (2*(b/((k:ℝ)+1))) (v + fun _ => slide b k j) := by
  by_contra! h
  let r := b/((k:ℝ)+1)
  let f := fun m : ℕ => count0 (ham v (μ-b+2*m*r) J)
  have he (j : ℕ) (hj : j < k+1) : f (j+1) = f j := by
    let l : Fin (k+1) := ⟨j,hj⟩
    have hu : swing0 J (μ-slide b k l) (2*r) v < 1 := by
      have ht := h l
      simp only [swing0,shift_pot] at ht
      unfold swing0
      rw [show μ-slide b k l+2*r = μ+2*r-slide b k l by ring,
        show μ-slide b k l-2*r = μ-2*r-slide b k l by ring]
      exact ht
    have hh := flat_window hs (by positivity : 0 < r) hu
    have hx : slide b k l = b-(2*(j:ℝ)+1)*r := rfl
    rw [hx,show μ-(b-(2*(j:ℝ)+1)*r)+r = μ-b+2*((j:ℝ)+1)*r by ring,
      show μ-(b-(2*(j:ℝ)+1)*r)-r = μ-b+2*j*r by ring] at hh
    unfold f
    push_cast
    exact hh
  have hh : f (k+1) - f 0 = 0 := by
    rw [← sum_range_sub f]
    exact sum_eq_zero fun j hj => sub_eq_zero.mpr (he j (mem_range.mp hj))
  have hu : μ-b+2*((k+1:ℕ):ℝ)*r = μ+b := by
    unfold r
    push_cast
    field_simp
    ring
  unfold f at hh
  rw [hu,Nat.cast_zero,mul_zero,zero_mul,add_zero] at hh
  unfold swing0 at hv
  linarith only [hv,hh]

end DirtyBH.Jump
