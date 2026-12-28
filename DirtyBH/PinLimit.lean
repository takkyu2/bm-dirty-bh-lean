module

public import DirtyBH.PinMean

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.FacePin

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res Mobility
variable {A X Y : Mat I} {v : I → ℝ} {d : I → I → ℕ}
open Optics
variable {n : ℕ} {p : ℝ} {i : I}

/-- Beyond a deterministic starting scale the gate test is cheap in every relevant patch. -/
def deep (W t : ℝ) (n : ℕ) :=
  41 ≤ n ∧ ∀ k : ℕ, n ≤ k → ∀ q : ℕ, q ≤ cap (len (k+2)) → eps (k+1) ≤ slack W t q

theorem deep_late (hW : 0 < W) (ht : 0 < t) : ∀ᶠ n in atTop, deep W t n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (slack_late hW ht)
  filter_upwards [eventually_ge_atTop 41,eventually_ge_atTop N] with n hn hn'
  exact ⟨hn,fun k hk => hN (k+1) (by omega)⟩

theorem deep.inc {m : ℕ} (hn : deep W t n) (hm : n ≤ m) : deep W t m :=
  ⟨hn.1.trans hm,fun k hk => hn.2 k (hm.trans hk)⟩

theorem small_price (hn : 41 ≤ n) :
    (cap (len (n+3)):ℝ) * (eps (n+1) + eps (n+1)) ≤ eps n := by
  have h : 2+8*(n+3)+1 ≤ 2^n := by
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  rw [cap_len,← two_mul,← mul_assoc,← pow_succ,eps,eps,← div_eq_mul_inv,inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by rw [pow_succ]; omega)

theorem local_price (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hm : |μ| ≤ 2*W) (hn : deep W t n) (hq : Fintype.card I ≤ cap (len (n+3)))
    (x : I) {e : Patch (n+2) → I} (he : Function.Injective e) (hr : e (root _) = x)
    (hs : ∀ y, y ∈ ball d x (len (n+2)) ↔ y ∈ Set.range e)
    (hj : ∀ i j, J (e i) (e j) = localJ t (n+2) i j) :
    |cdm W J x μ - boxD W t (n+2) μ| ≤ eps n / W := by
  let D := ball d x (len (n+2))
  let q := Fintype.card D
  have hβ : Tendsto (fun β : ℝ => slack W t q * (β * interval W (n+1))) atTop atTop :=
    (tendsto_id.atTop_mul_const (interval_pos hW _)).const_mul_atTop (slack_pos hW ht q)
  apply le_of_tendsto (((dm_limit hW g.nn g.symm x μ).sub
    (dm_limit hW (patch_g ht _).nn (patch_g ht _).symm (root (n+2)) μ)).abs)
  filter_upwards [eventually_ge_atTop 1,hβ.eventually (eventually_ge_atTop 32)] with β hb hc
  have hh := transport_dm hW g.nn (by linarith : 0 ≤ β) he hs hj (root _) μ
  rw [hr] at hh
  rw [← hh]
  refine (trim_deriv g hW ht ht' hm (Nat.le.step hn.1) x (link_image hs hj)
    (hn.2 n le_rfl q (size g (len_pos _) x)) hb hc).trans ?_
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq)
    (add_nonneg (eps_pos _).le (eps_pos _).le)).trans (small_price hn.1)) hW.le

theorem slope_step (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hm : |μ| ≤ 2*W) (hn : deep W t n) :
    |boxD W t (n+3) μ - boxD W t (n+2) μ| ≤ eps n / W := by
  have hr : Pressure.extend (n+2) (root (n+2)) = root (n+3) := Subtype.ext rfl
  have hj (k : ℕ) (i j : Patch k) : localJ t (k+1) (Pressure.extend k i) (Pressure.extend k j) =
      localJ t k i j := by simp only [localJ,Scale.sub,Pressure.extend]
  exact local_price (n := n) (e := Pressure.extend (n+2)) (μ := μ) (patch_g ht (n+3)) hW ht ht'
    hm hn (patch_size (n+3)) (root (n+3)) (extend_inj _) hr (extend_cover _) (hj (n+2))

theorem side_size (n : ℕ) : Fintype.card (Torus (Charge.side (n+2))) ≤ cap (len (n+3)) := by
  have h (k : ℕ) : Fintype.card (Torus k) = k*k := by simp [Torus]
  rw [h,Charge.side,cap,show len (n+3) = 16 * len (n+2) by rw [len_succ]]
  ring_nf
  omega

end DirtyBH.FacePin
