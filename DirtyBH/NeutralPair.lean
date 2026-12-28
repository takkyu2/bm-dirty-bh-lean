module

public import DirtyBH.NeutralMean

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}


def centredNumber (H : Mat I) (β : ℝ) (x : I) := hop x x - oneBody H β x x • (1 : Mat I)

theorem centre_symm (H : Mat I) (β : ℝ) (x : I) :
    (centredNumber H β x)ᵀ = centredNumber H β x := by
  simp [centredNumber,hop,transpose_sub,transpose_smul]

theorem raw_one (H : Mat I) (β u : ℝ) (X : Mat I) :
    raw H β u X 1 = trace (heat H β * X) := by
  rw [raw,mul_one,trace_mul_comm,← mul_assoc,heat_mul,add_sub_cancel]

theorem raw_centre (h : Hᵀ = H) (hp : 0 < part H β) (u : ℝ) (i j : I) :
    raw H β u (centredNumber H β i) (centredNumber H β j) / part H β =
      Optics.link H β u i i j j := by
  have h₁ : raw H β u 1 (hop j j) = trace (heat H β * hop j j) :=
    (raw_trans h β u (transpose_one) (show (hop j j)ᵀ = hop j j by simp [hop])).trans
      (raw_one _ _ _ _)
  have h₂ : raw H β u 1 1 = part H β := by rw [raw_one,mul_one,part]
  have he : raw H β u (centredNumber H β i) (centredNumber H β j) =
      raw H β u (hop i i) (hop j j) - oneBody H β j j * raw H β u (hop i i) 1 -
        oneBody H β i i * (raw H β u 1 (hop j j) - oneBody H β j j * raw H β u 1 1) := by
    simp only [centredNumber,raw,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,trace_sub,
      trace_smul,smul_eq_mul]
    ring
  rw [he,h₂,h₁,raw_one]
  unfold Optics.link paired raw oneBody
  field_simp
  ring

theorem link_schwarz (h : Hᵀ = H) (hp : 0 < part H β) (u : ℝ) (i j : I) :
    2 * |Optics.link H β u i i j j| ≤ neutral H β u i + neutral H β u j := by
  let X := centredNumber H β i
  let Y := centredNumber H β j
  have hx : Xᵀ = X := centre_symm H β i
  have hy : Yᵀ = Y := centre_symm H β j
  have hd (a : ℝ) := raw_square_center h β u a hx hy
  have he : corr H X β u = raw H β u X X := by rw [corr,hx,raw]
  rw [neutral,neutral,← raw_centre h hp,← raw_centre h hp,← raw_centre h hp,abs_div,abs_of_pos hp,
    ← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right hp]
  have h₁ := hd 1
  have h₂ := hd (-1)
  rw [he] at h₁ h₂
  change 2 * |raw H β u X Y| ≤ raw H β u X X + raw H β u Y Y
  rcases le_total 0 (raw H β u X Y) with hh|hh
  · rw [abs_of_nonneg hh]; linarith
  · rw [abs_of_nonpos hh]; linarith

theorem average_pair (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hu : 0 < u) (hr : 0 < r) (he : r/u ≤ W) (hW : 0 < W) :
    ∀ᶠ β in atTop, ∀ i j : I,
      |∫ v, Optics.link (ham v μ J) β u i i j j ∂iid I W| ≤
        smallCost (Fintype.card I) W u r := by
  filter_upwards [small_bound μ hJ hs hu hr he hW,eventually_ge_atTop 0] with β hβ hb
  intro i j
  have hi (x y : I) : Integrable (fun v => Optics.link (ham v μ J) β u x x y y) (iid I W) :=
    iid_int hW (Optics.sensor_ct μ u hJ hb false x x y y)
  have h := integral_mono ((hi i j).abs.const_mul 2) ((hi i i).add (hi j j))
    (fun v => link_schwarz (ham_symm v μ hs) (part_pos v μ hJ hb) u i j)

  rw [integral_const_mul,integral_add' (hi i i) (hi j j)] at h
  have he' := h.trans (add_le_add (hβ i) (hβ j))
  refine abs_integral_le_integral_abs.trans ?_
  linarith only [he']


open Optics

theorem cold_pair (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hu : 0 < u) (hr : 0 < r) (he : r/u ≤ W) (hW : 0 < W) (i j : I) :
    |∫ v, frozen false (ham v μ J) u i i j j ∂iid I W| ≤
      smallCost (Fintype.card I) W u r := by
  apply le_of_tendsto (frozen_avg hW μ hJ hs hu.le false i i j j).abs
  filter_upwards [average_pair μ hJ hs hu hr he hW] with β hβ
  exact hβ i j

theorem place_zero (n : ℕ) : placeAt n 0 = root n := by
  apply Subtype.ext
  exact placeAt_val (m := 0) (by norm_num [frame_mem,len]) (Nat.zero_le _)

theorem local_est (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 < u) (hr : 0 < r) (he : r/u ≤ W) {n : ℕ} (hn : 41 ≤ n)
    {i : Site} (hi : i ∈ frame (len n)) :
    |zeroObs W t μ u false i i 0| ≤ 15*eps n +
      smallCost (Fintype.card (Patch (n+1))) W u r := by
  have hz : (0:Site) ∈ frame (len n) := by simp [frame_mem,len]
  have h := obs_est hW ht ht' μ hu.le false ⟨by omega,Or.inr hn⟩ hi hi hz
  have hc := abs_sub_le (zeroObs W t μ u false i i 0) (frozenObs W t μ u false i i 0 n) 0
  simp only [sub_zero] at hc
  refine hc.trans (add_le_add h ?_)
  rw [frozenObs,place_zero]
  exact cold_pair μ (patch_g ht _).nn (patch_g ht _).symm hu hr he hW _ _

end DirtyBH.Neutral
