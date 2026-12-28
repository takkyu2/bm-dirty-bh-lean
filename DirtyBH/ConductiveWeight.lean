module

public import DirtyBH.Ray

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Mobility

open HC Wire Scale Pressure Optics Neutral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u s : ℝ} {d : I → I → ℕ} {v : I → ℝ}


theorem chain_volume (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hu : 0 < u) (hb : u ≤ β) (a : Bool) (n : ℕ) :
    t*(density W t β μ*(1-density W t β μ)) ≤
      ((2*len n:ℕ):ℝ)*bill W t u (bulkObs W t μ β 0 true 0 0 (ray a)) + t*(4*err n) := by
  let z := bulkObs W t μ β 0 true 0 0 (ray a)
  let k := 2*len n
  have hk : 0 < k := Nat.mul_pos (by decide) (len_pos n)
  have hl : Tendsto (fun N => (k:ℝ)*bill W t u (z+27*eps N) + t*(4*err n + 6*Pressure.loss N))
      atTop (𝓝 ((k:ℝ)*bill W t u z + t*(4*err n))) := by
    have hz := (eps_lim' 27).const_add z
    have ht₀ := (Pressure.loss_lim.const_mul 6).const_add (4*err n)
    rw [add_zero] at hz
    rw [mul_zero,add_zero] at ht₀
    exact ((((hz.const_mul (1/u+t)).add_const (8*t*lip W t*u)).const_mul (k:ℝ)).add
      (ht₀.const_mul t))
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop 41] with N hN
  let L := 4*len (N+1)+2*k+1
  have hL : 4*len (N+1) < L := by unfold L; omega
  have hL' : 2*k < L := by unfold L; omega
  have hd := ray_len a hL'
  have h := far_mismatch hW ht ht' (hu.le.trans hb) μ (n := n) hd.ge
    (N := N) (by rw [len_succ] at hL; omega)
  have hc := chain hW ht ht' μ hu hb a hN hL k hk (by omega)
  refine (mul_le_mul_of_nonneg_left h ht.le).trans ?_
  rw [add_assoc,mul_add]
  exact add_le_add_left hc _

theorem chain_cold (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hu : 0 < u) (a : Bool) (n : ℕ) :
    t*(filling W t μ*(1-filling W t μ)) ≤
      ((2*len n:ℕ):ℝ)*bill W t u (zeroObs W t μ 0 true 0 0 (ray a)) + t*(4*err n) := by
  have hd := density_cooling hW ht ht' μ
  have hz := obs_cool hW ht ht' μ le_rfl true 0 0 (ray a)
  refine le_of_tendsto_of_tendsto ((hd.mul (hd.const_sub 1)).const_mul t)
    ((((hz.const_mul (1/u+t)).add_const (8*t*lip W t*u)).const_mul ((2*len n:ℕ):ℝ)).add_const
      (t*(4*err n))) ?_
  filter_upwards [eventually_ge_atTop u] with β hb
  exact chain_volume hW ht ht' μ hu hb a n

theorem positive_hopping (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hf : 0 < filling W t μ) (hf' : filling W t μ < 1) (a : Bool) :
    0 < zeroObs W t μ 0 true 0 0 (ray a) := by
  apply lt_of_le_of_ne (body_nn hW ht ht' μ _)
  intro h
  have hz (n : ℕ) : t * (filling W t μ * (1-filling W t μ)) ≤ t*(4*err n) := by
    have hl := ((((show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (8*t*lip W t)).const_mul ((2*len n:ℕ):ℝ)).add_const (t*(4*err n)))
    rw [mul_zero,mul_zero,zero_add] at hl
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hd := chain_cold hW ht ht' μ hu a n
    rw [← h,bill,mul_zero,zero_add] at hd
    exact hd
  have hl := (Charge.err_lim.const_mul 4).const_mul t
  rw [mul_zero,mul_zero] at hl
  exact (not_le.mpr (mul_pos ht (mul_pos hf (sub_pos.mpr hf'))))
    (ge_of_tendsto hl (Eventually.of_forall hz))

theorem contact_pos (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hf : 0 < filling W t μ) (hf' : filling W t μ < 1)
    {a : Bool} {K : ℝ} {R : Measure ℝ} (h : transport W t μ a K R) : 0 < K := by
  rw [(identified hW ht ht' h).1]
  exact (mul_pos ht (positive_hopping hW ht ht' hf hf' a)).trans_le (cold_dia_le hW ht ht' μ a)


theorem filling_range (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) : filling W t μ ∈ Set.Icc (0:ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto (density_cooling hW ht ht' μ)
  filter_upwards [eventually_ge_atTop 0] with β hb
  exact density_unit hW ht ht' hb μ

theorem inside_band (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {k : ℝ} (hd : HasDerivAt (filling W t) k μ) (hk : 0 < k) :
    0 < filling W t μ ∧ filling W t μ < 1 := by
  have h := filling_range hW ht ht'
  constructor
  · apply lt_of_le_of_ne (h μ).1
    intro he
    have hx : IsLocalMin (filling W t) μ := Eventually.of_forall fun x => he.ge.trans (h x).1
    exact hk.ne' (hx.hasDerivAt_eq_zero hd)
  · apply lt_of_le_of_ne (h μ).2
    intro he
    have hx : IsLocalMax (filling W t) μ := Eventually.of_forall fun x => (h x).2.trans he.ge
    exact hk.ne' (hx.hasDerivAt_eq_zero hd)

theorem quadratic_pos (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {κ : ℝ} (hm : HasDerivAt (filling W t) κ μ) (hκ : 0 < κ) {a : Bool} {K : ℝ} {R : Measure ℝ} (h : transport W t μ a K R) :
    0 < K ∧ 0 < 2 * ∫ E, 1/E^3 ∂R := by
  obtain ⟨h₁,h₂⟩ := inside_band hW ht ht' hm hκ
  have hk := contact_pos hW ht ht' h₁ h₂ h
  exact ⟨hk,coefficient_pos hW ht ht' h hk⟩

end DirtyBH.Mobility
