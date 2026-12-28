module

public import DirtyBH.Sensor

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


variable {n : ℕ} {i j l : Site} {u : ℝ}

theorem obs_diff (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ u) (hb : u ≤ β) (b : Bool) (hn : 4 ≤ n)
    (hi : i ∈ frame (len n)) (hj : j ∈ frame (len n)) (hl : l ∈ frame (len n))
    (hL : 4*len (n+1) < L) {v : Torus L → ℝ} {x : Torus L}
    (hv : v ∉ centred W t μ β radius (bond t) n x) :
    |globalObs t μ β u b i j l v x -
      localObs t μ β u b i j l n (v ∘ patchAt x)| ≤ 10 * eps n := by
  let g := torus (L := L) ht.le
  let D := ball radius x (len (n+1))
  let K := ham v μ (restrictJ D (bond t))
  obtain ⟨he,hx,_,hr,heJ⟩ := patch_at (t := t) x hL
  have hL' : 2 * len n < L := by rw [len_succ] at hL; omega
  have h (z : Site) (hz : z ∈ frame (len n)) :
      shift x z ∈ D ∧ radius x (shift x z) < len n ∧
      patchAt x (placeAt (n+1) z) = shift x z := by
    have h' := rad_shift x hz hL'
    exact ⟨mem_ball.mpr (h'.trans_le (by rw [len_succ]; omega)),h',
      by rw [patchAt,placeAt_val hz (Nat.le_succ n)]⟩
  obtain ⟨hi₁,hi₂,hi₃⟩ := h _ hi
  obtain ⟨hj₁,_,hj₃⟩ := h _ hj
  obtain ⟨hl₁,_,hl₃⟩ := h _ hl
  have hxx : x ∈ D := inside g (len_pos _) x
  have he' : localObs t μ β u b i j l n (v ∘ patchAt x) =
      sensor b K β u (shift x i) (shift x j) x (shift x l) := by
    unfold localObs sensor K
    rw [← show (fun i j => bond t (patchAt x i) (patchAt x j)) =
      localJ t (n+1) from funext fun i => funext (heJ i)]
    rw [equal_time,equal_time,← (Block.embedding v μ (bond t) he hr (hu.trans hb) (root _) _).1,
      ← Block.embedLink v μ (bond t) he hr (hu.trans hb),hi₃,hj₃,hl₃,hx]
  have h₁ := interior_leak g hW ht ht' (hu.trans hb) hn
    (y := x) (by rw [g.self]; omega) hv
  have h₂ := interior_leak g hW ht ht' (hu.trans hb) hn (x := x) (y := shift x i) (by omega) hv
  rw [he',globalObs,sensor,sensor]
  split
  · rw [equal_time,equal_time]
    have h' := edge_cut v μ g.nn g.symm D hxx (hu.trans hb) le_rfl (shift x l)
    simp only [hl₁,↓reduceIte] at h'
    exact h'.trans (h₁.trans (by linarith [eps_pos n]))
  · exact (link_leak v μ g.nn g.symm D hu hb _ _ _ _ hi₁ hj₁ hxx hl₁).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 5)).trans_eq
        (by ring))

theorem avg_diff (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (hu : 0 ≤ u) (hb : u ≤ β) (b : Bool) (hn : 4 ≤ n)
    (hi : i ∈ frame (len n)) (hj : j ∈ frame (len n)) (hl : l ∈ frame (len n))
    (hL : 4*len (n+1) < L) (v : Torus L → ℝ)
    (hv : v ∉ excess (centred W t μ β radius (bond t) n) (eps n)) :
    |spatial (globalObs t μ β u b i j l v) - patchMean (localObs t μ β u b i j l n) v| ≤
      14 * eps n := by
  let F := globalObs t μ β u b i j l v
  let G := fun x => localObs t μ β u b i j l n (v ∘ patchAt x)
  let E := centred W t μ β (radius (L := L)) (bond t) n
  let R := fun x => (E x).indicator (fun _ => (1:ℝ)) v
  have h : ∑ x, R x ≤ 2 * eps n * (L:ℝ)^2 := le_of_not_gt hv
  have he (x : Torus L) : |F x - G x| ≤ 10*eps n + 2 * R x := by
    by_cases hx : v ∈ E x
    · have h₁ : |F x| ≤ 1 := sensor_le _ _ (torus ht.le).nn (torus ht.le).symm hu hb _ _ _ _ _
      have h₂ : |G x| ≤ 1 := sensor_le _ _ (patch_g ht _).nn (patch_g ht _).symm hu hb _ _ _ _ _
      rw [show R x = 1 from Set.indicator_of_mem hx _]
      linarith [abs_sub (F x) (G x),eps_pos n]
    · rw [show R x = 0 from Set.indicator_of_notMem hx _,mul_zero,add_zero]
      exact obs_diff hW ht ht' hu hb b hn hi hj hl hL hx
  have hp : 0 < L := by omega
  change |(∑ x, F x)/(L:ℝ)^2 - (∑ x, G x)/(L:ℝ)^2| ≤ _
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (L:ℝ)),div_le_iff₀ (by positivity),
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => he x).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum]
  simp only [card_univ,Torus,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  linarith

end DirtyBH.Optics
