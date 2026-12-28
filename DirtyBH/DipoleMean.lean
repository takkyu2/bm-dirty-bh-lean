module

public import DirtyBH.Dipole

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Band

open HC Wire Scale Pressure Optics Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}
variable {L k n : ℕ} {u r : ℝ} {R : Measure ℝ} {a : Bool}
variable {g : Packet k}

def localP (W t μ u : ℝ) (n : ℕ) (a : Bool) :=
  Optics.piece a (len n) (fun b i j l => frozenObs W t μ u b i j l n)

theorem localP_error (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hu : 0 ≤ u) (hn : 4 ≤ n ∧ Enough W t n) (a : Bool) :
    |coldP W t μ u a - localP W t μ u n a| ≤ 9 * budget n * eps n := by
  have hp := eps_pos n
  have hz : (0:Site) ∈ frame (len n) := by simp [frame_mem,len]
  have hh := Neutral.sum_cap a (fun i => zeroObs W t μ u false i i 0 -
    frozenObs W t μ u false i i 0 n) (Subset.refl (frame (len n)))
    (by positivity : 0 ≤ 15*eps n) (fun i hi => obs_est hW ht ht' μ hu false hn hi hi hz)
  refine (abs_sub_le _ (Optics.piece a (len n) (zeroObs W t μ u)) _).trans
    ((add_le_add (Neutral.cold_tail hW ht ht' μ hu (n := n) ⟨by have := hn.1; omega,hn.2⟩ a) le_rfl).trans ?_)
  simp only [localP,Optics.piece,← sub_div,← neg_sub',abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [mul_sub,sum_sub_distrib] at hh
  have h₂ := mul_le_mul_of_nonneg_right (budget_one n) hp.le
  unfold budget at *
  linarith only [hh,h₂,hp]

theorem tone_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → Ω → ℝ} (g : Packet k) (hi : ∀ i, Integrable (f (g i).2) P) :
    (∫ v, tones g (fun u => f u v) ∂P) = tones g (fun u => ∫ v, f u v ∂P) := by
  unfold tones
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  simp only [integral_const_mul]

theorem base_avg (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (μ : ℝ) (a : Bool) (n : ℕ) :
    Integrable (fun v => baseCost a n (localGram g t μ n v)) (iid (Patch (n+1)) W) ∧
    (∫ v, baseCost a n (localGram g t μ n v) ∂iid (Patch (n+1)) W) =
      -tones g (fun u => localP W t μ u n a) := by
  let P := iid (Patch (n+1)) W
  let _ := iid_prob (I := Patch (n+1)) hW
  let G := patch_g ht (n+1)
  have hi (i) : Integrable (fun v => lin a i ^2 * localGram g t μ n v i) P :=
    (gram_int hg hW μ G.nn G.symm _ _).const_mul _
  have he (i) : (∫ v, localGram g t μ n v i ∂P) =
      tones g (fun u => frozenObs W t μ u false i i 0 n) := by
    simp only [localGram,gram,frozenObs,Neutral.place_zero]
    apply tone_integral
    intro j
    refine (integrable_const (1:ℝ)).mono'
      (frozen_meas μ _ G.nn G.symm _ _).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    exact frozen_abs v μ (hg.1 j).le G.nn G.symm _ _
  refine ⟨(integrable_finsetSum _ (fun i _ => hi i)).div_const _,?_⟩
  unfold baseCost
  rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul,he,tones,localP,Optics.piece,Finset.sum_div,Finset.mul_sum,
    mul_div_assoc,neg_div,mul_neg,sum_neg_distrib,neg_neg]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem dip_mean (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) (hn : 4 ≤ n ∧ Enough W t n) :
    (∫ v, localDip g t μ a n v^2 ∂iid (Patch (n+1)) W) / budget n -
      tones g (fun u => localP W t μ u n a) ≤ 56 * budget n * size g * eps n := by
  let z v := localDip g t μ a n v / budget n
  let G := patch_g ht (n+1)
  let _ := iid_prob (I := Patch (n+1)) hW
  have hz : Measurable z := (dip_meas g ht μ a n).div_const _
  have hz' (v) : |z v| ≤ 1 := by
    unfold z
    rw [abs_div,abs_of_pos (budget_pos n)]
    exact (div_le_one (budget_pos n)).mpr (local_bound hg ht μ a n v)
  have hi (i) := score_average hz hz' (gram_int hg hW μ G.nn G.symm
    (root _) (placeAt _ i)) 0 (lin a i)
  obtain ⟨hb,he⟩ := base_avg hg hW ht μ a n
  rw [sub_eq_add_neg,← he,← integral_div,← integral_add
    ((dip_integrable hg hW ht μ a n).div_const _) hb]
  refine (integral_mono (((dip_integrable hg hW ht μ a n).div_const _).add hb)
    (integrable_finsetSum _ (fun i _ => hi i)) (fun v => dip_gain a n
      (c := localGram g t μ n v) (fun _ => gram_bound hg v μ G.nn G.symm _ _))).trans ?_
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact surplus_le hg hW ht ht' μ a hz hz' hn

/-- A finite-volume dipole contributes to the actual total current.
The volume and temperature limits are already taken in the response. -/
theorem dipole_response (hg : windowed g) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {K : ℝ} (h : transport W t μ a K R) (hn : 4 ≤ n ∧ Enough W t n) :
    (∫ v, localDip g t μ a n v^2 ∂iid (Patch (n+1)) W) / budget n ≤
      response g R + 65 * budget n * size g * eps n := by
  have hb := tone_bound g (f := fun u => coldP W t μ u a - localP W t μ u n a)
    (fun i => localP_error hW ht ht' μ (hg.1 i).le hn a)
  rw [tone_sub] at hb
  rw [(response_eq hW ht ht' h hg).2]
  linarith only [(abs_le.mp hb).1, dip_mean hg hW ht ht' μ a hn]

end DirtyBH.Band
