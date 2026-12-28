module

public import DirtyBH.Conjugation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Hole

open HC Wire Scale Pressure Optics Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}
variable {L k n : ℕ} {u r : ℝ} {R : Measure ℝ} {a : Bool}

theorem density (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hb : 0 ≤ β) (i : I) :
    oneBody (ham v μ J) β i i = 1 - oneBody (ham (-v) (-μ) J) β i i := by
  have hp := part_pos (-v) (-μ) hJ hb
  rw [oneBody,← tr,map_mul,thermal v μ hs hd,number,smul_mul_assoc,trace_smul,smul_eq_mul,
    partition v μ hs hd,mul_div_mul_left _ _ (Real.exp_pos _).ne',
    mul_sub,mul_one,trace_sub,sub_div]
  change part _ _ / part _ _ - _ = _
  rw [div_self hp.ne']
  rfl

theorem connected (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hb : 0 ≤ β) (u : ℝ) (i j : I) :
    Optics.link (ham v μ J) β u i i j j =
      Optics.link (ham (-v) (-μ) J) β u i i j j := by
  have hc (x : I) : flipM I (Neutral.centredNumber (ham v μ J) β x) =
      -Neutral.centredNumber (ham (-v) (-μ) J) β x := by
    rw [Neutral.centredNumber,map_sub,map_smul,map_one,number,density v μ hJ hs hd hb,
      sub_smul,one_smul,Neutral.centredNumber]
    abel
  rw [← Neutral.raw_centre (ham_symm v μ hs) (part_pos v μ hJ hb),
    ← Neutral.raw_centre (ham_symm (-v) (-μ) hs) (part_pos (-v) (-μ) hJ hb)]
  change paired _ _ _ _ _ = paired _ _ _ _ _
  rw [pair v μ hs hd,hc,hc]
  simp only [paired,mul_neg,neg_mul,neg_neg]

theorem frozen_density (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0) (u : ℝ) (i j : I) :
    frozen false (ham v μ J) u i i j j =
      frozen false (ham (-v) (-μ) J) u i i j j := by
  apply tendsto_nhds_unique (sensor_cooling (ham_symm v μ hs) u false i i j j)
  refine (sensor_cooling (ham_symm (-v) (-μ) hs) u false i i j j).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with β hb
  exact (connected v μ hJ hs hd hb u i j).symm

open Band

theorem probe (g : Packet k) (ht : 0 < t) (μ : ℝ) (a : Bool) (n : ℕ)
    (v : Patch (n+1) → ℝ) :
    localDip g t μ a n v = localDip g t (-μ) a n (-v) := by
  have G := patch_g ht (n+1)
  simp only [localDip,dip,localGram,Band.gram]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  exact congrArg (tones g) (funext fun u => frozen_density v μ G.nn G.symm (patch_loop _ _) u _ _)

omit [DecidableEq I] in
theorem reflect (hW : 0 < W) (f : (I → ℝ) → ℝ) :
    (∫ v, f (-v) ∂iid I W) = ∫ v, f v ∂iid I W := by
  rw [iid_integral hW,iid_integral hW]
  congr 1
  let D := box I (-W) W
  have he : (fun v : I → ℝ => -v) '' D = D := by
    have h (v : I → ℝ) (hv : v ∈ D) : -v ∈ D :=
      ⟨fun i => neg_le_neg (hv.2 i),fun i => neg_le.mp (hv.1 i)⟩
    exact Set.Subset.antisymm (by rintro _ ⟨v,hv,rfl⟩; exact h v hv)
      (fun v hv => ⟨-v,h v hv,neg_neg _⟩)
  have h := (Measure.measurePreserving_neg (volume : Measure (I → ℝ))).setIntegral_image_emb
    (MeasurableEquiv.neg (I → ℝ)).measurableEmbedding f D
  change (∫ v in (fun v : I → ℝ => -v) '' D, f v) = _ at h
  rw [he] at h
  exact h.symm

theorem dip_average (g : Packet k) (hW : 0 < W) (ht : 0 < t) (μ : ℝ) (a : Bool) (n : ℕ) :
    (∫ v, localDip g t μ a n v ^ 2 ∂iid (Patch (n+1)) W) =
      ∫ v, localDip g t (-μ) a n v ^ 2 ∂iid (Patch (n+1)) W := by
  exact (integral_congr_ae (Eventually.of_forall fun v => congrArg (· ^ 2)
    (probe g ht μ a n v))).trans (reflect hW fun v => localDip g t (-μ) a n v ^ 2)

end DirtyBH.Hole
