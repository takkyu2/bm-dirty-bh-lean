module

public import DirtyBH.Free
public import DirtyBH.Refresh

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}


omit [DecidableEq I] in
theorem deriv_shell {C : ℝ} (hW : 0 < W) (hC : 0 ≤ C)
    {f g : (I → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hr : ∀ v, f v ∈ Set.Icc (0:ℝ) C)
    (hd : ∀ v x, HasDerivAt (fun r => f (v + fun _ => r)) (-g (v + fun _ => x)) x)
    {B : ℝ} (hB : ∀ v, |g v| ≤ B) :
    (∫ v, g v ∂iid I W) ≤ C * Fintype.card I / (2*W) := by
  let _ := iid_prob (I := I) hW
  let F := fun (x : ℝ) (v : I → ℝ) => f (v + fun _ => x)
  let G := fun (x : ℝ) (v : I → ℝ) => -g (v + fun _ => x)
  have hc (x : ℝ) : Continuous (F x) := hf.comp (continuous_id.add continuous_const)
  have he (x : ℝ) : Continuous (G x) := (hg.comp (continuous_id.add continuous_const)).neg
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (x₀ := 0) (μ := iid I W) (bound := fun _ => B)
    univ_mem (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
    (iid_int hW (hc 0)) (he 0).aestronglyMeasurable
    (ae_of_all _ fun v x _ => by rw [Real.norm_eq_abs]; exact (abs_neg _).le.trans (hB _))
    (integrable_const _) (ae_of_all _ fun v x _ => hd v x)).2
  have hz : F 0 = f := by funext v; simp [F,show (fun _ : I => (0:ℝ)) = 0 from rfl]
  have hz' : G 0 = fun v => -g v := by funext v; simp [G,show (fun _ : I => (0:ℝ)) = 0 from rfl]
  rw [hz',integral_neg] at h
  have ht := h.neg.tendsto_slope_zero_right
  rw [neg_neg] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [Ioc_mem_nhdsGT (show 0 < 2*W by positivity)] with r hr'
  simp only [Pi.neg_apply,zero_add]
  rw [hz,neg_sub_neg,← integral_sub (iid_int hW hf) (iid_int hW (hc r)),smul_eq_mul,
    inv_mul_le_iff₀ hr'.1]
  have hh := shell hW (show 0 ≤ r/2 by linarith [hr'.1]) (by linarith [hr'.2]) hC f hf hr
  rw [show 2*(r/2)=r by ring] at hh
  refine hh.trans_eq ?_
  ring

omit [Fintype I] in
theorem lock_ct (i : I) (p : ℝ) : Continuous (lock i p) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp [lock,h]; exact continuous_const
  · simpa only [lock, Function.update_of_ne h] using continuous_apply (A := fun _ : I => ℝ) j

theorem lock_shift (i : I) (p μ : ℝ) (J : I → I → ℝ) (v : I → ℝ) (x r : ℝ) :
    ham (lock i p (v + fun _ => x+r)) μ J =
      ham (lock i p (v + fun _ => x)) μ J + r • diagonal (without i) := by
  have h (m : Conf I) :
      diagE (lock i p (v + fun _ => x+r)) μ m =
      diagE (lock i p (v + fun _ => x)) μ m + r * without i m := by
    unfold diagE without mass
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (pop m) (mem_univ i),add_sub_cancel_left]
    simp only [lock,Function.update_self,add_assoc,Finset.mul_sum,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.mp hj).1,Function.update_of_ne (mem_erase.mp hj).1]
      simp only [Pi.add_apply]; ring
  rw [ham,ham,sub_add_eq_add_sub,← diagonal_smul,diagonal_add]
  exact congrArg (fun a => diagonal a - _) (funext h)

theorem lock_deriv (i : I) (p μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 < β) (v : I → ℝ) (x : ℝ) :
    HasDerivAt (fun r => phi (ham (lock i p (v + fun _ => r)) μ J) β)
      (-avg (ham (lock i p (v + fun _ => x)) μ J) β (without i)) x := by
  have h := phi_var hb (F := fun r => ham (lock i p (v + fun _ => r)) μ J)
    x (-without i) (part_pos _ _ hJ hb.le) fun r => by
      rw [lock_shift,show diagonal (-without i) = -diagonal (without i) from
        (diagonal_neg _).symm,smul_neg,sub_neg_eq_add]
  simpa only [avg,Pi.neg_apply,neg_mul,sum_neg_distrib,neg_div] using h

def gate (i : I) (p : ℝ) (J : I → I → ℝ) (μ β η : ℝ) (v : I → ℝ) :=
  avg (ham (lock i p v) (μ+η) J) β (without i) -
    avg (ham (lock i p v) (μ-η) J) β (without i)

theorem gate_nn (i : I) (p μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 ≤ β) (he : 0 ≤ η) (v : I → ℝ) : 0 ≤ gate i p J μ β η v :=
  sub_nonneg.mpr (others_mono _ hJ hb i (by linarith : μ-η ≤ μ+η))

theorem gate_ct (i : I) (p μ η : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β) :
    Continuous (gate i p J μ β η) := by
  have h (u : ℝ) : Continuous fun v => avg (ham (lock i p v) u J) β (without i) := by
    simp_rw [avg_others]
    exact ((mean_ct u hJ hb).sub (green_ct u β hJ hb i i)).comp (lock_ct i p)
  exact (h _).sub (h _)

theorem gate_expect (i : I) (p μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hW : 0 < W) (hb : 0 < β) (he : 0 < η) :
    (∫ v, gate i p J μ β η v ∂iid I W) ≤ (Fintype.card I:ℝ)^2 * (η/W) := by
  let f := fun v => phi (ham (lock i p v) (μ+η) J) β - phi (ham (lock i p v) (μ-η) J) β
  have hf : Continuous f :=
    ((phi_ct _ hJ hb.le).sub (phi_ct _ hJ hb.le)).comp (lock_ct i p)
  refine (deriv_shell (B := (Fintype.card I:ℝ)+1) hW (by positivity : 0 ≤ 2*η*Fintype.card I)
    hf (gate_ct _ _ _ _ hJ hb.le) (fun v => phi_range _ _ hJ hb he) ?_ ?_).trans_eq (by ring)
  · intro v x
    have h := (lock_deriv i p (μ+η) hJ hb v x).sub (lock_deriv i p (μ-η) hJ hb v x)
    rw [gate,neg_sub]
    rw [neg_sub_neg] at h
    exact h
  · intro v
    rw [abs_of_nonneg (gate_nn _ _ _ hJ hb.le he.le v),gate,avg_others,avg_others]
    have hm (u : ℝ) := mean_range (lock i p v) u hJ hb.le
    have hg (u : ℝ) := green_range (lock i p v) u hJ hs hb.le le_rfl i i
    linarith [(hm (μ+η)).2,(hm (μ-η)).1,(hg (μ+η)).1,(hg (μ-η)).2]

end DirtyBH.Pressure
