module

public import DirtyBH.Trim

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



theorem gap_lim (a : ℝ) : Tendsto (fun n => 2 * loss n * a) atTop (𝓝 0) := by
  simpa using (loss_lim.const_mul 2).mul_const a

theorem series {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ n, |f (n+1) - f n| ≤ loss n * a) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
    ∀ n, |limUnder atTop f - f n| ≤ 2 * loss n * a := by
  have ht (n m : ℕ) (hn : n ≤ m) :
      |f m - f n| ≤ 2 * loss n * a - 2 * loss m * a := by
    induction m,hn using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      refine (abs_sub_le (f (k+1)) (f k) (f n)).trans ((add_le_add (h k) ih).trans_eq ?_)
      rw [loss_succ]; ring
  have hi (n m : ℕ) (hn : n ≤ m) : |f m - f n| ≤ 2 * loss n * a :=
    (ht n m hn).trans (sub_le_self _ (by have := loss_pos m; positivity))
  have hc : CauchySeq f := cauchySeq_of_le_tendsto_0' _ (fun n m h => by
    rw [Real.dist_eq,abs_sub_comm]; exact hi n m h) (gap_lim a)
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete hc
  rw [hc.limUnder_eq]
  refine ⟨hc,fun n => le_of_tendsto (hc.sub_const (f n)).abs ?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hi n m hm

theorem series_uniform {X : Type} {a : ℝ} {S : Set X} {f : ℕ → X → ℝ} (ha : 0 ≤ a)
    (h : ∀ n x, x ∈ S → |f (n+1) x - f n x| ≤ loss n * a) :
    TendstoUniformlyOn f (fun x => limUnder atTop fun n => f n x) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [(gap_lim a).eventually (gt_mem_nhds he)] with n hn x hx
  rw [Real.dist_eq]
  exact ((series (f := fun k => f k x) ha (fun k => h k x hx)).2 n).trans_lt hn

theorem approx_tendsto {α : Type} {l : Filter α} {f : α → ℝ}
    {g : ℕ → α → ℝ} {a : ℕ → ℝ} {b : ℝ}
    (hf : ∀ n, ∀ᶠ x in l, |f x - g n x| ≤ 2*loss n)
    (hg : ∀ n, Tendsto (g n) l (𝓝 (a n))) (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto f l (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/3 := by positivity
  have h₀ : Tendsto (fun n => 2*loss n) atTop (𝓝 0) := by simpa using loss_lim.const_mul 2
  obtain ⟨n,hn,hb⟩ := ((h₀.eventually (gt_mem_nhds he')).and
    (Metric.tendsto_nhds.mp ha _ he')).exists
  filter_upwards [hf n,Metric.tendsto_nhds.mp (hg n) _ he'] with x hx hx'
  rw [← Real.dist_eq] at hx
  exact lt_of_le_of_lt (dist_triangle (f x) (g n x) b)
    (by linarith [dist_triangle (g n x) (a n) b])

abbrev Patch (n : ℕ) := ↥(frame (len n))

def root (n : ℕ) : Patch n := ⟨0, by simp [frame_mem,len_pos]⟩

def localJ (t : ℝ) (n : ℕ) := sub (gridBond t) (frame (len n))
def localD (n : ℕ) := sub gridDist (frame (len n))

theorem patch_g (ht : 0 < t) (n : ℕ) : Layout (localD n) (localJ t n) t :=
  plane _ ht.le

theorem patch_loop (t : ℝ) (n : ℕ) (x : Patch n) : localJ t n x x = 0 := by
  simp [localJ,Scale.sub,gridBond]

def extend (n : ℕ) (x : Patch n) : Patch (n+1) := ⟨x.val,by
  rw [frame_mem,len_succ]
  have h := (frame_mem _).mp x.property
  omega⟩

theorem extend_inj (n : ℕ) : Function.Injective (extend n) :=
  by
    intro x y h
    simp only [extend,Subtype.mk.injEq] at h
    exact Subtype.ext h

theorem extend_cover (n : ℕ) (y : Patch (n+1)) :
    y ∈ ball (localD (n+1)) (root (n+1)) (len n) ↔ y ∈ Set.range (extend n) := by
  have h : y ∈ ball (localD (n+1)) (root (n+1)) (len n) ↔ y.val ∈ frame (len n) := by
    simp [mem_ball,frame_mem,root,localD,Scale.sub,gridDist]
  rw [h]
  exact ⟨fun hy => ⟨⟨y.val,hy⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩

def boxM (W t β : ℝ) (n : ℕ) := m W (localJ t n) β (root n)
def boxC (W t : ℝ) (n : ℕ) := cm W (localJ t n) (root n)
def boxD (W t : ℝ) (n : ℕ) := cdm W (localJ t n) (root n)

theorem patch_size (n : ℕ) : Fintype.card (Patch n) ≤ cap (len n) := by
  simpa only [Patch,Fintype.card_coe] using frame_bound (len n)

theorem boxM_step (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 ≤ β)
    (μ : ℝ) (n : ℕ) :
    |boxM W t β (n+1) μ - boxM W t β n μ| ≤ loss n := by
  have g := patch_g ht (n+1)
  have h := transport_m (J' := localJ t n) hW g.nn hb (extend_inj n) (extend_cover n)
    (fun _ _ => rfl) (root n)
  unfold boxM
  rw [← h]
  exact (trim_mean g hW ht hb n _ continuous_id
    (near_free hW ht ht' hb μ n g (root (n+1)))).trans (error_loss n)


theorem boxC_step (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (n : ℕ) :
    |boxC W t (n+1) μ - boxC W t n μ| ≤ loss n := by
  have h (k : ℕ) := m_limit hW (patch_g ht k).nn (patch_g ht k).symm (root k) μ
  apply le_of_tendsto (((h (n+1)).sub (h n)).abs)
  filter_upwards [eventually_ge_atTop 0] with β hb
  exact boxM_step hW ht ht' hb μ n

theorem boxD_step (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hm : |μ| ≤ W/2) (n : ℕ) :
    |boxD W t (n+1) μ - boxD W t n μ| ≤ loss n * (scaleUp⁻¹ * W⁻¹) := by
  rw [loss,mul_mul_mul_comm scaleUp,mul_inv_cancel₀ scaleUp_pos.ne',one_mul]
  have h (k : ℕ) := dm_limit hW (patch_g ht k).nn (patch_g ht k).symm (root k) μ
  apply le_of_tendsto (((h (n+1)).sub (h n)).abs)
  have htW : Tendsto (fun β : ℝ => β*W) atTop atTop := tendsto_id.atTop_mul_const hW
  filter_upwards [eventually_gt_atTop 0,htW.eventually (eventually_ge_atTop 32)] with β hb hc
  have g := patch_g ht (n+1)
  have hj := transport_dm (J' := localJ t n) hW g.nn hb.le (extend_inj n) (extend_cover n)
    (fun _ _ => rfl) (root n) μ
  simp only [← hj,← div_eq_mul_inv]
  refine (trim_dm g hW ht ht' hb hc hm (patch_loop t _) n (root (n+1))).trans ?_
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (patch_size (n+1)))
    (tiny_pos n).le).trans (cap_tiny n)) hW.le

end DirtyBH.Pressure
