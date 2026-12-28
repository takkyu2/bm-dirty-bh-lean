module

public import DirtyBH.Overlap

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {F : ℝ → Mat I} {D : ∀ z, Basis (F z)} {a : ℝ} {x : I} {l : ℝ → Conf I}

def shiftAt (F : ℝ → Mat I) (x : I) (a : ℝ) :=
  ∀ᶠ z in 𝓝 a, F z - F a = (z-a) • hop x x

def level (D : ∀ z, Basis (F z)) (l : ℝ → Conf I) (z : ℝ) := (D z).e (l z)

/-- A single simple eigenvalue within one number sector. There is no assumption
that the eigenvectors as supplied at different parameters have consistent signs. -/
structure Branch (D : ∀ z, Basis (F z)) (l : ℝ → Conf I) (a : ℝ) : Prop where
  simple : ∀ k, (D a).q k = (D a).q (l a) → (D a).e k = level D l a → k = l a
  fixed : ∀ᶠ z in 𝓝 a, (D z).q (l z) = (D a).q (l a)
  cont : ContinuousAt (level D l) a

def phase (D : ∀ z, Basis (F z)) (l : ℝ → Conf I) (a z : ℝ) :=
  if overlap (D a) (D z) (l a) (l z) < 0 then (-1:ℝ) else 1

def coords (D : ∀ z, Basis (F z)) (l : ℝ → Conf I) (a z : ℝ) (k : Conf I) :=
  phase D l a z * overlap (D a) (D z) k (l z)

theorem coords_base (D : ∀ z, Basis (F z)) (l : ℝ → Conf I) (a : ℝ) (k : Conf I) :
    coords D l a a k = if k = l a then 1 else 0 := by
  norm_num [coords,phase,overlap_same,Matrix.one_apply]

theorem coords_norm (D : ∀ z, Basis (F z)) (l : ℝ → Conf I) (a z : ℝ) :
    ∑ k, coords D l a z k ^ 2 = 1 := by
  have h : phase D l a z ^ 2 = 1 := by unfold phase; split <;> norm_num
  simp only [coords,mul_pow,h,one_mul,overlap_norm]

theorem coeff_bound {α : Type} [Fintype α] (f : α → ℝ) (h : ∑ k, f k^2 ≤ 1) (i : α) :
    |f i| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  exact (single_le_sum (f := fun k => f k^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h

theorem coords_main (D : ∀ z, Basis (F z)) (l : ℝ → Conf I) (a z : ℝ) :
    coords D l a z (l a) = Real.sqrt (1 - ∑ k ∈ univ.erase (l a), coords D l a z k ^ 2) := by
  have h := coords_norm D l a z
  rw [← add_sum_erase univ _ (mem_univ (l a))] at h
  rw [← eq_sub_of_add_eq h,Real.sqrt_sq_eq_abs]
  refine (abs_of_nonneg ?_).symm
  unfold coords phase
  split <;> linarith

def row (D : ∀ z, Basis (F z)) (l : ℝ → Conf I) (x : I) (a z : ℝ) (k : Conf I) :=
  ∑ r, occ (D a) x k r * coords D l a z r

theorem row_bound (D : ∀ z, Basis (F z)) (l : ℝ → Conf I) (x : I) (a z : ℝ) (k : Conf I) :
    |row D l x a z k| ≤ 1 := by
  exact (abs_sum_le_sum_abs _ _).trans (products univ (occ (D a) x k) (coords D l a z)
    ((occ_norm (D a) x k).trans_le (density_mem (D a) x k).2) (coords_norm D l a z).le)

theorem shiftAt.eq (h : shiftAt F x a) (D : ∀ z, Basis (F z)) (l : ℝ → Conf I) (k : Conf I) :
    ∀ᶠ z in 𝓝 a, (level D l z - (D a).e k)*coords D l a z k = (z-a)*row D l x a z k := by
  filter_upwards [h] with z hz
  have he := comparison (D a) (D z) k (l z)
  rw [hz,between,mul_smul_comm,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul] at he
  change _ = (z-a) * between (D a) (D z) (hop x x) k (l z) at he
  rw [between_left,Matrix.mul_apply] at he
  simp only [level,coords,row,occ]
  rw [mul_left_comm,he,mul_left_comm (phase _ _ _ _)]
  congr 1
  rw [Finset.mul_sum]
  exact sum_congr rfl fun r _ => by ring

theorem row_base (D : ∀ z, Basis (F z)) (l : ℝ → Conf I) (x : I) (a : ℝ) (k : Conf I) :
    row D l x a a k = occ (D a) x k (l a) := by simp [row,coords_base]

theorem Branch.other (hl : Branch D l a) {k : Conf I} (h : k ≠ l a)
    (he : level D l a = (D a).e k) : ∀ᶠ z in 𝓝 a, coords D l a z k = 0 := by
  filter_upwards [hl.fixed] with z hz
  by_contra hn
  exact h (hl.simple k ((overlap_charge _ _ (right_ne_zero_of_mul hn)).trans hz) he.symm)

theorem Branch.cont_other (hl : Branch D l a) (hf : shiftAt F x a)
    {k : Conf I} (h : k ≠ l a) : ContinuousAt (fun z => coords D l a z k) a := by
  change Tendsto _ _ (𝓝 (coords D l a a k))
  rw [coords_base,ite_eq_right h]
  by_cases he : level D l a = (D a).e k
  · exact tendsto_const_nhds.congr' ((hl.other h he).mono (fun _ hz => hz.symm))
  have hn : ContinuousAt (fun z => level D l z - (D a).e k) a := hl.cont.sub continuousAt_const
  have hx : Tendsto (fun z => |z-a|) (𝓝 a) (𝓝 0) := by
    simpa using ((continuousAt_id (x := a)).sub (continuousAt_const (y := a))).abs.tendsto
  have hr : Tendsto (fun z => (z-a)*row D l x a z k) (𝓝 a) (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun z => ?_) hx
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (row_bound _ _ _ _ _ _)
  have ht := hr.div hn.tendsto (sub_ne_zero.mpr he)
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [hf.eq D l k,hn.eventually_ne (sub_ne_zero.mpr he)] with z hz hnz
  exact (div_eq_iff hnz).mpr (by dsimp; rw [← hz,mul_comm])

end DirtyBH.Res
