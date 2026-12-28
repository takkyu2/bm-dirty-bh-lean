module

public import DirtyBH.ConvexTrace

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}


variable {p : ℝ → Bool} {X : Mat I}

def proj (I : Type) [Fintype I] [DecidableEq I] (p : ℝ → Bool) : Mat I :=
  diagonal (fun m => if p (mass m) then 1 else 0)

def levelTest (k : ℤ) (r : ℝ) := decide (r = k)
def feasible (I : Type) [Fintype I] [DecidableEq I] (p : ℝ → Bool) :=
  ∃ m : Conf I, p (mass m) = true

open scoped Classical

def levels (I : Type) [Fintype I] [DecidableEq I] :=
  (Finset.Icc (0:ℤ) (Fintype.card I)).filter (fun k => feasible I (levelTest k))

theorem mem_levels (I : Type) [Fintype I] [DecidableEq I] (k : ℤ) :
    k ∈ levels I ↔ feasible I (levelTest k) := by
  rw [levels,mem_filter,and_iff_right_iff_imp]
  rintro ⟨m,h⟩
  simp only [levelTest,decide_eq_true_eq] at h
  have he := mass_range m
  rw [h,Set.mem_Icc] at he
  rw [Finset.mem_Icc]
  exact_mod_cast he

theorem levels_size (I : Type) [Fintype I] [DecidableEq I] :
    (levels I).card ≤ Fintype.card I + 1 := by
  unfold levels
  refine (card_filter_le _ _).trans ?_
  rw [Int.card_Icc]
  omega

theorem proj_trans (p : ℝ → Bool) : (proj I p)ᵀ = proj I p := diagonal_transpose _
theorem proj_sq (p : ℝ → Bool) : proj I p * proj I p = proj I p := by
  rw [proj,diagonal_mul_diagonal]; congr 1; ext; split <;> simp

theorem proj_hop (p : ℝ → Bool) (x : I) :
    hop x x * proj I p = proj I p * hop x x := by
  simp only [proj,hop,occupied,diagonal_mul_diagonal]; congr 1; ext; exact mul_comm _ _

theorem proj_heat (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (u : ℝ) (p : ℝ → Bool) :
    heat (ham v μ J) u * proj I p = proj I p * heat (ham v μ J) u := by
  simpa only [restrictOp,mul_one,proj] using mask_comm v μ J u p 1

theorem restricted_trans (p : ℝ → Bool) (x : I) :
    (restrictOp p (hop x x))ᵀ = restrictOp p (hop x x) := by
  change (proj I p * hop x x)ᵀ = _
  rw [transpose_mul,proj_trans,show (hop x x)ᵀ = hop x x by simp [hop]]
  exact proj_hop p x

def Z (H : Mat I) (β : ℝ) (p : ℝ → Bool) := trace (heat H β * proj I p)
def occ (H : Mat I) (β : ℝ) (p : ℝ → Bool) (x : I) :=
  trace (heat H β * restrictOp p (hop x x))

def rho (H : Mat I) (β : ℝ) (p : ℝ → Bool) (x : I) := occ H β p x / Z H β p

def block (H : Mat I) (β u : ℝ) (p : ℝ → Bool) (x : I) :=
  corr H (restrictOp p (hop x x)) β u / Z H β p - (rho H β p x)^2

theorem Z_eq (H : Mat I) (β : ℝ) (p : ℝ → Bool) :
    Z H β p = ∑ m, if p (mass m) then heat H β m m else 0 := by
  simp [Z,proj,trace,mul_diagonal]

theorem occ_eq (H : Mat I) (β : ℝ) (p : ℝ → Bool) (x : I) :
    occ H β p x = ∑ m, if p (mass m) ∧ m x = true then heat H β m m else 0 := by
  simp only [occ,restrictOp,hop,occupied,trace,diag_apply,diagonal_mul_diagonal,mul_diagonal]
  exact sum_congr rfl fun m _ => by unfold pop; split_ifs <;> simp_all


theorem Z_pos (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (hp : feasible I p) : 0 < Z (ham v μ J) β p := by
  obtain ⟨m,hm⟩ := hp
  rw [Z_eq]
  refine sum_pos' (fun i _ => by split; exact heat_nn v μ hJ hb i i; exact le_rfl)
    ⟨m,mem_univ _,?_⟩
  have hh := (NN.scale hb (shift_nn v μ hJ)).exp_ge m m
  rw [Matrix.one_apply_eq,heat_scaled,Matrix.smul_apply,smul_eq_mul] at hh
  rw [ite_eq_left hm]
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hh) (Real.exp_pos _).le

theorem occ_le (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (p : ℝ → Bool) (x : I) :
    0 ≤ occ (ham v μ J) β p x ∧ occ (ham v μ J) β p x ≤ Z (ham v μ J) β p := by
  rw [occ_eq,Z_eq]
  constructor
  · exact sum_nonneg fun i _ => by split; exact heat_nn v μ hJ hb i i; exact le_rfl
  · exact sum_le_sum fun i _ => by
      have := heat_nn v μ hJ hb i i
      split_ifs <;> first | exact le_rfl | exact this | tauto

theorem rho_mem (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β)
    (hp : feasible I p) (x : I) : rho (ham v μ J) β p x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (occ_le v μ hJ hb p x).1 (Z_pos v μ hJ hb hp).le,
    (div_le_one (Z_pos v μ hJ hb hp)).mpr (occ_le v μ hJ hb p x).2⟩

end DirtyBH.Neutral
