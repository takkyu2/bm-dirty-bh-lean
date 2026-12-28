module

public import DirtyBH.Count

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


def shareTol (n : ℕ) : ℝ := (2^(20*(n-41)))⁻¹
def probFac (n : ℕ) : ℝ := (cap (2*len n):ℝ) * fail n / shareTol n ^ 2

theorem st_pos (n : ℕ) : 0 < shareTol n := by unfold shareTol; positivity

theorem pf_pos (n : ℕ) : 0 ≤ probFac n := by
  have := fail_pos n
  unfold probFac
  positivity

theorem st_le (n : ℕ) : fail n ≤ shareTol n := by
  have h : 4*n ≤ 40+2^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      by_cases hn : 2 ≤ n
      · have ht : 4 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 2 > 0) hn
        omega
      · omega
  apply inv_anti₀ (by positivity : (0:ℝ) < 2^(20*(n-41)))
  apply pow_le_pow_right₀ (by norm_num)
  unfold P; omega

theorem rate_st (n : ℕ) : rate n ≤ shareTol n := by
  apply inv_anti₀ (by positivity : (0:ℝ) < 2^(20*(n-41)))
  apply pow_le_pow_right₀ (by norm_num)
  unfold A
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    have : 0 < (4:ℕ)^n := by positivity
    omega

theorem pf_sum : Summable probFac := by
  apply Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 10] with n hn
  have hp : 33*n ≤ 2^n := by
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  rw [Real.norm_eq_abs,abs_of_nonneg (pf_pos _),probFac,
    show cap (2*len n) = 4 * cap (len n) by unfold cap; ring,
    Nat.cast_mul,cap_len,fail,shareTol,inv_pow,div_inv_eq_mul,
    show ((4:ℕ):ℝ) = 2^2 by norm_num,← pow_mul,← pow_add,
    mul_right_comm,← pow_add,← div_eq_mul_inv,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold P; omega


def wrong (t μ β : ℝ) (n : ℕ) (k : Torus L) :=
  {v | ¬near radius (bond t) t μ β (len n) (rate n) v k}

def many (t μ β : ℝ) (L : ℕ) :=
  ⋃ n : Fin L, excess (wrong (L := L) t μ β n.val) (shareTol n.val)

theorem many_le (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) (hl : 0 < L) :
    (iid (Torus L) W).real (many t μ β L) ≤ (∑' n, probFac n) * (1/(L:ℝ)^2) := by
  let _ := iid_prob (I := Torus L) hW
  have h (n : ℕ) : (iid (Torus L) W).real (excess (wrong t μ β n) (shareTol n)) ≤
      probFac n * (1/(L:ℝ)^2) := by
    by_cases hn : 41 ≤ n
    · let g := torus (L := L) ht.le
      let D := fun k : Torus L => ball radius k (len n)
      let E := fun k => miss (sub radius (D k)) (sub (bond t) (D k)) t μ β (len n) (rate n)
      exact excess_prob hW (fail_pos n).le (st_pos n) (st_le n) D
        (fun _ _ he => disjoint_balls g he) E
        (fun x => success_wide hW ht ht' hb μ n hn (g.subgraph (D x)) (size g (len_pos n) x)) hl
    · have hs : shareTol n = 1 := by simp [shareTol,Nat.sub_eq_zero_of_le (by omega : n ≤ 41)]
      have he : excess (wrong (L := L) t μ β n) (shareTol n) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro v hv
        simp only [excess,Set.mem_ofPred_eq] at hv
        apply hv.not_ge
        rw [hs]
        refine le_trans (b := ∑ _ : Torus L, (1:ℝ)) (sum_le_sum fun k _ => ?_) ?_
        · simp only [Set.indicator]; split <;> norm_num
        · simp only [sum_const,card_univ,nsmul_eq_mul,Torus,Fintype.card_prod,
            Fintype.card_fin,Nat.cast_mul]
          nlinarith [sq_nonneg (L:ℝ)]
      rw [he,measureReal_empty]
      exact mul_nonneg (pf_pos _) (by positivity)
  unfold many
  refine (measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum fun n _ => h n.val).trans ?_)
  rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range probFac L]
  exact mul_le_mul_of_nonneg_right (pf_sum.sum_le_tsum (range L) (fun i _ => pf_pos i))
    (by positivity)

theorem rare (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (β : ℕ → ℝ) (hb : ∀ L, 0 ≤ β L) :
    ∀ᵐ ω ∂quenched W, ∀ᶠ L in atTop, window L ω ∉ many t μ (β L) L := by
  let _ := quenched_prob hW
  apply aefin (s := fun L => {ω | window L ω ∈ many t μ (β L) L})
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (∑' n, probFac n))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0] with L hl
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact (field_prob inject_place hW (many t μ (β L) L)).trans
    (many_le hW ht ht' (hb L) μ hl)

end DirtyBH.Optics
