module

public import DirtyBH.Frequencies

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


variable {v : Torus L → ℝ} {u : ℝ}

def weighted (H : Mat (Torus L)) (β u : ℝ) (k j : Torus L) :=
  ((radius k j:ℝ)+1)^2 * green H β u k j

def shellCap : ℝ := 2^840

theorem shellCap_pos : 0 < shellCap := by unfold shellCap; positivity

theorem cost_step (n : ℕ) :
    (cap (len (n+1)):ℝ) * (len (n+1):ℝ)^2 * (3 * shareTol n) ≤
      shellCap * (1/2:ℝ)^n := by
  have he : (len (n+1):ℝ)^2 = 2^(8*(n+1)) := by
    rw [len,Nat.cast_pow,← pow_mul,Nat.mul_comm (n+1),pow_mul,pow_mul]
    norm_num
  rw [he,cap_len,shellCap,shareTol,← mul_assoc,← pow_add,div_pow,one_pow,
    ← div_eq_mul_inv,mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ 2^(2+8*(n+1)+8*(n+1)) * (2^2:ℝ) * 2^n := by
      gcongr
      norm_num
    _ ≤ _ := by
      simp only [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem shell_weight (ht : 0 < t) (hu : 0 ≤ u) (hb : u ≤ β)
    (hv : v ∉ many t μ β L) (n : ℕ) (hn : n < L) :
    let H := periodic t μ v
    (∑ k, ∑ j ∈ ball radius k (len (n+1)) \ ball radius k (len n),
      weighted H β u k j) ≤ shellCap * (1/2:ℝ)^n * (L:ℝ)^2 := by
  intro H
  let R := (len (n+1):ℝ)
  let D := fun k : Torus L => ball radius k (len (n+1)) \ ball radius k (len n)
  let bad := fun k : Torus L => (wrong t μ β n k).indicator (fun _ => (1:ℝ)) v
  have h0 (k) : 0 ≤ bad k := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hc (k) : ((D k).card:ℝ) ≤ cap (len (n+1)) :=
    Nat.cast_le.mpr ((card_le_card sdiff_subset).trans (torus_size _ _))
  have h (k j : Torus L) (hj : j ∈ D k) :
      weighted H β u k j ≤ R^2 * (shareTol n + bad k) := by
    have g := torus (L := L) ht.le
    have hr : (radius k j:ℝ) + 1 ≤ R := by
      unfold R
      exact_mod_cast (Nat.succ_le_of_lt (mem_ball.mp (mem_sdiff.mp hj).1))
    have hj' := green_range v μ g.nn g.symm hu hb k j
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) hr _) ?_ hj'.1 (sq_nonneg _)
    by_cases he : near radius (bond t) t μ β (len n) (rate n) v k
    · have hd : len n ≤ radius k j := le_of_not_gt fun hh => (mem_sdiff.mp hj).2 (mem_ball.mpr hh)
      exact (outside g ht n he hd hu hb).trans ((rate_st n).trans (le_add_of_nonneg_right (h0 k)))
    · have he' : v ∈ wrong t μ β n k := he
      simp only [bad,Set.indicator_of_mem he']
      exact hj'.2.trans (le_add_of_nonneg_left (st_pos _).le)
  have hs : (∑ k, bad k) ≤ 2 * shareTol n * (L:ℝ)^2 := by
    by_contra! he
    exact hv (Set.mem_iUnion.mpr ⟨⟨n,hn⟩,he⟩)
  have ht' : (∑ k, (shareTol n + bad k)) ≤ 3 * shareTol n * (L:ℝ)^2 := by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    simp only [Torus,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    linarith
  refine le_trans (b := ∑ k, (cap (len (n+1)):ℝ) * R^2 * (shareTol n + bad k)) ?_ ?_
  · refine sum_le_sum fun k _ => (sum_le_sum (h k)).trans ?_
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc k) (sq_nonneg R))
      (add_nonneg (st_pos _).le (h0 k))
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ht' (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cost_step n) (sq_nonneg _)


theorem weight_total (ht : 0 < t) (hu : 0 ≤ u) (hb : u ≤ β)
    (hv : v ∉ many t μ β L) :
    let H := periodic t μ v
    (∑ k, ∑ j, weighted H β u k j) ≤ (4 + 2*shellCap) * (L:ℝ)^2 := by
  intro H
  have h (n : ℕ) (hn : n ≤ L) :
      (∑ k, ∑ j ∈ ball radius k (len n), weighted H β u k j) ≤
        (4 + 2*shellCap * (1-(1/2:ℝ)^n)) * (L:ℝ)^2 := by
    induction n with
    | zero =>
      norm_num
      have hrow (k : Torus L) : (∑ j ∈ ball radius k (len 0), weighted H β u k j) ≤ 4 := by
        have h (j : Torus L) (hj : j ∈ ball radius k (len 0)) : weighted H β u k j ≤ 1 := by
          have hr : radius k j = 0 := Nat.lt_one_iff.mp (mem_ball.mp hj)
          simp only [weighted,hr,Nat.cast_zero,zero_add,one_pow,one_mul]
          exact (green_range v μ (torus ht.le).nn (torus ht.le).symm hu hb _ _).2
        refine (sum_le_sum h).trans ?_
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (show (ball radius k (len 0)).card ≤ 4 from torus_size k _)
      refine (sum_le_sum fun k _ => hrow k).trans_eq ?_
      simp [Torus,sq]; ring
    | succ n ih =>
      have hs (k : Torus L) : ball radius k (len n) ⊆ ball radius k (len (n+1)) := by
        intro y hy
        exact mem_ball.mpr ((mem_ball.mp hy).trans_le (by rw [len_succ]; omega))
      have he (k : Torus L) := sum_sdiff (f := weighted H β u k) (hs k)
      simp_rw [← he,sum_add_distrib]
      refine (add_le_add (shell_weight ht hu hb hv n hn) (ih (by omega))).trans_eq ?_
      rw [pow_succ]
      ring
  have hz (k : Torus L) : ball radius k (len L) = univ := by
    apply eq_univ_iff_forall.mpr
    intro j
    rw [mem_ball]
    have hl : L < len L := Nat.lt_pow_self (by decide : 1 < 16)
    dsimp only [radius,circ]
    omega
  have ht' := h L le_rfl
  simp_rw [hz] at ht'
  refine ht'.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hp : 0 ≤ (1/2:ℝ)^L := by positivity
  linarith [mul_nonneg shellCap_pos.le hp]

end DirtyBH.Optics
