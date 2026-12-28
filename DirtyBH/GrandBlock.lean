module

public import DirtyBH.Sectors

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}


variable {p : ℝ → Bool}

def rest (p : ℝ → Bool) (r : ℝ) := !(p r)
def neutral (H : Mat I) (β u : ℝ) (x : I) := Optics.link H β u x x x x

theorem share_eq (H : Mat I) (β : ℝ) (k : ℤ) :
    share H β k = Z H β (levelTest k) / part H β := by
  simp only [share,Z_eq,levelTest,wt,decide_eq_true_eq,Finset.sum_div]
  exact sum_congr rfl fun m _ => by split <;> simp

theorem feasible_of_share (h : 0 < share H β k) : feasible I (levelTest k) := by
  by_contra hn
  unfold feasible at hn
  push Not at hn
  rw [share_eq,Z_eq] at h
  simp [hn] at h

theorem rest_part (H : Mat I) (β : ℝ) (p : ℝ → Bool) :
    Z H β p + Z H β (rest p) = part H β := by
  rw [Z_eq,Z_eq,← sum_add_distrib]
  exact sum_congr rfl fun m _ => by cases h : p (mass m) <;> simp [rest,h]

theorem rest_occ (H : Mat I) (β : ℝ) (p : ℝ → Bool) (x : I) :
    occ H β p x + occ H β (rest p) x = trace (heat H β * hop x x) := by
  rw [occ_eq,occ_eq,← sum_add_distrib,hop,occupied]
  exact sum_congr rfl fun m _ => by
    cases h : p (mass m) <;> cases e : m x <;> simp [rest,h,e,mul_diagonal,pop]

theorem rest_corr (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (β u : ℝ) (p : ℝ → Bool) (X : Mat I) :
    let H := ham v μ J
    corr H (restrictOp p X) β u + corr H (restrictOp (rest p) X) β u = corr H X β u := by
  dsimp only
  rw [slice_eq,slice_eq,← sum_add_distrib]
  exact sum_congr rfl fun m _ => by cases h : p (mass m) <;> simp [rest,h]

theorem corr_ceiling (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hb : u ≤ β/2)
    (p : ℝ → Bool) (x : I) :
    corr (ham v μ J) (restrictOp p (hop x x)) β u ≤ Z (ham v μ J) β p := by
  have he : hop x x * hop x x = hop x x := by
    rw [hop,occupied,diagonal_mul_diagonal]
    congr 1; funext m; unfold pop; split <;> simp
  have hh : restrictOp p (hop x x) * restrictOp p (hop x x) = restrictOp p (hop x x) := by
    change proj I p * hop x x * (proj I p * hop x x) = _
    rw [← mul_assoc,mul_assoc (proj I p),proj_hop,← mul_assoc,proj_sq,mul_assoc,he]
    rfl
  refine (corr_mono (ham_symm v μ hs) _ (restricted_trans p x) β hu hb).trans ?_
  rw [corr,sub_zero,heat_zero,mul_one,restricted_trans,mul_assoc,hh]
  exact (occ_le v μ hJ (by linarith : 0 ≤ β) p x).2

theorem neutral_le (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hb : u ≤ β) (x : I) :
    neutral (ham v μ J) β u x ≤ obs (ham v μ J) β u false x := by
  rw [obs_green]
  exact (le_abs_self _).trans (Optics.link_green v μ hJ hs hu hb _ _ _ _)


theorem projection_error (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hb : u ≤ β/2) (x : I)
    (hk : 1-ε ≤ share (ham v μ J) β k) (he : ε ≤ 1/2) :
    neutral (ham v μ J) β u x ≤ tower J β u x v + 3*ε := by
  let H := ham v μ J
  let p := levelTest k
  let X := hop x x
  have hβ : 0 ≤ β := by linarith
  have hp : feasible I p := feasible_of_share (lt_of_lt_of_le (by linarith) hk)
  have hz : 0 < Z H β p := Z_pos v μ hJ hβ hp
  have ht : 0 < part H β := part_pos v μ hJ hβ
  have hf : Z H β p / part H β ≤ 1 := (share_eq H β k).symm.le.trans (share_le v μ hJ hβ k)
  have hf' : 1-ε ≤ Z H β p / part H β := hk.trans (share_eq H β k).le
  have hε : 0 ≤ ε := by linarith
  have hc : corr H X β u / part H β ≤ corr H (restrictOp p X) β u / Z H β p + ε := by
    rw [← rest_corr v μ J β u p X,add_div]
    apply add_le_add
    · exact div_le_div_of_nonneg_left (corr_pos (ham_symm v μ hs) _ _ _) hz
        ((div_le_one ht).mp hf)
    · refine (div_le_div_of_nonneg_right (corr_ceiling v μ hJ hs hu hb _ _) ht.le).trans ?_
      rw [show Z H β (rest p) = part H β - Z H β p from
        eq_sub_of_add_eq' (rest_part _ _ _),sub_div,div_self ht.ne']
      linarith
  have hr : rho H β p x - oneBody H β x x ≤ ε := by
    have hq := (rho_mem v μ hJ hβ hp x).2
    have hn : rho H β p x * (Z H β p / part H β) ≤ oneBody H β x x := by
      rw [oneBody,← rest_occ H β p x,rho,← mul_div_assoc,div_mul_cancel₀ _ hz.ne']
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
        (occ_le v μ hJ hβ (rest p) x).1) ht.le
    have hh := mul_le_mul_of_nonneg_left hf' (rho_mem v μ hJ hβ hp x).1
    change rho H β p x ≤ 1 at hq
    change rho H β p x * _ ≤ rho H β p x * _ at hh
    nlinarith

  have hr' : (rho H β p x)^2 - (oneBody H β x x)^2 ≤ 2*ε := by
    have hh := (mul_le_mul_of_nonneg_left hr (rho_mem v μ hJ hβ hp x).1).trans
      (mul_le_of_le_one_left hε (rho_mem v μ hJ hβ hp x).2)
    nlinarith only [hh,sq_nonneg (rho H β p x - oneBody H β x x)]
  have heq : neutral H β u x = corr H X β u / part H β - oneBody H β x x ^ 2 := by
    unfold neutral Optics.link paired corr X
    rw [show (hop x x)ᵀ = hop x x by simp [hop],sq]
  refine le_trans ?_ (add_le_add_left (tower_dom hJ hs hβ x u v μ hp) (3*ε))
  rw [heq]
  change _ ≤ corr H (restrictOp p X) β u / Z H β p - rho H β p x ^ 2 + 3*ε
  linarith only [hr',hc]

end DirtyBH.Neutral
