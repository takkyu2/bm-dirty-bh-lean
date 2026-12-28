module

public import DirtyBH.Curvature
public import DirtyBH.Quad

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Charge

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



def varN (H : Mat I) (β : ℝ) :=
  avg H β (fun m => (mass m)^2) - (mean H β)^2

theorem total_eq : total I = ∑ i : I, hop i i := by
  simp only [total,hop,occupied]
  ext m n
  rw [Matrix.sum_apply]
  by_cases h : m = n
  · subst n; simp [mass]
  · simp [diagonal_apply_ne _ h]

theorem charge_heat (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (u : ℝ) :
    total I * heat (ham v μ J) u = heat (ham v μ J) u * total I := by
  open scoped Matrix.Norms.Operator in
    exact ((charge_ham v μ J).smul_right (-u)).exp_right.eq

theorem raw_square (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) (β u : ℝ) :
    (∑ i, ∑ j, rawPair (ham v μ J) β u i i j j) =
    ∑ m, (mass m)^2 * heat (ham v μ J) β m m := by
  have hc (A B : Mat I) : (∑ i : I, ∑ j : I, trace (A * hop i i * B * hop j j)) =
      trace (A * total I * B * total I) := by
    rw [total_eq]
    simp only [Finset.mul_sum,Finset.sum_mul,Matrix.trace_sum]
    rw [sum_comm]
  unfold rawPair
  rw [hc,mul_assoc _ (total I),charge_heat,← mul_assoc,heat_mul,sub_add_cancel]
  simp only [total,trace,diag_apply,mul_diagonal]
  exact sum_congr rfl fun i _ => by ring

theorem trace_N (H : Mat I) (β : ℝ) :
    ∑ i : I, trace (heat H β * hop i i) = ∑ m, mass m * heat H β m m := by
  rw [← Matrix.trace_sum,← Finset.mul_sum,← total_eq]
  simp [total,trace,diag_apply,mul_diagonal,mul_comm]

theorem square_upper (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 ≤ β) :
    let H := ham v μ J
    varN H β ≤ ∑ i, ∑ j, green H β (β/2) i j * green H β (β/2) j i := by
  let H := ham v μ J
  let Z := part H β
  have hp : 0 < Z := part_pos v μ hJ hb
  have h (i j : I) : rawPair H β (β/2) i i j j * Z -
      trace (heat H β * hop i i) * trace (heat H β * hop j j) ≤
      rawG H β (β/2) i j * rawG H β (β/2) j i := by
    have hc := quad_cut v μ hJ (div_nonneg hb (by norm_num)) (half_le_self hb) i i j j
    dsimp only at hc
    rw [sub_half] at hc
    exact (le_abs_self _).trans hc
  have hk := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,trace_N,H,raw_square] at hk
  simp only [varN,avg,mean,green,div_mul_div_comm,← Finset.sum_div,sq]
  have hp' : 0 < part (ham v μ J) β := hp
  simp only [Z,H,sq] at hk
  have he := div_le_div_of_nonneg_right hk (mul_pos hp' hp').le
  rw [sub_div,mul_div_mul_right _ _ hp'.ne'] at he
  exact he


theorem variance_bound (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) (hb : 0 ≤ β) {b : ℝ}
    (h : ∀ i, green (ham v μ J) β (β/2) i i ≤ b) :
    varN (ham v μ J) β ≤ (Fintype.card I:ℝ)^2 * b^2 := by
  let H := ham v μ J
  have hp : 0 < part H β := part_pos v μ hJ hb
  have hh (i j : I) : green H β (β/2) i j ≤ b := by
    have hk := raw_mid (ham_symm v μ hs) β (β/2) (β/2) i j
    rw [add_self_div_two] at hk
    have he (i) : rawG H β (β/2) i i ≤ b * part H β := (div_le_iff₀ hp).mp (h i)
    apply (div_le_iff₀ hp).mpr
    unfold H at *
    linarith [he i,he j]
  have hn (i j : I) : 0 ≤ green H β (β/2) i j :=
    (green_range v μ hJ hs (by positivity) (half_le_self hb) i j).1
  refine (square_upper v μ hJ hb).trans ?_
  refine (sum_le_sum (s := (univ : Finset I)) fun i _ =>
    sum_le_sum (s := (univ : Finset I)) fun j _ =>
      mul_le_mul (hh i j) (hh j i) (hn j i) ((hn i j).trans (hh i j))).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]
  ring

def wt (H : Mat I) (β : ℝ) (m : Conf I) := heat H β m m / part H β

theorem wt_nn (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 ≤ β) (m : Conf I) : 0 ≤ wt (ham v μ J) β m :=
  div_nonneg (heat_nn v μ hJ hb m m) (part_pos v μ hJ hb).le

theorem wt_sum (hp : 0 < part H β) : ∑ m, wt H β m = 1 := by
  unfold wt
  rw [← sum_div]
  exact div_self hp.ne'

theorem avg_wt (H : Mat I) (β : ℝ) (f : Conf I → ℝ) :
    avg H β f = ∑ m, f m * wt H β m := by
  simp only [avg,wt,← mul_div_assoc,← sum_div]

theorem variance_expand (w f : Conf I → ℝ) (hw : ∑ m, w m = 1) :
    (∑ m, ∑ n, (f m - f n)^2 * (w m * w n)) =
      2 * ((∑ m, (f m)^2 * w m) - (∑ m, f m * w m)^2) := by
  have he (m n) : (f m - f n)^2 * (w m * w n) =
      f m ^ 2 * w m * w n + w m * (f n ^ 2 * w n) - 2 * (f m * w m) * (f n * w n) := by ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hw]
  ring

def share (H : Mat I) (β : ℝ) (k : ℤ) :=
  ∑ m, if mass m = k then wt H β m else 0

theorem share_lower (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hb : 0 ≤ β) (k : ℤ) :
    let H := ham v μ J
    share H β k * (1-share H β k) ≤ varN H β := by
  let H := ham v μ J
  let w := wt H β
  let f := fun m : Conf I => if mass m = k then (1:ℝ) else 0
  have hw : ∑ m, w m = 1 := wt_sum (part_pos v μ hJ hb)
  have hn (m) : 0 ≤ w m := wt_nn v μ hJ hb m
  have he (m n) : (f m - f n)^2 ≤ (mass m - mass n)^2 := by
    obtain ⟨i,hi⟩ := mass_int m
    obtain ⟨j,hj⟩ := mass_int n
    unfold f
    rw [hi,hj]
    by_cases e : i = j
    · simp [e]
    have h₁ : (1:ℝ) ≤ |(i:ℝ)-j| := by
      rcases lt_or_gt_of_ne e with h|h
      · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast (by omega : i+1 ≤ j)
        linarith [neg_le_abs ((i:ℝ)-j)]
      · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast (by omega : j+1 ≤ i)
        linarith [le_abs_self ((i:ℝ)-j)]
    exact sq_le_sq.mpr (le_trans (by split_ifs <;> norm_num) h₁)
  have hh := sum_le_sum (s := univ) fun m _ => sum_le_sum (s := univ) fun n _ =>
    mul_le_mul_of_nonneg_right (he m n) (mul_nonneg (hn m) (hn n))
  rw [variance_expand w f hw,variance_expand w mass hw] at hh
  have hf : ∑ m, (f m)^2 * w m = share H β k := by simp [f,w,share]
  have hf' : ∑ m, f m * w m = share H β k := by simp [f,w,share]
  rw [hf,hf'] at hh
  change share H β k * (1-share H β k) ≤ avg H β _ - (avg H β mass)^2
  rw [avg_wt,avg_wt]
  unfold w at hh
  linarith

end DirtyBH.Charge
