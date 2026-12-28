module

public import DirtyBH.Contraction

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Mobility

open HC Wire Scale Pressure Optics Neutral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u s : ℝ} {d : I → I → ℕ} {v : I → ℝ}


def edges (x i j : I) := Optics.atom x i + Optics.atom x j

omit [Fintype I] in
theorem edges_nn (x i j : I) : 0 ≤ edges x i j := by
  unfold edges Optics.atom
  split_ifs <;> norm_num

theorem edges_sum (g : Layout d J t) (x : I) :
    (∑ i, ∑ j, J i j * edges x i j) ≤ 8*t := by
  have h : (∑ j, J x j) = ∑ j, J j x := sum_congr rfl fun i _ => g.symm x i
  simp only [edges,mul_add,sum_add_distrib]
  rw [sum_comm (f := fun i j => J i j * Optics.atom x i)]
  simp [Optics.atom]
  linarith [g.weight x]

theorem comm_sum (v : I → ℝ) (μ β u : ℝ) (J : I → I → ℝ) (k l : I) (Y : Mat I) :
    let H := ham v μ J
    let X := hop k l
    paired H β u (H*X-X*H) Y = (v k-v l) * paired H β u X Y -
      ∑ i, ∑ j, J i j * (paired H β u (hop i j * X) Y - paired H β u (X * hop i j) Y) := by
  let H := ham v μ J
  let X := hop k l
  have he : H*X-X*H = (v k-v l) • X -
      ∑ i, ∑ j, J i j • (hop i j * X - X * hop i j) := by
    have hh : diagonal (diagE v μ) = field (fun i => v i-μ) := by
      unfold field; congr 1; funext m; simp [diagE]
    unfold H ham
    rw [hh,Matrix.sub_mul,Matrix.mul_sub,sub_sub_sub_comm]
    have ha := field_hop (fun i => v i-μ) k l
    rw [grad,sub_sub_sub_cancel_right] at ha
    simp only [X,ha,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
      ← sum_sub_distrib,← smul_sub]
  change paired H β u (H*X-X*H) Y = (v k-v l) * paired H β u X Y - _
  rw [he]
  simp only [paired,Matrix.mul_sub,Matrix.sub_mul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,
    smul_mul_assoc,trace_sub,trace_sum,trace_smul,smul_eq_mul,sub_div,Finset.sum_div,mul_div_assoc]
  rfl

omit [Fintype I] in
theorem touch {k l i j : I} (h : i = k ∨ i = l ∨ j = k ∨ j = l) :
    1 ≤ edges k i j + edges l i j := by
  unfold edges Optics.atom
  rcases h with h|h|h|h <;> subst_vars <;> split_ifs <;> norm_num <;> contradiction

def lip (W t : ℝ) := 2*W + 16*t

theorem comm_bound (g : Layout d J t) (hv : ∀ i, |v i| ≤ W) (μ : ℝ)
    (hu : 0 ≤ u) (hb : u ≤ β) (k l : I) {Y : Mat I} (hy : Step Y) :
    let H := ham v μ J
    let X := hop k l
    |paired H β u (H*X-X*H) Y| ≤ lip W t := by
  let H := ham v μ J
  let X := hop k l
  let p (A : Mat I) := paired H β u A Y
  have hp := part_pos v μ g.nn (hu.trans hb)
  have hb' (A : Mat I) (h : Step A) : p A ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pair_nn (heat_nn v μ g.nn (sub_nonneg.mpr hb)) (heat_nn v μ g.nn hu) hp h.1 hy.1,
      step_bound (ham_symm v μ g.symm) (heat_nn v μ g.nn (hu.trans hb)) hp hu hb h hy⟩
  have hx : Step X := step_hop k l
  have hd (i j : I) :
      |p (hop i j * X) - p (X * hop i j)| ≤ edges k i j + edges l i j := by
    by_cases h : i = k ∨ i = l ∨ j = k ∨ j = l
    · have h₁ := hb' _ ((step_hop i j).mul hx)
      have h₂ := hb' _ (hx.mul (step_hop i j))
      exact (abs_le.mpr (by constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2])).trans (touch h)
    push Not at h
    rw [show hop i j * X = X * hop i j from
      (separate h.1 h.2.1 h.2.2.1 h.2.2.2).eq,sub_self,abs_zero]
    exact add_nonneg (edges_nn _ _ _) (edges_nn _ _ _)
  dsimp only
  rw [comm_sum]
  unfold lip
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (hb' X hx).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb' X hx).2).trans
      ((abs_sub _ _).trans ((add_le_add (hv k) (hv l)).trans_eq (two_mul W).symm))
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun i => ∑ j, J i j * (edges k i j + edges l i j)) fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)).trans ?_)
    · rw [abs_mul,abs_of_nonneg (g.nn i j)]
      exact mul_le_mul_of_nonneg_left (hd i j) (g.nn i j)
    · simp only [mul_add,sum_add_distrib]
      exact (add_le_add (edges_sum g k) (edges_sum g l)).trans_eq (by ring)


theorem hop_diff (g : Layout d J t) (hv : ∀ i, |v i| ≤ W) (μ : ℝ)
    (hu : 0 < u) (hb : u ≤ β) (k l : I) {Y : Mat I} (hy : Step Y) :
    let H := ham v μ J
    |paired H β u (hop k l) Y - paired H β 0 (hop k l) Y| ≤ lip W t * u := by
  let H := ham v μ J
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ _ hu
    (paired_ct H (hop k l) Y β).continuousOn (fun x _ => paired_deriv _ _ _ _ x)
  rw [sub_zero,eq_div_iff hu.ne'] at he
  change |paired H β u (hop k l) Y - paired H β 0 (hop k l) Y| ≤ _
  rw [← he,abs_mul,abs_of_pos hu]
  exact mul_le_mul_of_nonneg_right
    (comm_bound g hv μ hs.1.le (hs.2.le.trans hb) k l hy) hu.le

theorem flow_at (H : Mat I) (β u : ℝ) (hs : ∀ i j, J i j = J j i) (x : I) (Y : Mat I) :
    paired H β u (flow J (grad (Optics.atom x))) Y =
      ∑ i, J i x * (paired H β u (hop x i) Y - paired H β u (hop i x) Y) := by
  rw [paired_left]
  simp only [grad,mul_sub,sub_mul,sum_sub_distrib]
  rw [sum_comm (f := fun i j => J i j * Optics.atom x i * paired H β u (hop i j) Y)]
  simp only [Optics.atom,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq',
    mem_univ,↓reduceIte]
  congr 1
  exact sum_congr rfl fun i _ => by rw [hs x i]

end DirtyBH.Mobility
