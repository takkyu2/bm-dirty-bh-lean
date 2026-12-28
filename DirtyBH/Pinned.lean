module

public import DirtyBH.Atom

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}


variable {d : I → I → ℕ} {p : ℝ}

omit [Fintype I] in
theorem lock_in {D : Finset I} {i : I} (hi : i ∈ D) (p : ℝ) (v : I → ℝ) :
    draw D (lock i p v) = lock ⟨i,hi⟩ p (draw D v) := by
  funext j
  by_cases h : j.val = i
  · have hj : j = ⟨i,hi⟩ := Subtype.ext h
    subst j; simp [draw,lock]
  · have hj : j ≠ ⟨i,hi⟩ := fun e => h (congrArg Subtype.val e)
    simp [draw,lock,h,hj]

omit [Fintype I] in
theorem lock_out {D : Finset I} {i : I} (hi : i ∉ D) (p : ℝ) (v : I → ℝ) :
    draw D (lock i p v) = draw D v := by
  funext j
  have hj : j.val ≠ i := fun h => hi (h ▸ j.2)
  simp [draw,lock,hj]

theorem quarter_width (hW : 0 < W) (n : ℕ) : width W n ≤ W/4 := by
  unfold width
  apply div_le_div_of_nonneg_left hW.le (by norm_num)
  exact (show (4:ℝ) ≤ 2^2 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) (by unfold T; omega))

theorem half_step_cost (hW : 0 < W) (ht : t ≤ W/2^64) (n : ℕ) :
    cost t (16 * len n) * ((rate n)^8 * (8/(width W (n+1)/2))) ≤ rate (n+1) := by
  have he : 4 + 8*(n+1) + 3 + T (n+1) + A (n+1) + 1 ≤ 64 + A n * 8 := by
    unfold A T P
    simp only [pow_succ]
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ,pow_succ]; omega
  have hk : 0 < A n * 8 := by unfold A; positivity
  have hi := decay_cost hW ht (n := n+1) (k := A n * 8 - 1) (by omega)
  rw [← len_succ, rate,inv_pow,← pow_mul]
  refine le_trans (le_of_eq ?_) hi
  rw [show (2:ℝ)^(A n * 8-1) = (2:ℝ)^(A n * 8)/2 by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),← pow_succ,Nat.sub_add_cancel hk]]
  rw [inv_div,div_div_eq_mul_div]
  ring

theorem pin_prob (g : Layout d J t) (hW : 0 < W)
    (ht : t ≤ W/2^64) (hb : 0 < β) (hc : 32 ≤ β * W) (hm : |μ| ≤ W/2)
    {i : I} (hi : J i i = 0) (hp : p = W ∨ p = -W)
    {n : ℕ} (hz : Fintype.card I ≤ cap (len n))
    {e : ℝ} (he : 0 < e) (hw : e ≤ 1) :
    (iid I W).real (lock i p ⁻¹' {v | ∃ x y, 8/(width W n * e) < susc (ham v μ J) β x y}) ≤
      fail n * e := by
  have hη := width_pos hW n
  refine (pin_tail g hW ht hb hc hm (mul_pos hη he)
    ((mul_le_of_le_one_right hη.le hw).trans (quarter_width hW n)) hi hp).trans ?_
  have hq : (Fintype.card I:ℝ)^2 ≤ (cap (len n):ℝ)^2 := by gcongr
  have h := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)) (div_nonneg hη.le hW.le)).trans
    (tail_cost hW n)
  rw [mul_div_right_comm (width W n)]
  linarith [mul_le_mul_of_nonneg_right h he.le]

set_option maxHeartbeats 500000 in
theorem pin_success (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64) (hb : 0 < β)
    (hc : 32 ≤ β * W) (hm : |μ| ≤ W/2) (hp : p = W ∨ p = -W)
    (n : ℕ) (g : Layout d J t) (hz : Fintype.card I ≤ cap (len n))
    {i : I} (hi : J i i = 0) :
    (iid I W).real (lock i p ⁻¹' miss d J t μ β (len n) (rate n)) ≤ fail n := by
  induction n generalizing I with
  | zero =>
    let _ := iid_prob (I := I) hW
    have hh := pin_prob g hW ht' hb hc hm hi hp hz zero_lt_one le_rfl
    simp only [mul_one] at hh
    refine (measureReal_mono ?_).trans hh
    intro v h
    by_contra hx
    apply h
    intro x y _
    exact (mul_le_mul_of_nonneg_left (le_of_not_gt (fun hxy => hx ⟨x,y,hxy⟩))
      (cost_pos ht (len_pos 0)).le).trans (start_cost hW ht')
  | succ n ih =>
    let _ := iid_prob (I := I) hW
    let D := fun x => ball d x (len n)
    have hh (x : I) : ∃ A : Set (D x → ℝ), (iid (D x) W).real A ≤ fail n ∧
        ∀ v, ¬near d J t μ β (len n) (rate n) (lock i p v) x → draw (D x) v ∈ A := by
      let M := miss (sub d (D x)) (sub J (D x)) t μ β (len n) (rate n)
      by_cases hx : i ∈ D x
      · refine ⟨lock (I := D x) ⟨i,hx⟩ p ⁻¹' M,
          ih (g.subgraph (D x)) (size g (len_pos n) x) (i := ⟨i,hx⟩) hi,?_⟩
        intro v hv
        rw [Set.mem_preimage,← lock_in hx]; exact hv
      · refine ⟨M,success hW ht ht' hb.le μ n (g.subgraph (D x)) (size g (len_pos n) x),?_⟩
        intro v hv
        rw [← lock_out hx p]; exact hv
    choose A hA he using hh
    have hp' : (iid I W).real (double D A) ≤ fail (n+1) / 2 := by
      refine (double_prob D A hW (fail_pos n).le hA).trans (le_trans ?_ (fail_cost n))
      gcongr
    let B := lock i p ⁻¹' {v | ∃ x y, 8/(width W (n+1)/2) < susc (ham v μ J) β x y}
    have hl : (iid I W).real B ≤ fail (n+1) / 2 := by
      simpa only [B,mul_one_div] using pin_prob g hW ht' hb hc hm hi hp hz
        (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    refine (measureReal_mono ?_).trans ((measureReal_union_le B (double D A)).trans
      ((add_le_add hl hp').trans_eq (add_halves _)))
    intro v h
    by_contra hx
    have hn : lock i p v ∉ pairMiss d J t μ β (len n) (rate n) := by
      rintro ⟨x,y,hxy,ha,hb'⟩
      exact hx (.inr ⟨x,y,hxy,he x v ha,he y v hb'⟩)
    have hs (x y : I) : susc (ham (lock i p v) μ J) β x y ≤ 8/(width W (n+1)/2) :=
      le_of_not_gt fun hh => hx (Or.inl ⟨x,y,hh⟩)
    apply h
    rw [len_succ]
    exact upgrade g (len_pos n) ht (rate_pos n).le (by have := width_pos hW (n+1); positivity)
      hb.le hn hs (half_step_cost hW ht' n)

end DirtyBH.Pressure
