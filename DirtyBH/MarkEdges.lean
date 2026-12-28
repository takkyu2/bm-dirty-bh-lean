module

public import DirtyBH.CrossFour

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire

open Function
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {K : Mat I} {a b c u : ℝ} {D : Finset I}


open HC
open scoped Matrix.Norms.Operator

def arc₁ (H K : Mat I) (β u : ℝ) (A B M : Twin I) (s : ℝ) :=
  trace (hot H K (β-u) * A * (hot H K (u-s) * M * hot H K s) * B)

def arc₂ (H K : Mat I) (β u : ℝ) (A B M : Twin I) (s : ℝ) :=
  trace (1 * (hot H K (β-u-s) * M * hot H K s) * (A * hot H K u * B))

theorem arc_ct (H K : Mat I) (β u : ℝ) (A B M : Twin I) :
    Continuous (arc₁ H K β u A B M) ∧ Continuous (arc₂ H K β u A B M) := by
  have hc (w : ℝ) : Continuous fun s => hot H K (w-s) * M * hot H K s :=
    (((hot_cont H K).comp (continuous_const.sub continuous_id)).mul continuous_const).mul
      (hot_cont H K)
  exact ⟨((continuous_const.mul (hc u)).mul continuous_const).matrix_trace,
    ((continuous_const.mul (hc (β-u))).mul continuous_const).matrix_trace⟩

theorem edge_integral (H K : Mat I) (β u : ℝ) (A B M : Twin I) :
    edgeMark H K M β u A B =
    (∫ s in (0:ℝ)..u, arc₁ H K β u A B M s) +
      (∫ s in (0:ℝ)..β-u, arc₂ H K β u A B M s) := by
  have h := mark_eval H K 1 (A * hot H K u * B) M (β-u)
  rw [one_mul,← mul_assoc,← mul_assoc] at h
  rw [edgeMark,mark_eval,h]
  rfl

def tooth (p q : I) := (lower p)ᵀ ⊗ₖ lower q

theorem arc_first (H K : Mat I) (β u s : ℝ) (i j k l p q : I) :
    arc₁ H K β u (first (hop i j)) (dual k l) (tooth p q) s =
      trace (heat H (β-u) * hop i j * heat H (u-s) * (lower p)ᵀ * heat H s * lower l) *
      rawG K β s k q ∧
    arc₂ H K β u (first (hop i j)) (dual k l) (tooth p q) s =
      trace (heat H (β-u-s) * (lower p)ᵀ * heat H s * hop i j * heat H u * lower l) *
      rawG K β (s+u) k q := by
  simp only [arc₁,arc₂,dual,tooth,one_mul,hot,first,← mul_kronecker_mul,mul_one,
    trace_kronecker,rawG,← mul_assoc,heat_mul,show β-u+(u-s) = β-s by ring,
    show β-u-s=β-(s+u) by ring]
  rw [mul_assoc _ (heat K s) (heat K u),heat_mul]
  trivial

theorem arc_other (H K : Mat I) (β u s : ℝ) (i j k l p q : I) :
    arc₁ H K β u (other (hop i j)) (dual k l) (tooth p q) s =
      rawG H β (β-s) p l * three K (β-u) (u-s) s i j q k ∧
    arc₂ H K β u (other (hop i j)) (dual k l) (tooth p q) s =
      rawG H β (β-(s+u)) p l * next3 K (β-u-s) s u i j q k := by
  have h (a : ℝ) :
      trace (heat H (β-a) * (lower p)ᵀ * heat H a * lower l) = rawG H β (β-a) p l := by
    rw [rawG,sub_sub_cancel,mul_assoc _ (heat H a),trace_mul_comm,← mul_assoc]
  simp only [arc₁,arc₂,dual,tooth,one_mul,hot,other,← mul_kronecker_mul,mul_one,
    trace_kronecker,three,next3,← mul_assoc,heat_mul,show β-u+(u-s) = β-s by ring,
    show β-u-s=β-(s+u) by ring,h]
  rw [mul_assoc _ (heat H s) (heat H u),heat_mul,h]
  trivial


theorem split_green (K : Mat I) (β u : ℝ) (k q : I) :
    (∫ s in (0:ℝ)..u, rawG K β s k q) + (∫ s in (0:ℝ)..β-u, rawG K β (s+u) k q) =
      (∫ s in (0:ℝ)..β, rawG K β s k q) := by
  rw [intervalIntegral.integral_comp_add_right (fun s => rawG K β s k q) u,zero_add,
    sub_add_cancel,intervalIntegral.integral_add_adjacent_intervals
      ((raw_cont K β k q).intervalIntegrable _ _) ((raw_cont K β k q).intervalIntegrable _ _)]

theorem edge_first_bound (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) {P : I → I → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hu : 0 ≤ u) (hb : u ≤ β) (i j k l p q : I) :
    let H := ham v μ J
    let K := ham v μ P
    edgeMark H K (tooth p q) β u (first (hop i j)) (dual k l) ≤
      2 * part H β * ∫ s in (0:ℝ)..β, rawG K β s k q := by
  intro H K
  obtain ⟨h₁,h₂⟩ := arc_ct H K β u (first (hop i j)) (dual k l) (tooth p q)
  have hc := raw_cont K β k q
  rw [edge_integral,← split_green K β u,mul_add,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply add_le_add
  · refine intervalIntegral.integral_mono_on hu (h₁.intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _) ?_
    intro s h
    rw [(arc_first H K β u s i j k l p q).1]
    exact mul_le_mul_of_nonneg_right
      (wick_short v μ hJ hs (sub_nonneg.mpr hb) (sub_nonneg.mpr h.2) h.1
        (show β-u+(u-s)+s=β by ring) i j p l).1 (raw_nn v μ hP h.1 (h.2.trans hb) k q)
  · refine intervalIntegral.integral_mono_on (sub_nonneg.mpr hb) (h₂.intervalIntegrable _ _)
      ((continuous_const.mul (hc.comp (continuous_id.add continuous_const))).intervalIntegrable _ _) ?_
    intro s h
    rw [(arc_first H K β u s i j k l p q).2]
    exact mul_le_mul_of_nonneg_right
      (wick_short v μ hJ hs (sub_nonneg.mpr h.2) h.1 hu
        (show β-u-s+s+u=β by ring) i j p l).2
      (raw_nn v μ hP (add_nonneg h.1 hu) (by linarith [h.2]) k q)


theorem edge_other_bound (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (hs : ∀ i j, J i j = J j i) {P : I → I → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hps : ∀ i j, P i j = P j i) (hu : 0 ≤ u) (hb : u ≤ β) (i j k l p q : I) :
    let H := ham v μ J
    let K := ham v μ P
    edgeMark H K (tooth p q) β u (other (hop i j)) (dual k l) ≤
      part H β * ((∫ s in (0:ℝ)..β, rawG K β s k q) +
        (∫ s in (0:ℝ)..β, rawG K β s i q)) := by
  intro H K
  obtain ⟨h₁,h₂⟩ := arc_ct H K β u (other (hop i j)) (dual k l) (tooth p q)
  let f := fun (x : I) s => rawG K β s x q
  have hc (x : I) : Continuous (f x) := raw_cont K β x q
  have h₃ : Continuous (fun s => f k s + f i (s+(β-u))) :=
    (hc k).add ((hc i).comp (continuous_id.add continuous_const))
  have h₄ : Continuous (fun s => f k (s+u) + f i s) :=
    ((hc k).comp (continuous_id.add continuous_const)).add (hc i)
  have hg (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ β) {x y : ℝ} (hxy : x ≤ y) (hy : 0 ≤ y) :
      rawG H β t p l * x ≤ part H β * y :=
    (mul_le_mul_of_nonneg_left hxy (raw_nn v μ hJ ht ht' p l)).trans
      (mul_le_mul_of_nonneg_right (raw_bound (ham_symm v μ hs) ht ht' p l) hy)
  rw [edge_integral]
  refine (add_le_add (intervalIntegral.integral_mono_on hu (h₁.intervalIntegrable _ _)
    ((continuous_const (y := part H β) |>.mul h₃).intervalIntegrable _ _) ?_)
    (intervalIntegral.integral_mono_on (sub_nonneg.mpr hb) (h₂.intervalIntegrable _ _)
      ((continuous_const (y := part H β) |>.mul h₄).intervalIntegrable _ _) ?_)).trans_eq ?_
  · intro s h
    simp only [Pi.mul_apply]
    rw [(arc_other H K β u s i j k l p q).1,add_comm s (β-u)]
    apply hg _ (by linarith [h.2]) (by linarith [h.1])
      (wick_bound v μ hP hps (sub_nonneg.mpr hb) (sub_nonneg.mpr h.2) h.1
        (show β-u+(u-s)+s=β by ring) i j q k).1
    exact add_nonneg (raw_nn v μ hP h.1 (h.2.trans hb) k q)
      (raw_nn v μ hP (by linarith [h.1]) (by linarith [h.2]) i q)
  · intro s h
    rw [(arc_other H K β u s i j k l p q).2]
    apply hg _ (by linarith [h.2]) (by linarith [h.1])
      (wick_bound v μ hP hps (sub_nonneg.mpr h.2) h.1 hu
        (show β-u-s+s+u=β by ring) i j q k).2
    exact add_nonneg (raw_nn v μ hP (by linarith [h.1]) (by linarith [h.2]) k q)
      (raw_nn v μ hP h.1 (by linarith [h.2]) i q)
  · simp only [Pi.mul_apply,intervalIntegral.integral_const_mul]
    have hd (x : I) (w : ℝ) : Continuous (fun s => f x (s+w)) :=
      (hc x).comp (continuous_id.add continuous_const)
    rw [intervalIntegral.integral_add ((hc k).intervalIntegrable _ _)
        ((hd i (β-u)).intervalIntegrable _ _),
      intervalIntegral.integral_add
        ((hd k u).intervalIntegrable _ _)
        ((hc i).intervalIntegrable _ _)]
    have h := split_green K β (β-u) i q
    rw [sub_sub_cancel] at h
    simp only [f]
    rw [← split_green K β u k q,← h]
    ring

def edgeMap (H K : Mat I) (β u : ℝ) (A B : Twin I) : Twin I →ₗ[ℝ] ℝ where
  toFun M := edgeMark H K M β u A B
  map_add' M N := by
    have eq (w : ℝ) : markTime H K (M+N) w = markTime H K M w + markTime H K N w :=
      map_add (markMap H K w) M N
    simp only [edgeMark,eq,mul_add,add_mul,trace_add]
    ring
  map_smul' r M := by
    have eq (w : ℝ) : markTime H K (r • M) w = r • markTime H K M w :=
      map_smul (markMap H K w) r M
    simp [edgeMark,eq,mul_add]

theorem edge_expand (H K : Mat I) (D : Finset I) (J : I → I → ℝ)
    (β u : ℝ) (A B : Twin I) :
    edgeMark H K (mark D J) β u A B = ∑ p, ∑ q, if p ∉ D ∧ q ∈ D then
      J p q * edgeMark H K (tooth p q) β u A B else 0 := by
  change edgeMap H K β u A B (mark D J) = _
  simp only [mark,map_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split
  · rw [map_smul,smul_eq_mul]; rfl
  · exact map_zero _

end DirtyBH.Wire
