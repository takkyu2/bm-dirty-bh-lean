module

public import DirtyBH.Anneal
public import DirtyBH.States

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Scale

open HC Wire ProbabilityTheory

variable {I : Type} [Fintype I] {W : ℝ}

theorem quenched_prob (hW : 0 < W) : IsProbabilityMeasure (quenched W) := by
  let _ : IsProbabilityMeasure (law W) := flat_prob hW
  unfold quenched
  infer_instance

theorem field_law {g : I → Site} (hg : Function.Injective g)
    (hW : 0 < W) : MeasurePreserving (fun v => v ∘ g) (quenched W) (iid I W) := by
  let _ : IsProbabilityMeasure (law W) := flat_prob hW
  let _ := quenched_prob hW
  have he : iIndepFun (fun i (v : Site → ℝ) => v i) (quenched W) :=
    iIndepFun_infinitePi (P := fun _ : Site => law W) (X := fun _ => id) fun _ => measurable_id
  have hm (b : I) : Measurable fun v : Site → ℝ => v (g b) := measurable_pi_apply _
  refine ⟨Measurable.of_eval hm, ?_⟩
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun b => (hm b).aemeasurable)).mp (he.precomp hg)
  exact h.trans (congrArg Measure.pi (funext fun b =>
    Measure.infinitePi_map_eval (fun _ : Site => law W) (g b)))

theorem field_prob {g : I → Site} (hg : Function.Injective g) (hW : 0 < W)
    (E : Set (I → ℝ)) :
    (quenched W).real {ω | ω ∘ g ∈ E} ≤ (iid I W).real E := by
  let _ := quenched_prob hW
  refine (measureReal_mono (show {ω | ω ∘ g ∈ E} ⊆
    (fun ω => ω ∘ g) ⁻¹' toMeasurable (iid I W) E
    from Set.preimage_mono (subset_toMeasurable _ _))).trans_eq ?_
  rw [(field_law hg hW).measureReal_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
    measureReal_def,measure_toMeasurable,measureReal_def]

theorem inject_place {L : ℕ} : Function.Injective (place (L := L)) := by
  intro x y h
  exact Prod.ext (Fin.ext (Nat.cast_injective (congrArg Prod.fst h) : x.1.val = y.1.val))
    (Fin.ext (Nat.cast_injective (congrArg Prod.snd h) : x.2.val = y.2.val))

theorem aefin {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s : ℕ → Set Ω} (h : Summable fun n => P.real (s n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ s n := by
  apply ae_eventually_notMem
  have he : ENNReal.ofReal (∑' n, P.real (s n)) = ∑' n, P (s n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) h]
    exact tsum_congr (fun n => ENNReal.ofReal_toReal (measure_ne_top _ _))
  rw [← he]
  exact ENNReal.ofReal_ne_top

def level (L : ℕ) := Nat.log 256 L

theorem level_len {L : ℕ} (hl : 0 < L) : len (level L)^2 ≤ L := by
  rw [len,← pow_mul,Nat.mul_comm,pow_mul]
  exact Nat.pow_log_le_self 256 hl.ne'

theorem level_lt (L : ℕ) : (L:ℝ) < 2^(8*(level L+1)) := by
  rw [pow_mul]
  exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 256) L

theorem level_rate {L : ℕ} (hl : 0 < L) : rate (level L) ≤ (L:ℝ)⁻¹ := by
  have h (n : ℕ) : 8*(n+1) ≤ A n := by
    unfold A
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; omega
  rw [rate,← one_div,← one_div (L:ℝ)]
  exact one_div_le_one_div_of_le (by positivity)
    ((level_lt L).le.trans (pow_le_pow_right₀ (by norm_num) (h _)))

theorem level_fail {L : ℕ} (hl : 256^8 ≤ L) : (L:ℝ)^2 * fail (level L) ≤ 1/(L:ℝ)^2 := by
  have h (n : ℕ) (hn : 8 ≤ n) : 8*(n+1)*4 ≤ P n := by
    unfold P
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have hp : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0 < L)
  rw [fail,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← pow_add]
  refine le_trans (pow_le_pow_left₀ hp.le (level_lt L).le _) ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (h _ (Nat.le_log_of_pow_le (by norm_num) hl))

theorem chance_sum : Summable (fun L : ℕ => (L:ℝ)^2 * fail (level L)) := by
  apply Summable.of_norm_bounded_eventually
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (256^8)] with L hL
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (fail_pos _).le)]
  exact level_fail hL

variable {t : ℝ}

theorem typical (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (β : ℕ → ℝ) (hb : ∀ L, 0 ≤ β L) :
    ∀ᵐ ω ∂quenched W, ∀ᶠ L in atTop, ∀ x : Torus L,
      near radius (bond t) t μ (β L) (len (level L)) (rate (level L)) (window L ω) x := by
  let _ := quenched_prob hW
  let E := fun (L : ℕ) (x : Torus L) => {ω | ¬near radius (bond t) t μ (β L)
    (len (level L)) (rate (level L)) (window L ω) x}
  have h (L : ℕ) (hL : 256^41 ≤ L) (x : Torus L) : (quenched W).real (E L x) ≤ fail (level L) :=
    (field_prob inject_place hW _).trans
      (near_wide hW ht ht' (hb L) μ (level L) (Nat.le_log_of_pow_le (by decide) hL) (torus ht.le) x)
  have hs : Summable fun L => (quenched W).real (⋃ x, E L x) := by
    apply Summable.of_norm_bounded_eventually chance_sum
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (256^41)] with L hL
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (sum_le_sum (fun x _ => h L hL x)).trans_eq ?_
    simp [Torus,sq]
  filter_upwards [aefin hs] with ω hω
  filter_upwards [hω] with L hL
  exact fun x => not_not.mp (fun h => hL (Set.mem_iUnion.mpr ⟨x,h⟩))

end DirtyBH.Scale
