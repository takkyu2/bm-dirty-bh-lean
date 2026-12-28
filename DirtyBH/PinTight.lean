module

public import DirtyBH.PinPrice

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.FacePin

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res Mobility
variable {A X Y : Mat I} {v : I → ℝ} {d : I → I → ℕ}
open Optics
variable {n : ℕ} {p : ℝ} {i : I}

def rejected (i : I) (p W t μ β : ℝ) (d : I → I → ℕ) (J : I → I → ℝ) (n : ℕ) :=
  faceFail i p J W t μ β (interval W n) ∪
    ⋃ x, {v | ¬near d J t μ β (len n) (Scale.rate n) v x}

theorem rejected_prob (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 < β) (μ : ℝ) (hn : 41 ≤ n) (hq : Fintype.card I ≤ cap (len (n+1)))
    (hs : eps n ≤ slack W t (Fintype.card I)) (i : I) (p : ℝ) :
    (iid I W).real (rejected i p W t μ β d J n) ≤ eps n := by
  let _ := iid_prob (I := I) hW
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((face_prob g hW ht hb (interval_pos hW n) i p μ).trans (gate_cost hW ht hs hq))
    ((measureReal_iUnion_fintype_le _).trans ?_)).trans (eps_spent n))
  refine (sum_le_sum fun x _ => near_wide hW ht ht' hb.le μ n hn g x).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (fail_pos _).le

/-- One of the two ends has a free small ball. The susceptibility
bound on the whole pinned system is only needed after one step. -/
theorem pinned_tight (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hm : |μ| ≤ 2*W) (hn : 41 ≤ n) (hs : eps n ≤ slack W t (Fintype.card I))
    (hb : 1 ≤ β) (hc : 32 ≤ slack W t (Fintype.card I) * (β*interval W n))
    (hi : ∃ j, J i j = t) (hp : |p| ≤ W)
    (hv : v ∉ rejected i p W t μ β d J n) :
    tight d J t μ β (len (n+1)) (eps n) (lock i p v) := by
  have he := interval_pos hW n
  have hb' : 0 ≤ β := by linarith
  have hf : v ∉ faceFail i p J W t μ β (interval W n) := fun h => hv (Or.inl h)
  obtain ⟨hu,hf⟩ := not_not.mp hf
  have hw := shrink g hW ht hb hm he (interval_le hW _) hi (interval_small hW ht hs)
    hc hp hu hf
  have h (x y : I) (hd : len n ≤ d x y) (hz : i ∉ ball d x (len n)) :
      Scale.cost t (len (n+1)) * susc (ham (lock i p v) μ J) β x y ≤ eps n := by
    have hb₁ : near d J t μ β (len n) (Scale.rate n) v x :=
      not_not.mp fun hx => hv (Or.inr (Set.mem_iUnion.mpr ⟨x,hx⟩))
    have hb₂ : near d J t μ β (len n) (Scale.rate n) (lock i p v) x := by
      dsimp only [near]; rw [lock_out hz]; exact hb₁
    refine (mul_le_mul_of_nonneg_left (step g (len_pos _) ht (rate_pos _).le
      (by positivity : 0 ≤ 8/(interval W n/2)) hb' hb₂ hd
      (fun z _ => response_control _ _ g.nn g.symm hb' (by positivity) hw z y))
      (cost_pos ht (len_pos _)).le).trans (interval_cost hW ht ht' (by omega))
  intro x y hxy
  rw [len_succ] at hxy
  have hl := len_pos n
  by_cases hx : i ∈ ball d x (len n)
  · rw [susc_symm (ham_symm _ _ g.symm) _ x y]
    apply h
    · rw [g.sym]; omega
    · intro hy
      have ht₁ := g.tri x i y
      rw [g.sym i y] at ht₁
      simp only [mem_ball] at hx hy
      omega
  · exact h x y (by omega) hx

theorem success_pinned (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hm : |μ| ≤ 2*W) (hn : 41 ≤ n) (hs : eps n ≤ slack W t (Fintype.card I))
    (hq : Fintype.card I ≤ cap (len (n+1)))
    (hb : 1 ≤ β) (hc : 32 ≤ slack W t (Fintype.card I) * (β*interval W n))
    (hi : ∃ j, J i j = t) (hp : |p| ≤ W) :
    (iid I W).real (lock i p ⁻¹' miss d J t μ β (len (n+1)) (eps n)) ≤ eps n := by
  let _ := iid_prob (I := I) hW
  refine (measureReal_mono ?_).trans (rejected_prob g hW ht ht' (by linarith : 0 < β) μ hn hq hs i p)
  intro v hv
  by_contra hh
  exact hv (pinned_tight g hW ht ht' hm hn hs hb hc hi hp hh)

theorem outside_free (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) (hn : 41 ≤ n) (hq : Fintype.card I ≤ cap (len (n+1))) :
    (iid I W).real (miss d J t μ β (len (n+1)) (eps n)) ≤ eps n := by
  let _ := iid_prob (I := I) hW
  have h : Scale.rate (n+1) ≤ eps n := by
    apply inv_anti₀ (by positivity : (0:ℝ) < 2^(2^n:ℕ))
    apply pow_le_pow_right₀ (by norm_num)
    unfold Scale.A
    rw [pow_succ]
    have := pow_le_pow_left₀ (by decide : 0 ≤ (2:ℕ)) (by decide : 2 ≤ (4:ℕ)) n
    omega
  refine (measureReal_mono ?_).trans
    ((success_wide hW ht ht' hb μ (n+1) (by omega) g hq).trans ?_)
  · exact fun v hv he => hv fun x y hy => (he x y hy).trans h
  · apply inv_anti₀ (by positivity : (0:ℝ) < 2^(2^n:ℕ))
    apply pow_le_pow_right₀ (by norm_num)
    unfold P; rw [pow_succ]; omega

theorem near_locked (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hm : |μ| ≤ 2*W) (hn : 41 ≤ n) (x : I)
    (hi : linked (Scale.sub J (ball d x (len (n+1)))) t)
    (hs : eps n ≤ slack W t (Fintype.card (ball d x (len (n+1)))))
    (hb : 1 ≤ β) (hc : 32 ≤ slack W t (Fintype.card (ball d x (len (n+1)))) *
      (β*interval W n)) (i : I) (hp : |p| ≤ W) :
    (iid I W).real {v | ¬near d J t μ β (len (n+1)) (eps n) (lock i p v) x} ≤ eps n := by
  let D := ball d x (len (n+1))
  let _ := iid_prob (I := I) hW
  let M := miss (Scale.sub d D) (Scale.sub J D) t μ β (len (n+1)) (eps n)
  by_cases hx : i ∈ D
  · refine le_trans (measureReal_mono ?_) ((pre_prob D (lock ⟨i,hx⟩ p ⁻¹' M) hW).trans
      (success_pinned (g.subgraph D) hW ht ht' hm hn hs (size g (len_pos _) x)
        hb hc (hi _) hp))
    intro v hv
    change lock _ _ (draw D v) ∈ M
    rw [← lock_in hx]
    exact hv
  · refine le_trans (measureReal_mono ?_) ((pre_prob D M hW).trans
      (outside_free (g.subgraph D) hW ht ht' (by linarith) μ hn (size g (len_pos _) x)))
    intro v hv
    change draw D v ∈ M
    rw [← lock_out hx p]
    exact hv

end DirtyBH.FacePin
