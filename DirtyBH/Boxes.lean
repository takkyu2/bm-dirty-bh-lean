module

public import DirtyBH.Launch
public import DirtyBH.Constants

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Scale

open HC Wire ProbabilityTheory
variable {I : Type} [Fintype I] [DecidableEq I]
  {d : I → I → ℕ} {J : I → I → ℝ} {t W μ β a b : ℝ} {l : ℕ}

def large (W μ β : ℝ) (J : I → I → ℝ) (n : ℕ) :=
  {v | ∃ x y, 8/width W n < susc (ham v μ J) β x y}

theorem large_prob (g : Layout d J t) (hW : 0 < W) (hb : 0 ≤ β) (μ : ℝ)
    {n : ℕ} (hi : Fintype.card I ≤ cap (len n)) :
    (iid I W).real (large W μ β J n) ≤ fail n / 2 := by
  refine (control_prob μ g.nn g.symm hb hW (width_pos hW n) (width_le hW n)).trans ?_
  refine le_trans ?_ (tail_cost hW n)
  gcongr
  exact div_nonneg (width_pos hW n).le hW.le

theorem small_of_not_large {v : I → ℝ} {n : ℕ} (h : v ∉ large W μ β J n) (x y : I) :
    susc (ham v μ J) β x y ≤ 8/width W n :=
  le_of_not_gt fun hh => h ⟨x,y,hh⟩

theorem success (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) (g : Layout d J t)
    (hi : Fintype.card I ≤ cap (len n)) :
    (iid I W).real (miss d J t μ β (len n) (rate n)) ≤ fail n := by
  induction n generalizing I with
  | zero =>
    let _ := iid_prob (I := I) hW
    refine le_trans ?_ ((large_prob g hW hb μ hi).trans (half_le_self (fail_pos _).le))
    refine measureReal_mono ?_
    intro v h
    by_contra hx
    exact h fun x y _ => (mul_le_mul_of_nonneg_left
      (small_of_not_large hx x y) (cost_pos ht (len_pos 0)).le).trans (start_cost hW ht')
  | succ n ih =>
    let _ := iid_prob (I := I) hW
    have hp : (iid I W).real (pairMiss d J t μ β (len n) (rate n)) ≤ fail (n+1) / 2 := by
      refine (double_prob (α := I) _ _ hW (fail_pos n).le (fun x =>
        ih (g.subgraph (ball d x (len n))) (size g (len_pos n) x))).trans ?_
      refine le_trans ?_ (fail_cost n)
      gcongr
    have sub : miss d J t μ β (len (n+1)) (rate (n+1)) ⊆
        large W μ β J (n+1) ∪ pairMiss d J t μ β (len n) (rate n) := by
      intro v h
      by_contra hx
      have hm : v ∉ large W μ β J (n+1) := fun hh => hx (.inl hh)
      have hp' : v ∉ pairMiss d J t μ β (len n) (rate n) := fun hh => hx (.inr hh)
      apply h
      rw [len_succ]
      exact upgrade g (len_pos n) ht (rate_pos n).le (div_nonneg (by norm_num)
        (width_pos hW _).le) hb hp' (small_of_not_large hm)
        (by rw [← len_succ]; exact step_cost hW ht' n)
    exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      ((add_le_add (large_prob g hW hb μ hi) hp).trans_eq (add_halves _)))

theorem near_prob (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) (g : Layout d J t) (x : I) :
    (iid I W).real {v | ¬near d J t μ β (len n) (rate n) v x} ≤ fail n := by
  let D := ball d x (len n)
  exact (pre_prob D _ hW).trans (success hW ht ht' hb μ n
    (g.subgraph D) (size g (len_pos n) x))

theorem success_wide (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) (hn : 41 ≤ n) (g : Layout d J t)
    (hi : Fintype.card I ≤ cap (len n)) :
    (iid I W).real (miss d J t μ β (len n) (rate n)) ≤ fail n := by
  induction n,hn using Nat.le_induction generalizing I with
  | base => exact Barrier.launch hW ht ht' hb μ g hi
  | succ n hn ih =>
    let _ := iid_prob (I := I) hW
    have hp : (iid I W).real (pairMiss d J t μ β (len n) (rate n)) ≤ fail (n+1) / 2 := by
      refine (double_prob (α := I) _ _ hW (fail_pos n).le (fun x =>
        ih (g.subgraph (ball d x (len n))) (size g (len_pos n) x))).trans ?_
      refine le_trans ?_ (fail_cost n)
      gcongr
    have sub : miss d J t μ β (len (n+1)) (rate (n+1)) ⊆
        large W μ β J (n+1) ∪ pairMiss d J t μ β (len n) (rate n) := by
      intro v h
      by_contra hx
      have hm : v ∉ large W μ β J (n+1) := fun hh => hx (.inl hh)
      have hp' : v ∉ pairMiss d J t μ β (len n) (rate n) := fun hh => hx (.inr hh)
      apply h
      rw [len_succ]
      exact upgrade g (len_pos n) ht (rate_pos n).le (div_nonneg (by norm_num)
        (width_pos hW _).le) hb hp' (small_of_not_large hm)
        (by rw [← len_succ]; exact Barrier.wide_cost hW ht' n hn)
    exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      ((add_le_add (large_prob g hW hb μ hi) hp).trans_eq (add_halves _)))

theorem near_wide (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) (hn : 41 ≤ n) (g : Layout d J t) (x : I) :
    (iid I W).real {v | ¬near d J t μ β (len n) (rate n) v x} ≤ fail n := by
  let D := ball d x (len n)
  exact (pre_prob D _ hW).trans (success_wide hW ht ht' hb μ n hn
    (g.subgraph D) (size g (len_pos n) x))

theorem outside (g : Layout d J t) (ht : 0 < t) {v : I → ℝ} {x y : I} (n : ℕ)
    (hv : near d J t μ β (len n) (rate n) v x) (hd : len n ≤ d x y)
    {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) :
    green (ham v μ J) β u x y ≤ rate n := by
  have h := step_time g (len_pos n) ht (rate_pos n).le hu hb hv y
  have h' : y ∉ ball d x (len n) := fun hy => hd.not_gt (mem_ball.mp hy)
  simpa only [h',↓reduceIte,sub_zero] using (le_abs_self _).trans h

theorem long_probability (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) (g : Layout d J t) (x : I) :
    (iid I W).real {v | ∃ y u, len n ≤ d x y ∧ u ∈ Set.Icc 0 β ∧
      rate n < green (ham v μ J) β u x y} ≤ fail n := by
  let _ := iid_prob (I := I) hW
  refine (measureReal_mono ?_).trans (near_prob hW ht ht' hb μ n g x)
  rintro v ⟨y,u,hd,hu,hg⟩ h
  exact hg.not_ge (outside g ht n h hd hu.1 hu.2)

theorem long_wide (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) (hn : 41 ≤ n) (g : Layout d J t) (x : I) :
    (iid I W).real {v | ∃ y u, len n ≤ d x y ∧ u ∈ Set.Icc 0 β ∧
      rate n < green (ham v μ J) β u x y} ≤ fail n := by
  let _ := iid_prob (I := I) hW
  refine (measureReal_mono ?_).trans (near_wide hW ht ht' hb μ n hn g x)
  rintro v ⟨y,u,hd,hu,hg⟩ h
  exact hg.not_ge (outside g ht n h hd hu.1 hu.2)

end DirtyBH.Scale
