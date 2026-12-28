module

public import DirtyBH.Stage

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {d : I → I → ℕ} {v : I → ℝ} {x y z : I} {D : Finset I}
  {l k p a r m l' k' p' a' w : ℕ} {b : ℝ}

/-- A tested set contains the whole inner ball around the current point.
The same test can be used by a cell of possible starting points. -/
structure Patch (d : I → I → ℕ) (l r k : ℕ) (D : Finset I) (x : I) : Prop where
  holds : ball d x l ⊆ D
  small : D ⊆ ball d x r
  size : D.card ≤ 2^k

theorem patch_border (g : Layout d J t) (hl : 0 < l)
    (hp : Patch d l r k D x)
    (h : draw D v ∉ lacks (sub d D) (sub J D) t μ β l k a) (hb : 0 ≤ β)
    {i j : I} (hi : i ∉ D) (hj : j ∈ D) (he : J i j ≠ 0) :
    d x i ≤ r ∧ toll t k * susc (ham v μ (restrictJ D J)) β x j ≤ dyad a := by
  have hd := g.tri x j i
  have hu := g.edge j i (by rwa [g.symm])
  have hx := hp.holds (inside g hl x)
  have hi' : l ≤ d x i := le_of_not_gt (fun hh => hi (hp.holds (mem_ball.mpr hh)))
  have hj' := mem_ball.mp (hp.small hj)
  refine ⟨by omega,?_⟩
  have hD : ∀ z, z ∈ D ↔ z ∈ Set.range (Subtype.val : D → I) :=
    fun z => ⟨fun hz => ⟨⟨z,hz⟩,rfl⟩,by rintro ⟨u,rfl⟩; exact u.2⟩
  let p : D := ⟨x,hx⟩
  let q : D := ⟨j,hj⟩
  have hpq : l ≤ sub d D p q + 1 := by change l ≤ d x j + 1; omega
  have heq := (Block.embedding v μ J Subtype.val_injective hD hb p q).2
  exact (congrArg (toll t k * ·) heq).le.trans
    (le_of_not_gt fun he => h ⟨p,q,hpq,he⟩)

theorem patch_step (g : Layout d J t) (hl : 0 < l) (ht : 0 < t)
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (hp : Patch d l r k D x)
    (h : draw D v ∉ lacks (sub d D) (sub J D) t μ β l k a)
    (hy : r ≤ d x y) (hB : ∀ z, d x z ≤ r → susc (ham v μ J) β z y ≤ b) :
    susc (ham v μ J) β x y ≤ dyad a * b := by
  have hey : y ∉ D := fun e => hy.not_gt (mem_ball.mp (hp.small e))
  have hh := integrated_cut v μ g.nn D x y (hp.holds (inside g hl x)) hβ
  simp only [hey,↓reduceIte,sub_zero] at hh
  refine ((le_abs_self _).trans hh).trans ?_
  let c := dyad a / toll t k * b
  have hk := toll_pos ht k
  have h0 : 0 ≤ c := mul_nonneg (div_nonneg (dpos _).le hk.le) hb
  rw [sum_comm]
  refine le_trans (b := ∑ j, if j ∈ D then (4*t)*c else 0) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ D
    · rw [ite_eq_left hj]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (g.weight j) h0)
      rw [Finset.sum_mul]
      refine sum_le_sum fun i _ => ?_
      split
      · next hh =>
        by_cases he : J i j = 0
        · simp [he]
        obtain ⟨hd,hv⟩ := patch_border g hl hp h hβ hh.1 hj he
        exact mul_le_mul_of_nonneg_left (mul_le_mul ((le_div_iff₀' hk).mpr hv)
          (hB _ hd) (susc_nonneg v μ g.nn hβ i y)
          (div_nonneg (dpos _).le hk.le)) (g.nn _ _)
      · exact mul_nonneg (g.nn _ _) h0
    · simp [hj]
  · rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (show (D.card:ℝ) ≤ 2^k by exact_mod_cast hp.size) (mul_nonneg (by positivity) h0))
      (le_of_eq ?_)
    unfold c
    rw [← mul_assoc,mul_comm ((2:ℝ)^k),← mul_assoc]
    exact congrArg (· * b) (mul_div_cancel₀ _ hk.ne')

end DirtyBH.Barrier
