module

public import DirtyBH.DipoleLine

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {d : I → I → ℕ} {a b u : ℝ} {v : I → ℝ} {x y : I} {l : ℕ}

theorem conv_bound (g : Layout d J t) (D : Finset I)
    (hu : 0 ≤ u) (hb : u ≤ β) (x y i j : I)
    (h : ∀ s, 0 ≤ s → s ≤ β → green (ham v μ J) β s i y ≤ b) :
    convolution β (fun s => green (ham v μ (restrictJ D J)) β s x j)
      (fun s => green (ham v μ J) β s i y) u ≤ susc (ham v μ (restrictJ D J)) β x j * b := by
  let F := fun s => green (ham v μ (restrictJ D J)) β s x j
  let G := fun s => green (ham v μ J) β s i y
  have hf : Continuous F := green_cont _ _ _ _
  have hg : Continuous G := green_cont _ _ _ _
  rw [wrap_eq hf hg hu hb,susc,← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on (hu.trans hb) (wrap_left hf hg u _ _ _)
    ((hf.mul continuous_const).intervalIntegrable _ _) ?_
  intro s hs
  have hp : 0 ≤ F s := (green_range v μ (nonneg_restrict D g.nn) (symm_restrict D g.symm)
    hs.1 hs.2 x j).1
  unfold wrap
  split <;> apply mul_le_mul_of_nonneg_left _ hp <;> apply h <;> linarith [hs.1,hs.2]

theorem green_jump (g : Layout d J t) (hl : 0 < l) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hβ : u ≤ β) {o : I}
    (hx : d o x < l) (hy : l ≤ d o y)
    (h : ∀ j, j ∈ ball d o l → l ≤ d o j + 1 →
      cost t l * susc (ham v μ (restrictJ (ball d o l) J)) β x j ≤ a)
    (hB : ∀ i, d o i = l → ∀ s, 0 ≤ s → s ≤ β → green (ham v μ J) β s i y ≤ b) :
    green (ham v μ J) β u x y ≤ a*b := by
  have hh := normalized_cut v μ g.nn (ball d o l) x y (mem_ball.mpr hx) hu hβ
  have hn : y ∉ ball d o l := fun e => hy.not_gt (mem_ball.mp e)
  simp only [hn,↓reduceIte,sub_zero] at hh
  refine ((le_abs_self _).trans hh).trans (cross_sum g hl ht ha hb _ ?_)
  intro i j hi hj he
  have he' := g.edge i j he
  have he'' := g.edge j i (by rwa [g.symm])
  have h₁ := g.tri o i j
  have h₂ := g.tri o j i
  have hm := mem_ball.mp hj
  rw [mem_ball] at hi
  have hb' := (le_div_iff₀' (cost_pos ht hl)).mpr (h j hj (by omega))
  exact (conv_bound g _ hu hβ _ _ _ _ (hB i (by omega))).trans
    (mul_le_mul_of_nonneg_right hb' hb)

theorem green_step (g : Layout d J t) (hl : 0 < l) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hβ : u ≤ β)
    (h : near d J t μ β l a v x) (hy : l ≤ d x y)
    (hB : ∀ i, d x i = l → ∀ s, 0 ≤ s → s ≤ β → green (ham v μ J) β s i y ≤ b) :
    green (ham v μ J) β u x y ≤ a*b := by
  apply green_jump g hl ht ha hb hu hβ (by simpa [g.self] using hl) hy _ hB
  intro j hj he
  let D := ball d x l
  have hD : ∀ k, k ∈ D ↔ k ∈ Set.range (Subtype.val : D → I) :=
    fun k => ⟨fun hk => ⟨⟨k,hk⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.2⟩
  let p : D := ⟨x,inside g hl x⟩
  let q : D := ⟨j,hj⟩
  have heq := (Block.embedding v μ J Subtype.val_injective hD (hu.trans hβ) p q).2
  exact (congrArg (cost t l * ·) heq).le.trans (h p q he)

end DirtyBH.Res
