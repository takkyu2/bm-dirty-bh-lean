module

public import DirtyBH.PatchStep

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

variable {α : Type} {U : α → Finset I} {sel : I → α}

def alert (d : I → I → ℕ) (J : I → I → ℝ) (t μ β : ℝ) (l k a : ℕ)
    (U : α → Finset I) (i : α) :=
  lacks (sub d (U i)) (sub J (U i)) t μ β l k a

def clear (d : I → I → ℕ) (J : I → I → ℝ) (t μ β : ℝ) (l k a r m : ℕ)
    (U : α → Finset I) (sel : I → α) (v : I → ℝ) (x : I) :=
  ∀ z, d x z + r ≤ m*r → draw (U (sel z)) v ∉ alert d J t μ β l k a U (sel z)

theorem clear_side (g : Layout d J t)
    (hu : ∀ z, Patch d l r k (U (sel z)) z)
    (hv : v ∉ double U (alert d J t μ β l k a U))
    (hxy : 2*(m*r) ≤ d x y + 1) :
    clear d J t μ β l k a r m U sel v x ∨ clear d J t μ β l k a r m U sel v y := by
  by_contra! h
  unfold clear at h
  push Not at h
  obtain ⟨⟨i,hi,h₁⟩,⟨j,hj,h₂⟩⟩ := h
  refine hv ⟨sel i,sel j,?_,h₁,h₂⟩
  by_contra hd
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hd
  have hi' := mem_ball.mp ((hu i).small hz)
  have hj' := mem_ball.mp ((hu j).small hz')
  have hx := g.tri x i z
  have hy := g.tri y j z
  have ht := g.tri x z y
  rw [g.sym z y] at ht
  omega

theorem march (g : Layout d J t) (hl : 0 < l) (_hr : 0 < r) (ht : 0 < t)
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (hu : ∀ z, Patch d l r k (U (sel z)) z)
    (hc : clear d J t μ β l k a r m U sel v x)
    (hy : 2*(m*r) ≤ d x y + 1) (hB : ∀ i j, susc (ham v μ J) β i j ≤ b) :
    susc (ham v μ J) β x y ≤ (dyad a)^m*b := by
  suffices ∀ n : ℕ, ∀ z, d x z + n*r ≤ m*r → susc (ham v μ J) β z y ≤ (dyad a)^n*b from
    this m x (by simp [g.self])
  intro n
  induction n with
  | zero => exact fun z _ => by simpa using hB z y
  | succ n ih =>
    intro z hz
    rw [Nat.succ_mul] at hz
    rw [pow_succ',mul_assoc]
    refine patch_step g hl ht (mul_nonneg (pow_nonneg (dpos _).le _) hb) hβ
      (hu z) (hc z (by omega)) ?_ ?_
    · have := g.tri x z y; omega
    · exact fun i hi => ih i (by have := g.tri x z i; omega)

theorem pay_pair [Fintype α] (hn : Fintype.card α ≤ 2^w)
    (hp : 2*w + (p'+1) ≤ 2*p) :
    (Fintype.card α:ℝ)^2 * (dyad p)^2 ≤ dyad (p'+1) := by
  have he : (Fintype.card α:ℝ) ≤ 2^w := by exact_mod_cast hn
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) he 2)
    (sq_nonneg _)) ?_
  rw [dyad,dyad,inv_pow,← pow_mul,← pow_mul,← div_eq_mul_inv,inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
  apply pow_le_pow_right₀ (by norm_num)
  omega

theorem shuttle [Fintype α] (g : Layout d J t) (hW : 0 < W) (ht : 0 < t)
    (ht' : t ≤ W/850) (hb : 0 ≤ β) (hl : 0 < l) (hr : 0 < r)
    (hu : ∀ z, Patch d l r k (U (sel z)) z)
    (hprob : ∀ i, (iid (U i) W).real (alert d J t μ β l k a U i) ≤ dyad p)
    (hi : Fintype.card I ≤ 2^k') (hn : Fintype.card α ≤ 2^w)
    (hm : 2*(m*r) ≤ l') (hp : 2*w + (p'+1) ≤ 2*p)
    (ha : 3*k'+p'+a' ≤ a*m+2) :
    (iid I W).real (lacks d J t μ β l' k' a') ≤ dyad p' := by
  let _ := iid_prob (I := I) hW
  let B := double U (alert d J t μ β l k a U)
  have hh : (iid I W).real B ≤ dyad (p'+1) :=
    (double_prob _ _ hW (dpos _).le hprob).trans (pay_pair hn hp)
  have sub : lacks d J t μ β l' k' a' ⊆ excess W μ β J k' p' ∪ B := by
    rintro v ⟨x,y,hxy,h⟩
    by_contra he
    have hv : v ∉ excess W μ β J k' p' := fun hx => he (.inl hx)
    have hu' : v ∉ B := fun hx => he (.inr hx)
    apply h.not_ge
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (toll_pos ht _).le) (fee hW ht' ha)
    rcases clear_side g hu hu' (hm.trans hxy) with hc|hc
    · exact march g hl hr ht (ceiling_pos hW _ _).le hb hu hc (hm.trans hxy) (below hv)
    · rw [susc_symm (ham_symm v μ g.symm)]
      rw [g.sym] at hxy
      exact march g hl hr ht (ceiling_pos hW _ _).le hb hu hc (hm.trans hxy) (below hv)
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (excess_prob g hW hb hi μ p') hh).trans_eq (dyad_half _)))

end DirtyBH.Barrier
