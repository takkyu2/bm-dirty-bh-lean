module

public import DirtyBH.MinMax

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {F : ℝ → Mat I} {D : ∀ z, Basis (F z)} {i j : ℝ → Conf I} {q a b z : ℝ} {x : I}

def pencil (F : ℝ → Mat I) (x : I) := ∀ a b, F b - F a = (b-a) • hop x x

def adjust (v : I → ℝ) (x : I) (s : ℝ) := v + s • Optics.atom x

theorem adjust_pencil (v : I → ℝ) (x : I) (μ : ℝ) (J : I → I → ℝ) :
    pencil (fun s => ham (adjust v x s) μ J) x := by
  intro a b
  simp only [ham,sub_sub_sub_cancel_right,hop,occupied,← diagonal_smul,diagonal_sub]
  apply congrArg diagonal
  funext m
  simp only [Pi.smul_apply,smul_eq_mul,diagE,← sum_sub_distrib,
    adjust,Pi.add_apply]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp [Optics.atom]; ring
  intro i _ h
  simp [Optics.atom,h]

theorem pencil.atPoint (h : pencil F x) (z : ℝ) : shiftAt F x z := Eventually.of_forall (h z)

theorem number_form (f : Vec I) (x : I) : f ⬝ᵥ hop x x *ᵥ f ∈ Set.Icc (0:ℝ) (f ⬝ᵥ f) := by
  simp only [hop,occupied,dotProduct,mulVec_diagonal]
  constructor
  · exact sum_nonneg fun _ _ => by unfold pop; split <;> simp [mul_self_nonneg]
  · exact sum_le_sum fun _ _ => by unfold pop; split <;> simp [mul_self_nonneg]

theorem pencil.form (h : pencil F x) (a b : ℝ) (f : Vec I) :
    f ⬝ᵥ F b *ᵥ f ≤ f ⬝ᵥ F a *ᵥ f + |b-a| * (f ⬝ᵥ f) := by
  rw [← sub_le_iff_le_add',← dotProduct_sub,← Matrix.sub_mulVec,h a b,Matrix.smul_mulVec,
    dotProduct_smul,smul_eq_mul]
  exact mul_le_mul (le_abs_self _) (number_form f x).2 (number_form f x).1 (abs_nonneg _)

theorem cont_from_le {f : ℝ → ℝ} (h : ∀ a b, f b ≤ f a + |b-a|) : Continuous f := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  have h' := h a b
  rw [abs_sub_comm] at h'
  constructor <;> linarith [h b a]

theorem pencil.first (h : pencil F x) (hi : ∀ z, First (D z) q (i z)) :
    Continuous (level D i) := cont_from_le fun a b => (hi a).bound (hi b) (h.form a b)

theorem pencil.next (h : pencil F x) (hj : ∀ z, Next (D z) q (i z) (j z)) :
    Continuous (level D j) := cont_from_le fun a b => (hj a).bound (hj b) (h.form a b)

theorem pencil.first_branch (h : pencil F x) (hi : ∀ z, First (D z) q (i z))
    (hg : stays (D a) (i a) b) (hb : 0 < b) : Branch D i a := by
  refine ⟨?_,Eventually.of_forall (fun z => (hi z).sector.trans (hi a).sector.symm),
    (h.first hi).continuousAt⟩
  intro k hk he
  by_contra hn
  unfold level at he
  linarith only [hg k hn hk,he,hb]

theorem pencil.next_branch (h : pencil F x) (hj : ∀ z, Next (D z) q (i z) (j z))
    (hg : Second (D a) (i a) (j a) b) (hb : splitting D i j a < b) : Branch D j a := by
  refine ⟨?_,Eventually.of_forall (fun z => (hj z).same.trans (hj a).same.symm),
    (h.next hj).continuousAt⟩
  intro k hk he
  by_contra hn
  unfold splitting level at hb
  unfold level at he
  have h₁ : k ≠ i a := fun h' => hg.pos.ne ((congrArg (D a).e h'.symm).trans he)
  linarith only [hg.rest k h₁ hn (hk.trans hg.sector),hb,he]

end DirtyBH.Res
