module

public import DirtyBH.Lines

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


variable {u : ℝ}

def atom (x : I) (i : I) : ℝ := if i = x then 1 else 0

theorem field_atom (x : I) : field (atom x) = hop x x := by
  unfold field hop
  rw [occupied]
  congr 1
  funext m
  simp [diagE,atom]

theorem field_sum (f : I → ℝ) : field f = ∑ x, f x • hop x x := by
  simp only [field,hop,occupied]
  ext m n
  rw [Matrix.sum_apply]
  by_cases h : m = n
  · subst n; simp [diagE]
  · simp [diagonal_apply_ne _ h]

theorem swap_pair (H X Y : Mat I) (β u : ℝ) :
    paired H β u X Y = paired H β (β-u) Y X := by
  rw [paired,paired,sub_sub_cancel,Matrix.mul_assoc _ (heat H u),trace_mul_comm,
    Matrix.mul_assoc _ _ X]

theorem paired_second (H X Y : Mat I) (β u : ℝ) :
    HasDerivAt (fun s => paired H β s X Y) (-paired H β u X (H*Y-Y*H)) u := by
  have h := (paired_deriv H Y X β (β-u)).comp u ((hasDerivAt_id' u).const_sub β)
  rw [swap_pair H X (H*Y-Y*H)]
  simp only [mul_neg,mul_one,Function.comp_def] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun r => swap_pair H X Y β r)

theorem paired_anticomm (h : Hᵀ = H) {X Y : Mat I} (hx : Xᵀ = -X) (hy : Yᵀ = Y)
    (β : ℝ) : 2 * paired H β 0 X Y =
      trace (heat H β * (X * Y - Y * X)) / part H β := by
  have he : trace (heat H β * X * Y) = -trace (heat H β * Y * X) := by
    rw [← trace_transpose (heat H β * X * Y),transpose_mul,transpose_mul,hx,hy,heat_symm h,
      neg_mul,mul_neg,trace_neg,← Matrix.mul_assoc,trace_mul_comm _ (heat H β),← Matrix.mul_assoc]
  rw [paired,sub_zero,heat_zero,Matrix.mul_one,Matrix.mul_sub,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,trace_sub,sub_eq_add_neg,← he,two_mul,add_div]

theorem double_comm (J D : I → I → ℝ) (g : I → ℝ) :
    field g * flow J D - flow J D * field g = flow J (D * grad g) := by
  simp only [flow,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib,mul_smul_comm,
    smul_mul_assoc,← smul_sub,field_hop,smul_smul,mul_assoc,Pi.mul_apply]

theorem slope_zero (h : Hᵀ = H) {D : I → I → ℝ} (ha : ∀ i j,
    J i j * D i j = -(J j i * D j i)) (β : ℝ) (x : I) :
    2 * paired H β 0 (flow J D) (hop x x) = -contact H β J D (grad (atom x)) := by
  rw [← field_atom,paired_anticomm h (skew_flow ha) (show (field (atom x))ᵀ = field (atom x) from diagonal_transpose _),
    ← neg_sub (field _ * _),double_comm,mul_neg,trace_neg,neg_div]
  rfl

def localDensity (H : Mat I) (β : ℝ) (f : I → ℝ) (x : I) (u : ℝ) :=
  ∑ i, f i * link H β u i i x x

theorem density_slope (v : I → ℝ) (μ β : ℝ) (J : I → I → ℝ) (f : I → ℝ) (x : I) (u : ℝ) :
    let H := ham v μ J
    HasDerivAt (localDensity H β f x) (paired H β u (flow J (grad f)) (hop x x)) u := by
  intro H
  have h := paired_deriv H (field f) (hop x x) β u
  rw [show H * field f - field f * H = flow J (grad f) from continuity_eq _ _ _ _] at h
  refine (h.sub_const (∑ i, f i * (oneBody H β i i * oneBody H β x x))).congr_of_eventuallyEq ?_
  apply Eventually.of_forall
  intro r
  simp only [localDensity,link,mul_sub,sum_sub_distrib,paired,field_sum,Finset.mul_sum,
    Finset.sum_mul,mul_smul_comm,smul_mul_assoc,trace_sum,trace_smul,smul_eq_mul,
    Finset.sum_div,mul_div_assoc]

end DirtyBH.Optics
