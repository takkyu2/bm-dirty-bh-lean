module

public import DirtyBH.Block

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Neutral

open HC Wire Scale Pressure Charge
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u r ε : ℝ} {k : ℤ}


variable {p : ℝ → Bool}

def raw (H : Mat I) (β u : ℝ) (A B : Mat I) := trace (heat H (β-u) * A * heat H u * B)

theorem raw_proj (v : I → ℝ) (μ β u : ℝ) (J : I → I → ℝ) (p : ℝ → Bool) (A : Mat I) :
    raw (ham v μ J) β u A (proj I p) = trace (heat (ham v μ J) β * proj I p * A) := by
  rw [raw,mul_assoc _ (heat _ u),trace_mul_comm,← mul_assoc,
    mul_assoc (heat _ u),← proj_heat,← mul_assoc,heat_mul,add_sub_cancel]

theorem raw_trans (h : Hᵀ = H) (β u : ℝ) {X Y : Mat I} (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    raw H β u X Y = raw H β u Y X := by
  rw [raw,raw,← trace_transpose,transpose_mul,transpose_mul,transpose_mul,
    heat_symm h,heat_symm h,hx,hy,← mul_assoc,← mul_assoc,trace_mul_comm _ (heat _ (β-u))]
  simp only [mul_assoc]

theorem proj_restrict (p : ℝ → Bool) (X : Mat I) :
    proj I p * restrictOp p X = restrictOp p X := by
  change proj I p * (proj I p * X) = _
  rw [← mul_assoc,proj_sq]; rfl

theorem raw_occ (v : I → ℝ) (μ β u : ℝ) (J : I → I → ℝ) (p : ℝ → Bool) (x : I) :
    raw (ham v μ J) β u (restrictOp p (hop x x)) (proj I p) = occ (ham v μ J) β p x := by
  rw [raw_proj,mul_assoc,proj_restrict,occ]

theorem raw_occup (v : I → ℝ) (μ β u : ℝ) (J : I → I → ℝ) (p : ℝ → Bool) (x : I) :
    raw (ham v μ J) β u (hop x x) (restrictOp p (hop x x)) =
      corr (ham v μ J) (restrictOp p (hop x x)) β u := by
  rw [raw,corr,restricted_trans]
  have he : restrictOp p (hop x x) = proj I p * hop x x := rfl
  have hc : proj I p * (heat (ham v μ J) u * restrictOp p (hop x x)) =
      heat (ham v μ J) u * restrictOp p (hop x x) := by
    rw [← mul_assoc,← proj_heat,mul_assoc,proj_restrict]
  have hh : restrictOp p (hop x x) * (heat (ham v μ J) u * restrictOp p (hop x x)) =
      hop x x * (heat (ham v μ J) u * restrictOp p (hop x x)) := by
    conv_lhs => lhs; rw [he,← proj_hop]
    rw [mul_assoc,hc]
  simp only [mul_assoc,hh]

theorem raw_square_center (h : Hᵀ = H) (β u c : ℝ) {X Y : Mat I} (hx : Xᵀ = X)
    (hy : Yᵀ = Y) : 0 ≤ corr H X β u - 2*c*raw H β u X Y + c^2 * raw H β u Y Y := by
  have h' := corr_pos h (X - c • Y) β u
  have he := raw_trans h β u hx hy
  simp only [corr,raw,transpose_sub,transpose_smul,hx,hy,mul_sub,sub_mul,mul_smul_comm,
    smul_mul_assoc,trace_sub,trace_smul,smul_eq_mul] at *
  rw [← he] at h'
  linarith

theorem block_nn (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hb : 0 ≤ β) (hp : feasible I p) (x : I) (u : ℝ) : 0 ≤ block (ham v μ J) β u p x := by
  have hz := Z_pos v μ hJ hb hp
  have he := raw_square_center (ham_symm v μ hs) β u (rho (ham v μ J) β p x)
    (restricted_trans p x) (proj_trans p)
  rw [raw_occ,raw_proj,mul_assoc _ (proj I p),proj_sq] at he
  change 0 ≤ _ - _ + _ * Z (ham v μ J) β p at he
  unfold block rho
  unfold rho at he
  field_simp at he ⊢
  linarith

end DirtyBH.Neutral
