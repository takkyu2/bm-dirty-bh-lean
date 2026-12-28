module

public import DirtyBH.Readout

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


variable {m : ℕ} {u : ℝ} {v : Torus L → ℝ}

theorem direction_skew (ht : 0 < t) (a : Bool) (i j : Torus L) :
    bond t i j * direction a i j = -(bond t j i * direction a j i) := by
  rw [(torus ht.le).symm i j,dir_skew a i j,mul_neg]

theorem current_eq (ht : 0 < t) (μ β u : ℝ) (a : Bool) (v : Torus L → ℝ) :
    current t μ β u a v =
    -contraction (periodic t μ v) t β u a (fun _ => direction a) / (L:ℝ)^2 := by
  have hs : (periodic t μ v)ᵀ = periodic t μ v := ham_symm _ _ (torus ht.le).symm
  simp only [current,paired_right,contraction,pair_link hs β u _ _ (direction_skew ht a)]

def loss (t : ℝ) (m : ℕ) := coef t / m

theorem loss_pos (ht : 0 < t) (hm : 2 ≤ m) : 0 < loss t m := by
  have : 0 < m := by omega
  unfold loss coef shellCap
  positivity

theorem loss_limit (t c : ℝ) : Tendsto (fun m => c * loss t m) atTop (𝓝 0) := by
  simpa only [loss,mul_zero] using (tendsto_const_nhds (x := c)).mul
    (tendsto_const_nhds (x := coef t) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem limited_err (ht : 0 < t) (hm : 2 ≤ m) (a : Bool) (k i j : Torus L)
    (he : bond t i j ≠ 0) :
    |direction a i j - limited a m k i j| ≤ (m:ℝ)⁻¹ * ((radius k j:ℝ)+1)^2 := by
  have hd : radius k i ≤ radius k j + 1 := by
    have h := (torus ht.le).edge i j he
    have hh := torus_tri k j i
    rw [(torus ht.le).sym j i] at hh
    omega
  by_cases h : radius k i < m ∧ radius k j < m
  · rw [limited,ite_eq_left h.1,ite_eq_left h.2,sub_self,abs_zero]; positivity
  have hl : limited a m k i j = 0 := by unfold limited; split_ifs <;> first | rfl | omega
  rw [hl,sub_zero]
  refine (dir_edge a i j he).trans ?_
  have hp : 0 < m := by omega
  rw [inv_mul_eq_div,one_le_div (by positivity)]
  have ha : (m:ℝ) ≤ (radius k j:ℝ)+1 := by exact_mod_cast (by omega : m ≤ radius k j+1)
  exact ha.trans (le_self_pow₀ (by simp) (by decide))

theorem current_err (ht : 0 < t) (hu : 0 ≤ u) (hb : u ≤ β)
    (hv : v ∉ many t μ β L) (a : Bool) (hl : 4*m < L) (hm : 2 ≤ m) :
    |current t μ β u a v -
      seeCurrent t a m (fun b i j l => spatial (globalObs t μ β u b i j l v))| ≤ loss t m := by
  rw [current_eq ht,← seeCurrent_eq _ _ _ _ _ _ hl hm,← sub_div,← neg_sub',
    abs_div,abs_neg,abs_of_nonneg (sq_nonneg (L:ℝ))]
  have hp : 0 < L := by omega
  let B := (fun _ : Torus L => direction (L := L) a) - limited a m
  have he := contraction_bound ht hu hb hv a B (by positivity : 0 ≤ (m:ℝ)⁻¹) (limited_err ht hm a)
  simp only [B,contraction,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib] at he
  rw [div_le_iff₀ (by positivity)]
  exact he.trans_eq (by unfold loss coef; rw [div_eq_mul_inv]; ring)


theorem seeCT {α : Type} {l : Filter α} {f : α → Bool → Site → Site → Site → ℝ}
    {F : Bool → Site → Site → Site → ℝ}
    (hf : ∀ b i j k, Tendsto (fun x => f x b i j k) l (𝓝 (F b i j k)))
    (t : ℝ) (a : Bool) (m : ℕ) :
    Tendsto (fun x => seeDia t a (f x)) l (𝓝 (seeDia t a F)) ∧
    Tendsto (fun x => seeCurrent t a m (f x)) l (𝓝 (seeCurrent t a m F)) := by
  constructor
  · exact tendsto_finsetSum _ fun k _ =>
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hf true 0 0 k)))
  · exact (tendsto_finsetSum _ fun k _ =>
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ =>
        tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hf false i j k))).neg

def bulkDia (W t μ β : ℝ) (a : Bool) := seeDia t a (bulkObs W t μ β 0)
def coldDia (W t μ : ℝ) (a : Bool) := seeDia t a (zeroObs W t μ 0)
def bulkJ (W t μ β u : ℝ) (a : Bool) :=
  limUnder atTop fun m => seeCurrent t a m (bulkObs W t μ β u)
def coldJ (W t μ u : ℝ) (a : Bool) :=
  limUnder atTop fun m => seeCurrent t a m (zeroObs W t μ u)

end DirtyBH.Optics
