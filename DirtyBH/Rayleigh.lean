module

public import DirtyBH.Ket

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {v : I → ℝ} {B : Basis H} {i j k : Conf I} {f : Vec I} {q E d : ℝ}

theorem ray (B : Basis H) (f : Vec I) (E : ℝ) (w : Conf I → ℝ)
    (h : ∀ k, mode B f k ≠ 0 → E ≤ B.e k + w k) :
    E * (f ⬝ᵥ f) ≤ f ⬝ᵥ H *ᵥ f + ∑ k, w k * mode B f k ^ 2 := by
  rw [energy_sum B,← mode_norm B,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases he : mode B f k = 0
  · simp [he]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h k he) (sq_nonneg _)

theorem bottom_ray (B : Basis H) (f : Vec I) (h : ∀ k, E ≤ B.e k) :
    E * (f ⬝ᵥ f) ≤ f ⬝ᵥ H *ᵥ f := by
  simpa using ray B f E (fun _ => 0) (fun k _ => by simpa using h k)

theorem sector_ray (B : Basis H) (hf : inSector f q) (h : ∀ k, B.q k = q → E ≤ B.e k) :
    E * (f ⬝ᵥ f) ≤ f ⬝ᵥ H *ᵥ f := by
  simpa using ray B f E (fun _ => 0) (fun k hk => by simpa using h k (mode_sector hf hk))

theorem stays.ray (h : stays B i d) (hf : inSector f (B.q i)) :
    (B.e i+d) * (f ⬝ᵥ f) ≤ f ⬝ᵥ H *ᵥ f + d * mode B f i ^ 2 := by
  have h' := Res.ray B f (B.e i+d) (fun k => if k = i then d else 0)
    (fun k hk => by
      split
      · subst k; exact le_rfl
      · simpa using h k (by assumption) (mode_sector hf hk))
  simpa [ite_mul] using h'

theorem Second.ray (h : Second B j k d) (hf : inSector f (B.q j)) (hd : 0 ≤ d) :
    (B.e j+d) * (f ⬝ᵥ f) ≤ f ⬝ᵥ H *ᵥ f + d * (mode B f j ^ 2 + mode B f k ^ 2) := by
  have h' := Res.ray B f (B.e j+d)
    (fun r => (if r = j then d else 0) + (if r = k then d else 0))
    (fun r hr => by
      split <;> split
      · subst r; linarith
      · subst r; simp
      · subst r; linarith [h.pos]
      · simpa using h.rest r (by assumption) (by assumption) (mode_sector hf hr))
  simpa [add_mul,ite_mul,sum_add_distrib,mul_add] using h'

def absolute (f : Vec I) : Vec I := fun m => |f m|

omit [DecidableEq I] in
theorem inSector.abs (h : inSector f q) : inSector (absolute f) q :=
  fun m hm => h m (abs_ne_zero.mp hm)

theorem abs_norm (f : Vec I) : absolute f ⬝ᵥ absolute f = f ⬝ᵥ f := by
  simp [dot_sq,absolute]

theorem ham_off (hJ : ∀ m n, 0 ≤ J m n) {m n : Conf I} (h : m ≠ n) :
    ham v μ J m n ≤ 0 := by
  rw [ham,Matrix.sub_apply,diagonal_apply_ne _ h,zero_sub,neg_nonpos]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (hJ a b) ((upper_nn a).mul (lower_nn b) m n)

theorem abs_energy (hJ : ∀ m n, 0 ≤ J m n) (f : Vec I) :
    absolute f ⬝ᵥ ham v μ J *ᵥ absolute f ≤ f ⬝ᵥ ham v μ J *ᵥ f := by
  simp only [mulVec,dotProduct,absolute,mul_sum]
  refine sum_le_sum fun m _ => sum_le_sum fun n _ => ?_
  rw [mul_left_comm,mul_left_comm (f m),← abs_mul]
  by_cases he : m = n
  · subst n; simp [abs_of_nonneg (mul_self_nonneg (f m))]
  exact mul_le_mul_of_nonpos_left (le_abs_self _) (ham_off hJ he)

end DirtyBH.Res
