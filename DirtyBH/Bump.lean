module

public import DirtyBH.Packet

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Band

open HC Wire Scale Pressure Optics Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}
variable {L k n : ℕ} {u r : ℝ} {R : Measure ℝ} {a : Bool}
variable {g : Packet k}

/-- An elementary Laplace filter with maximum one at E = log 2 / u. -/
def bump (u E : ℝ) := 4 * kernel u E * (1 - kernel u E)

theorem bump_range (hu : 0 < u) {E : ℝ} (he : 0 ≤ E) : bump u E ∈ Set.Icc (0:ℝ) 1 := by
  have h : kernel u E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp : 0 < kernel u E := Real.exp_pos _
  unfold bump
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr h), by nlinarith [sq_nonneg (2 * kernel u E-1)]⟩

theorem bump_zero (u : ℝ) : bump u 0 = 0 := by simp [bump,kernel]

theorem bump_lin (hu : 0 < u) {E : ℝ} (he : 0 ≤ E) : bump u E ≤ 4*u*E := by
  have h : kernel u E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp : 0 < kernel u E := Real.exp_pos _
  have hl : 1 - kernel u E ≤ u*E := by
    unfold kernel
    linarith only [Real.add_one_le_exp (-E*u)]
  unfold bump
  exact (mul_le_mul (mul_le_of_le_one_right (by norm_num) h) hl (sub_nonneg.mpr h)
    (by norm_num)).trans_eq (by ring)

def bumpStep (g : Packet k) (u : ℝ) : Packet (k+k) :=
  Fin.append (fun i => (4*(g i).1,(g i).2+u))
    (fun i => (-4*(g i).1,(g i).2+2*u))

theorem bumpStep_pow (g : Packet k) (u E : ℝ) :
    wave (bumpStep g u) E = wave g E * bump u E := by
  simp only [wave,tones,bumpStep,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    ← sum_add_distrib,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  unfold bump kernel
  rw [mul_add,Real.exp_add,mul_add,Real.exp_add,
    show -E*(2*u) = -E*u + -E*u by ring,Real.exp_add]
  ring

theorem bumpStep_size (g : Packet k) (u : ℝ) : size (bumpStep g u) = size g * 8 := by
  simp only [size,bumpStep,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    ← sum_add_distrib,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
  ring

theorem bumpStep_times (hu : 0 < u) (hg : ∀ i, 0 ≤ (g i).2) :
    ∀ i, 0 < (bumpStep g u i).2 := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [bumpStep,Fin.append_left]; exact add_pos_of_nonneg_of_pos (hg _) hu
  · rw [bumpStep,Fin.append_right]; exact add_pos_of_nonneg_of_pos (hg _) (by positivity)

theorem bump_packet (hu : 0 < u) (m : ℕ) :
    ∃ k, ∃ g : Packet k, windowed g ∧ size g = 8^(m+1) ∧
      ∀ E, wave g E = bump u E ^ (m+1) := by
  induction m with
  | zero =>
    let g₀ : Packet 1 := fun _ => (1,0)
    have hs : size g₀ = 1 := by simp [g₀,size]
    have hw (E) : wave (bumpStep g₀ u) E = bump u E := by
      rw [bumpStep_pow]; simp [g₀,wave,tones,kernel]
    refine ⟨_,bumpStep g₀ u, ⟨bumpStep_times hu (fun _ => le_rfl), (hw _).trans (bump_zero _),
      fun E he => by rw [hw]; exact bump_range hu he⟩,?_, fun E => by simpa using hw E⟩
    rw [bumpStep_size,hs]; norm_num
  | succ m ih =>
    obtain ⟨k,g,hg,hs,hw⟩ := ih
    refine ⟨_,bumpStep g u, ⟨bumpStep_times hu (fun i => (hg.1 i).le), ?_, ?_⟩, ?_, ?_⟩
    · rw [bumpStep_pow,bump_zero,mul_zero]
    · intro E he
      rw [bumpStep_pow]
      exact ⟨mul_nonneg (hg.2.2 E he).1 (bump_range hu he).1,
        (mul_le_of_le_one_left (bump_range hu he).1 (hg.2.2 E he).2).trans (bump_range hu he).2⟩
    · rw [bumpStep_size,hs,pow_succ _ (m+1)]
    · intro E
      rw [bumpStep_pow,hw,pow_succ _ (m+1)]

end DirtyBH.Band
