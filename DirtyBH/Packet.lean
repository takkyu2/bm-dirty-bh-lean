module

public import DirtyBH.Exponents

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Band

open HC Wire Scale Pressure Optics Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L k n : ℕ} {u r : ℝ} {R : Measure ℝ} {a : Bool}


/-- Signs are allowed in the finite combination of imaginary times. -/
abbrev Packet (k : ℕ) := Fin k → ℝ × ℝ

def tones (g : Packet k) (f : ℝ → ℝ) := ∑ i, (g i).1 * f (g i).2
def wave (g : Packet k) (E : ℝ) := tones g (fun u => kernel u E)
def size (g : Packet k) := ∑ i, |(g i).1|

def windowed (g : Packet k) :=
  (∀ i, 0 < (g i).2) ∧ wave g 0 = 0 ∧ ∀ E : ℝ, 0 ≤ E → wave g E ∈ Set.Icc (0:ℝ) 1

variable {g : Packet k}

theorem size_nn (g : Packet k) : 0 ≤ size g := sum_nonneg fun _ _ => abs_nonneg _

theorem tone_bound (g : Packet k) {f : ℝ → ℝ} {B : ℝ}
    (h : ∀ i, |f (g i).2| ≤ B) : |tones g f| ≤ size g * B := by
  rw [size,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))

theorem tone_const (hg : windowed g) (x : ℝ) : tones g (fun _ => x) = 0 := by
  have h := hg.2.1
  simp only [wave,tones,kernel,neg_zero,zero_mul,Real.exp_zero,mul_one] at h
  rw [tones,← sum_mul,h,zero_mul]

theorem tone_sum {α : Type} (g : Packet k) (s : Finset α) (f : ℝ → α → ℝ) :
    tones g (fun u => ∑ i ∈ s, f u i) = ∑ i ∈ s, tones g (fun u => f u i) := by
  simp only [tones,Finset.mul_sum]
  exact sum_comm

theorem tone_left (g : Packet k) (c : ℝ) (f : ℝ → ℝ) :
    tones g (fun u => c*f u) = c*tones g f := by
  simp only [tones,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem tone_sub (g : Packet k) (f h : ℝ → ℝ) :
    tones g (fun u => f u - h u) = tones g f - tones g h := by
  simp only [tones,mul_sub,sum_sub_distrib]

theorem tone_limit {α : Type} {l : Filter α} (g : Packet k) {f : α → ℝ → ℝ} {F : ℝ → ℝ}
    (h : ∀ i, Tendsto (fun x => f x (g i).2) l (𝓝 (F (g i).2))) :
    Tendsto (fun x => tones g (f x)) l (𝓝 (tones g F)) :=
  tendsto_finsetSum _ fun i _ => (h i).const_mul _

def response (g : Packet k) (R : Measure ℝ) := ∫ E, wave g E / E^2 ∂R

theorem response_eq (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {K : ℝ} (h : transport W t μ a K R) (hg : windowed g) :
    Integrable (fun E => wave g E / E^2) R ∧
      response g R = tones g (fun u => coldP W t μ u a) := by
  let f i (E : ℝ) := (g i).1 * decayWeight (g i).2 E
  have hi (i) : Integrable (f i) R :=
    (weight_int hW ht ht' h (hg.1 i).le).const_mul _
  have he : (fun E => wave g E / E^2) = fun E => ∑ i, f i E := by
    ext E
    simp only [wave,tones,Finset.sum_div,mul_div_assoc,decayWeight,f]
  rw [response,he,integral_finsetSum _ (fun i _ => hi i)]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), sum_congr rfl fun i _ => ?_⟩
  unfold f
  rw [integral_const_mul,weight_integral hW ht ht' h (hg.1 i)]

def gram (g : Packet k) (H : Mat I) (x y : I) :=
  tones g fun u => frozen false H u y y x x

theorem gram_raw (hg : windowed g) (H : Mat I) (x y : I) :
    gram g H x y =
      tones g fun u => ground H (heat H (-u) * hop y y * heat H u * hop x x) := by
  simp only [gram,frozen,Bool.false_eq_true,↓reduceIte,tone_sub,tone_const hg,sub_zero]

end DirtyBH.Band
