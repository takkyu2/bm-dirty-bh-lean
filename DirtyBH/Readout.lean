module

public import DirtyBH.ObsLimit
public import DirtyBH.Current
public import DirtyBH.StaticBound

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


variable {m : ℕ} {u : ℝ}

theorem sum_frame (x : Torus L) (hl : 2*m < L) (F : Torus L → ℝ) :
    (∑ y, if radius x y < m then F y else 0) = ∑ z ∈ frame m, F (shift x z) := by
  rw [← sum_filter]
  refine sum_bij' (fun y _ => disp x y) (fun z _ => shift x z) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simpa only [frame_mem,disp,offset_len,radius] using (mem_filter.mp hy).2
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,rad_shift x hz hl⟩
  · exact fun y _ => shift_eq rfl
  · exact fun z hz => disp_shift x hz hl
  · exact fun y _ => congrArg F (shift_eq rfl).symm

theorem short_sum (x : Torus L) (hl : 2*m < L) (hm : 2 ≤ m)
    (F : Torus L → ℝ) (t : ℝ) :
    (∑ y, bond t x y * F y) = ∑ z ∈ frame m, bond t x (shift x z) * F (shift x z) := by
  rw [← sum_frame x hl (fun y => bond t x y * F y)]
  refine sum_congr rfl fun y _ => ?_
  unfold bond
  split_ifs <;> simp_all only [radius,zero_mul]
  omega

def lin (a : Bool) (i : Site) : ℝ := if a then i.2 else i.1
def increment (a : Bool) (i j : Site) := lin a i - lin a j

theorem lin_disp (a : Bool) (x i : Torus L) : lin a (disp x i) = gauge a x i := by
  cases a <;> rfl

theorem shift_push (a : Bool) (t : ℝ) (x : Torus L) {i j : Site}
    (hi : i ∈ frame m) (hj : j ∈ frame m) (hl : 4*m < L) :
    bond t (shift x i) (shift x j) = gridBond t i j ∧
    direction a (shift x i) (shift x j) = increment a i j := by
  have hl' : 2*m < L := by omega
  have h₁ := rad_shift x hi hl'
  have h₂ := rad_shift x hj hl'
  have e₁ := disp_shift x hi hl'
  have e₂ := disp_shift x hj hl'
  have h₃ := gauge_near a x (shift x i) (shift x j) (by omega) (by omega)
  unfold grad at h₃
  rw [← lin_disp,← lin_disp,e₁,e₂] at h₃
  refine ⟨?_,h₃.symm⟩
  conv_rhs => rw [← e₁,← e₂]
  unfold radius at h₁ h₂
  simp only [gridBond,disp,bond,
    offset_local x.1 (shift x i).1 (shift x j).1 (by rw [offset_len]; omega)
      (by rw [offset_len]; omega),
    offset_local x.2 (shift x i).2 (shift x j).2 (by rw [offset_len]; omega)
      (by rw [offset_len]; omega)]

theorem push_base (a : Bool) (t : ℝ) (x : Torus L) {l : Site}
    (h : l ∈ frame m) (hl : 4*m < L) (hm : 2 ≤ m) :
    bond t x (shift x l) = gridBond t 0 l ∧
    direction a x (shift x l) = increment a 0 l := by
  have hz : (0:Site) ∈ frame m := by simp [frame_mem]; omega
  simpa only [shift_self] using shift_push a t x hz h hl

def seeDia (t : ℝ) (a : Bool) (f : Bool → Site → Site → Site → ℝ) :=
  ∑ l ∈ frame 2, gridBond t 0 l * increment a 0 l * (increment a 0 l * f true 0 0 l)

theorem dia_eq (t μ β : ℝ) (a : Bool) (v : Torus L → ℝ) (hl : 4*2 < L) :
    dia t μ β a v = seeDia t a fun b i j l => spatial (globalObs t μ β 0 b i j l v) := by
  simp only [seeDia,spatial,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [sum_comm,dia,contact_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc]
  rw [short_sum x (m := 2) (by omega) le_rfl]
  exact sum_congr rfl fun l h => by
    rw [(push_base a t x h hl le_rfl).1,(push_base a t x h hl le_rfl).2]
    rfl


def limited (a : Bool) (m : ℕ) (k i j : Torus L) :=
  if radius k i < m then if radius k j < m then direction a i j else 0 else 0

def seeCurrent (t : ℝ) (a : Bool) (m : ℕ) (f : Bool → Site → Site → Site → ℝ) :=
  -∑ l ∈ frame m, gridBond t 0 l * increment a 0 l *
    ∑ i ∈ frame m, ∑ j ∈ frame m, gridBond t i j * increment a i j * f false i j l

theorem limited_inner (H : Mat (Torus L)) (t β u : ℝ) (a : Bool)
    (hl : 4*m < L) (k l : Torus L) :
    (∑ i, ∑ j, bond t i j * limited a m k i j * link H β u i j k l) =
    ∑ i ∈ frame m, ∑ j ∈ frame m, gridBond t i j * increment a i j *
      link H β u (shift k i) (shift k j) k l := by
  have hl' : 2*m < L := by omega
  simp only [limited,mul_ite,ite_mul,mul_zero,zero_mul,← ite_sum_zero]
  rw [sum_frame k hl']
  refine sum_congr rfl fun i hi => ?_
  rw [sum_frame k hl']
  refine sum_congr rfl fun j hj => ?_
  rw [(shift_push a t k hi hj hl).1,(shift_push a t k hi hj hl).2]


theorem seeCurrent_eq (t μ β u : ℝ) (a : Bool) (v : Torus L → ℝ)
    (hl : 4*m < L) (hm : 2 ≤ m) :
    -contraction (periodic t μ v) t β u a (limited a m) / (L:ℝ)^2 =
      seeCurrent t a m fun b i j l => spatial (globalObs t μ β u b i j l v) := by
  simp only [seeCurrent,spatial,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div,neg_div]
  congr 2
  have h1 (F : Site → Site → Site → Torus L → ℝ) :
      (∑ l ∈ frame m, ∑ i ∈ frame m, ∑ j ∈ frame m, ∑ k, F l i j k) =
      ∑ k, ∑ l ∈ frame m, ∑ i ∈ frame m, ∑ j ∈ frame m, F l i j k := by
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [h1,contraction]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_assoc]
  rw [short_sum k (by omega : 2*m < L) hm]
  refine sum_congr rfl fun l hl' => ?_
  rw [(push_base a t k hl' hl hm).1,(push_base a t k hl' hl hm).2]
  simp only [← mul_assoc (bond t _ _) (limited _ _ _ _ _),limited_inner _ _ _ _ _ hl]
  simp only [Finset.mul_sum,mul_assoc]
  rfl

end DirtyBH.Optics
