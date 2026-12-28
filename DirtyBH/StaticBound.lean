module

public import DirtyBH.Weighted

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


theorem coord_lim (ht : 0 < t) (p : ℝ) (a : Bool) (k i j : Torus L)
    (he : bond t i j ≠ 0) (hl : 0 < L) :
    |probe a p k i j - liftGrad a k i j| ≤
      (|p| + 12/(L:ℝ)) * ((radius k j:ℝ)+1)^2 := by
  let r := (radius k j:ℝ)+1
  have hr : 1 ≤ r := by unfold r; simp
  have hr' : r ≤ r^2 := le_self_pow₀ hr (by decide)
  have hd : radius k i ≤ radius k j + 1 := by
    have h := (torus ht.le).edge i j he
    have hh := torus_tri k j i
    rw [(torus ht.le).sym j i] at hh
    omega
  have hi (b) : |direction b i k| ≤ r :=
    (dir_le b i k).trans (by unfold r; exact_mod_cast hd)
  have hj : |direction a j k| ≤ r :=
    (dir_le a j k).trans (le_add_of_nonneg_right zero_le_one)
  have hD := dir_edge a i j he
  have h₁ : |probe a p k i j - direction a i j| ≤ |p| * r^2 := by
    have hc := Real.abs_cos_sub_cos_le (p * direction (!a) i k) 0
    rw [Real.cos_zero,sub_zero,abs_mul] at hc
    rw [probe,← mul_sub_one,abs_mul]
    refine (mul_le_mul hD hc (abs_nonneg _) (by positivity)).trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left ((hi _).trans hr') (abs_nonneg _)
  have h₂ : |direction a i j - liftGrad a k i j| ≤ 12/(L:ℝ) * r^2 := by
    by_cases hx : 4*(radius k j+1) < L
    · rw [liftGrad,gauge_near a k i j (by omega) (by omega),sub_self,abs_zero]
      positivity
    have hrL : (L:ℝ) ≤ 4*r := by unfold r; exact_mod_cast (le_of_not_gt hx)
    refine (abs_sub _ _).trans (le_trans (b := 3*r) ?_ ?_)
    · have hh : |liftGrad a k i j| ≤ r + r := (abs_sub _ _).trans (add_le_add (hi a) hj)
      linarith
    · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hrL (show 0 ≤ r by linarith)]
  rw [add_mul]
  exact (abs_sub_le _ (direction a i j) _).trans (add_le_add h₁ h₂)

variable {u : ℝ} {v : Torus L → ℝ}

theorem contraction_bound (ht : 0 < t) (hu : 0 ≤ u) (hb : u ≤ β)
    (hv : v ∉ many t μ β L) (a : Bool) (B : Torus L → Torus L → Torus L → ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (hB : ∀ k i j, bond t i j ≠ 0 → |B k i j| ≤ c * ((radius k j:ℝ)+1)^2) :
    let H := periodic t μ v
    |contraction H t β u a B| ≤ (4*t)*(4*t)*c*((4+2*shellCap)*(L:ℝ)^2) := by
  intro H
  let g := torus (L := L) ht.le
  let w := weighted H β u
  have hw (k j) : 0 ≤ w k j :=
    mul_nonneg (sq_nonneg _) (green_range v μ g.nn g.symm hu hb k j).1
  have h (k l i j) :
      |bond t i j * B k i j * link H β u i j k l| ≤ bond t i j * (c * w k j) := by
    by_cases he : bond t i j = 0
    · simp [he]
    have hl : |link H β u i j k l| ≤ green H β u k j := by
      refine (link_bound v μ g.nn hu hb i j k l).trans ?_
      exact mul_le_of_le_one_left (green_range v μ g.nn g.symm hu hb k j).1
        (green_range v μ g.nn g.symm (sub_nonneg.mpr hb) (by linarith : β-u ≤ β) i l).2
    rw [abs_mul,abs_mul,abs_of_nonneg (g.nn i j),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (g.nn i j)
    unfold w weighted
    rw [← mul_assoc c]
    exact mul_le_mul (hB k i j he) hl (abs_nonneg _) (by positivity)
  have h' (k l) :
      |∑ i, ∑ j, bond t i j * B k i j * link H β u i j k l| ≤
        4*t*c * (∑ j, w k j) := by
    rw [sum_comm,Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h k l i j).trans ?_)
    rw [← Finset.sum_mul,mul_assoc _ c]
    exact mul_le_mul_of_nonneg_right (g.weight j) (mul_nonneg hc (hw k j))
  have hd (k l : Torus L) : |bond t k l * direction a k l| ≤ bond t k l := by
    by_cases he : bond t k l = 0
    · simp [he]
    rw [abs_mul,abs_of_nonneg (g.nn k l)]
    exact mul_le_of_le_one_right (g.nn k l) (dir_edge a k l he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_total ht hu hb hv) (by positivity))
  rw [contraction,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (sum_le_sum fun l _ => (abs_mul _ _).le.trans
      (mul_le_mul (hd k l) (h' k l) (abs_nonneg _) (g.nn k l))) ?_)
  rw [← Finset.sum_mul,show (∑ l, bond t k l) = ∑ l, bond t l k from sum_congr rfl fun l _ =>
    g.symm k l]
  have hn : 0 ≤ ∑ j, w k j := sum_nonneg fun j _ => hw k j
  exact (mul_le_mul_of_nonneg_right (g.weight k) (by positivity)).trans_eq (by unfold w; ring)


def coef (t : ℝ) := 4*t*(4*t)*(4 + 2*shellCap)

theorem trans_bound (ht : 0 < t) (hb : 0 ≤ β) (a : Bool) (p : ℝ) (ω : Site → ℝ)
    (hv : window L ω ∉ many t μ β L) (hl : 0 < L) :
    |transverse t μ β a p ω L| ≤ coef t * β * (|p| + 12/(L:ℝ)) := by
  let c := |p| + 12/(L:ℝ)
  let H := periodic t μ (window L ω)
  let B := probe (L := L) a p - liftGrad a
  have hh (u : ℝ) (hu : u ∈ Set.Icc 0 β) := contraction_bound ht hu.1 hu.2 hv a B
    (show 0 ≤ c by unfold c; positivity) (fun k i j he => coord_lim ht p a k i j he hl)
  rw [response_repr ht,abs_div,abs_of_nonneg (sq_nonneg (L:ℝ)),div_le_iff₀ (by positivity)]
  refine (intervalIntegral.abs_integral_le_integral_abs hb).trans
    ((intervalIntegral.integral_mono_on hb ((contraction_ct H t β a B).intervalIntegrable 0 β).abs
      intervalIntegrable_const hh).trans_eq ?_)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  unfold coef c
  ring

theorem trans_zero (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ) (hb : 0 < β) :
    ∀ᵐ ω ∂quenched W, ∀ a : Bool,
      Tendsto (helicity t μ β a ω) atTop (𝓝 0) ∧
      ∀ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) →
        Tendsto (fun L => transverse t μ β a (p L) ω L) atTop (𝓝 0) := by
  filter_upwards [rare hW ht ht' μ (fun _ => β) (fun _ => hb.le)] with ω hω
  intro a
  have h (p : ℕ → ℝ) (hp : Tendsto p atTop (𝓝 0)) :
      Tendsto (fun L => transverse t μ β a (p L) ω L) atTop (𝓝 0) := by
    have hi : Tendsto (fun L : ℕ => 12/(L:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hh := (hp.abs.add hi).const_mul (coef t * β)
    simp only [abs_zero,add_zero,mul_zero] at hh
    have hl := hh.neg
    rw [neg_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
    · filter_upwards [hω,eventually_gt_atTop 0] with L hv hl
      exact (abs_le.mp (trans_bound ht hb.le a (p L) ω hv hl)).1
    · filter_upwards [hω,eventually_gt_atTop 0] with L hv hl
      exact (abs_le.mp (trans_bound ht hb.le a (p L) ω hv hl)).2
  exact ⟨(h (fun _ => 0) tendsto_const_nhds).congr fun L => (twist_eq ht hb μ a ω L).symm,h⟩

end DirtyBH.Optics
