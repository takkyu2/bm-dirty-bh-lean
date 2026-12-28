module

public import DirtyBH.PinSite
public import DirtyBH.PinTilt

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.FacePin

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Pressure Charge Spectral Res Mobility
variable {A X Y : Mat I} {v : I → ℝ} {d : I → I → ℕ}

theorem from_nn (h : ∀ i j, 0 ≤ J i j) (i : I) : NN (fromSite J i) := by
  intro m n
  rw [fromSite,Matrix.sum_apply]
  exact sum_nonneg fun j _ => NN.scale (h i j) (lower_nn _) _ _

theorem from_ge (h : ∀ i j, 0 ≤ J i j) (i j : I) :
    NN (fromSite J i - J i j • lower j) := by
  rw [fromSite,← add_sum_erase _ _ (mem_univ j),add_sub_cancel_left]
  intro m n
  rw [Matrix.sum_apply]
  exact sum_nonneg fun k _ => NN.scale (h i k) (lower_nn _) _ _

omit [Fintype I] [DecidableEq I] in
theorem nn_trans (h : NN X) : NN Xᵀ := fun i j => h j i

theorem mul_ge (h : NN X) (h' : NN Y) (he : NN (X-Y)) :
    NN (X*Xᵀ-Y*Yᵀ) := by
  have hc := (he.mul (nn_trans h)).add (h'.mul (nn_trans he))
  rwa [sub_mul,transpose_sub,mul_sub,sub_add_sub_cancel] at hc

theorem from_mass (g : Layout d J t) {i j : I} (he : J i j = t) :
    NN (fromSite J i * (fromSite J i)ᵀ+(fromSite J i)ᵀ * fromSite J i -
      t^2 • (1 : Mat I)) := by
  have hx := from_nn g.nn i
  have hl := NN.scale (g.nn i j) (lower_nn j)
  have hy := from_ge g.nn i j
  have hg := mul_ge hx hl hy
  have hu := nn_trans hy
  rw [transpose_sub] at hu
  have hf := mul_ge (nn_trans hx) (nn_trans hl) hu
  rw [transpose_transpose,transpose_transpose] at hf
  have hh := hg.add hf
  rw [sub_add_sub_comm,transpose_smul,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
    ← smul_add,← smul_add,anticom,← mul_smul,he,← sq] at hh
  exact hh

theorem energetic (g : Layout d J t) {i j : I} (he : J i j = t)
    (hb : 1 ≤ β) (B : Basis (ham v μ J)) {D : ℝ} (hD : ∀ k, |B.e k| ≤ D) :
    t^2 ≤ (2*D+2)*((v i - μ)*(1-2*Pressure.rho J β i μ v) +
      2*state (ham v μ J) β ((lower i)ᵀ * fromSite J i)) := by
  have hp := part_pos v μ g.nn (by linarith : 0 ≤ β)
  have hm := state_nn (heat_nn v μ g.nn (by linarith : 0 ≤ β)) hp (from_mass g he)
  rw [state_sub,state_scale,state_one hp,mul_one] at hm
  have hh := double_comm B hD hb hp (lower i)
  dsimp only at hh
  rw [second_site v μ g.diag,double_site v μ g.diag,state_add,state_scale,state_one hp,
    mul_one,state_add _ ((2:ℝ) • _),state_scale,state_scale,parity,eq_sub_of_add_eq (anticom i),
    state_sub,state_sub,state_one hp,← hop,state_rho] at hh
  refine le_trans ?_ (hh.trans_eq ?_)
  · linarith only [hm,sq_nonneg (v i-μ)]
  · ring

theorem edge_small {i j : I} (hs : Hᵀ = H) (B : Basis H) (hp : 0 < part H β)
    (hh : NN (heat H β)) (h : i ≠ j) {a : ℝ} (ha : 0 < a)
    (he : state H β (hop i i) ≤ a^2 ∨ 1 - state H β (hop i i) ≤ a^2) :
    state H β (hop i j) ≤ a := by
  have hu := state_nn hh hp ((step_lower j).2.2)
  have hv := state_nn hh hp ((step_lower j).2.1)
  rw [state_sub,state_one hp] at hu hv
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  rcases he with he|he
  · have hx := state_cross B hp hs (lower i) (lower j) a
    unfold hop at he ⊢
    linarith only [he,hx,mul_nonneg (sq_nonneg a) hu]
  · have hx := state_cross B hp hs (lower i)ᵀ (lower j)ᵀ a
    have hc : lower i * (lower j)ᵀ = (lower j)ᵀ * lower i := by
      rw [upper_eq]; exact (bit_comm h false true).eq
    have ht : state H β ((lower j)ᵀ * lower i) = state H β (hop i j) := by
      simpa only [hop,transpose_mul,transpose_transpose] using state_rev (β := β) hs (hop i j)
    rw [transpose_transpose,transpose_transpose,hc,ht,eq_sub_of_add_eq (anticom i),state_sub,state_one hp] at hx
    unfold hop at he
    linarith only [he,hx,mul_nonneg (sq_nonneg a) hv]

theorem site_small (g : Layout d J t) (hb : 0 ≤ β)
    (B : Basis (ham v μ J)) (i : I) {a : ℝ} (ha : 0 < a)
    (he : Pressure.rho J β i μ v ≤ a^2 ∨ 1 - Pressure.rho J β i μ v ≤ a^2) :
    state (ham v μ J) β ((lower i)ᵀ * fromSite J i) ≤ 4*t*a := by
  rw [fromSite,Finset.mul_sum,state_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (g.weight i) ha.le)
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_smul_comm,state_scale,g.symm i j]
  by_cases h : i = j
  · subst j; simp [g.diag]
  rw [← state_rho] at he
  exact mul_le_mul_of_nonneg_left (edge_small (ham_symm v μ g.symm) B
    (part_pos _ _ g.nn hb) (heat_nn _ _ g.nn hb) h ha he) (g.nn _ _)

def fraction (W t : ℝ) := t / (128*(4*W+5*t+1))
def angle (W t : ℝ) (q : ℕ) := fraction W t / (q+1:ℝ)
def slack (W t : ℝ) (q : ℕ) := angle W t q ^ 2

theorem fraction_pos (hW : 0 < W) (ht : 0 < t) : 0 < fraction W t := by
  unfold fraction; positivity

theorem angle_pos (hW : 0 < W) (ht : 0 < t) (q : ℕ) : 0 < angle W t q := by
  unfold angle; have := fraction_pos hW ht; positivity

theorem slack_pos (hW : 0 < W) (ht : 0 < t) (q : ℕ) : 0 < slack W t q :=
  sq_pos_of_pos (angle_pos hW ht q)

theorem angle_small (hW : 0 < W) (ht : 0 < t) (q : ℕ) : angle W t q ≤ 1/4 := by
  rw [angle,div_le_iff₀ (by positivity),fraction,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (show 0 ≤ 4*W+5*t+1 by positivity)]

theorem slack_small (hW : 0 < W) (ht : 0 < t) (q : ℕ) : slack W t q ≤ 1/2 := by
  unfold slack
  nlinarith [angle_pos hW ht q,angle_small hW ht q]

theorem budget (hW : 0 < W) (ht : 0 < t) (q : ℕ) :
    (2*((q:ℝ)*(4*W+4*t))+2)*(9*t*angle W t q) < t^2 := by
  have he : (2*((q:ℝ)*(4*W+4*t))+2) ≤ 2*(q+1:ℝ)*(4*W+5*t+1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) ht.le]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right he
    (by have := angle_pos hW ht q; positivity)) ?_
  rw [angle,fraction]
  field_simp
  nlinarith

end DirtyBH.FacePin
