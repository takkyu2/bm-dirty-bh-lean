module

public import DirtyBH.Resample

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}


def delta (W : ℝ) (i : I) (f : (I → ℝ) → ℝ) :=
  ((∫ v, f (lock i (-W) v) ∂iid I W) - (∫ v, f (lock i W v) ∂iid I W))/(2*W)

def nudge (s : Finset I) (h : ℝ) (v : I → ℝ) (i : I) :=
  if i ∈ s then v i - h else v i

def perturbed (W : ℝ) (s : Finset I) (f : (I → ℝ) → ℝ) (h : ℝ) :=
  ∫ v, f (nudge s h v) ∂iid I W

omit [Fintype I] in
theorem nudge_ct {X : Type} [TopologicalSpace X] {h : X → ℝ} {v : X → I → ℝ}
    (s : Finset I) (hh : Continuous h) (hv : Continuous v) :
    Continuous fun x => nudge s (h x) (v x) := by
  apply continuous_pi
  intro i
  unfold nudge
  by_cases hi : i ∈ s
  · simp only [hi,↓reduceIte]; exact ((continuous_apply i).comp hv).sub hh
  · simp only [hi,↓reduceIte]; exact (continuous_apply i).comp hv

omit [Fintype I] in
theorem nudge_lock {s : Finset I} {i : I} (hi : i ∉ s) (x h : ℝ) (v : I → ℝ) :
    nudge s h (lock i x v) = lock i x (nudge s h v) ∧
    nudge (insert i s) h (lock i x v) = lock i (x-h) (nudge s h v) := by
  constructor <;> funext j <;> by_cases e : j = i <;> simp [nudge,lock,e,hi]

theorem one_axis (hW : 0 < W) {s : Finset I} {i : I} (hi : i ∉ s)
    {f : (I → ℝ) → ℝ} (hf : Continuous f) :
    HasDerivAt (fun h => perturbed W (insert i s) f h - perturbed W s f h) (delta W i f) 0 := by
  let F := fun (h x : ℝ) (v : I → ℝ) => f (lock i x (nudge s h v))
  let g := fun h x => ∫ v, F h x v ∂iid I W
  have hc : Continuous (Function.uncurry g) := by
    refine param_iid hW (f := fun (z : ℝ × ℝ) v => F z.1 z.2 v) ?_
    exact hf.comp ((nudge_ct s (continuous_fst.fst) continuous_snd).update i continuous_fst.snd)
  have hd := (span_deriv W g hc).div_const (2*W)
  have hz (x : ℝ) : g 0 x = ∫ v, f (lock i x v) ∂iid I W := by
    have hi' (v : I → ℝ) : nudge s 0 v = v := by funext j; simp [nudge]
    simp only [g,F,hi']
  rw [hz,hz] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
  have hP (s : Finset I) : perturbed W s f h =
      (∫ x in (-W)..W, ∫ v, f (nudge s h (lock i x v)) ∂iid I W) / (2*W) :=
    integrate_lock hW i (hf.comp (nudge_ct s continuous_const continuous_id))
  dsimp only
  rw [hP,hP,← sub_div]
  simp only [g,F,(nudge_lock hi _ _ _).1,(nudge_lock hi _ _ _).2]

theorem axes (hW : 0 < W) (s : Finset I) {f : (I → ℝ) → ℝ} (hf : Continuous f) :
    HasDerivAt (perturbed W s f) (∑ i ∈ s, delta W i f) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    have he : perturbed W ∅ f = fun _ => ∫ v, f v ∂iid I W := by
      ext r
      have h (v : I → ℝ) : nudge ∅ r v = v := by funext i; simp [nudge]
      simp only [perturbed,h]
    rw [he,sum_empty]
    exact hasDerivAt_const _ _
  | @insert i s h ih =>
    rw [sum_insert h]
    have he := (one_axis hW h hf).add ih
    simpa only [← Pi.sub_def,sub_add_cancel] using he

theorem face_rule (hW : 0 < W) {f : ℝ → (I → ℝ) → ℝ}
    (hf : Continuous (f μ)) (he : ∀ h v, f (μ+h) v = f μ (v + fun _ => -h)) :
    HasDerivAt (fun r => ∫ v, f r v ∂iid I W) (∑ i, delta W i (f μ)) μ := by
  have h := axes hW univ hf
  have hx : ∀ x, perturbed W univ (f μ) (x-μ) = ∫ v, f x v ∂iid I W := by
    intro x
    have h₀ (v : I → ℝ) : nudge univ (x-μ) v = v + (fun _ => -(x-μ)) := by
      ext i; simp [nudge,sub_eq_add_neg]
    have hh (v : I → ℝ) := he (x-μ) v
    simp only [add_sub_cancel] at hh
    simp only [perturbed,h₀,hh]
  have h' : HasDerivAt (perturbed W univ (f μ)) (∑ i, delta W i (f μ)) (μ-μ) := by
    simpa using h
  have hh := h'.comp (h := fun x => x-μ) μ ((hasDerivAt_id' μ).sub_const μ)
  simpa only [Function.comp_def,hx,mul_one] using hh

def rho (J : I → I → ℝ) (β : ℝ) (x : I) (μ : ℝ) (v : I → ℝ) :=
  green (ham v μ J) β β x x

def m (W : ℝ) (J : I → I → ℝ) (β : ℝ) (x : I) (μ : ℝ) :=
  ∫ v, rho J β x μ v ∂iid I W

def dm (W : ℝ) (J : I → I → ℝ) (β : ℝ) (x : I) (μ : ℝ) :=
  ∑ i, delta W i (rho J β x μ)

theorem m_deriv (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ β) (x : I) (μ : ℝ) :
    HasDerivAt (m W J β x) (dm W J β x μ) μ := by
  refine face_rule (f := rho J β x) hW (green_ct μ β hJ hb x x) ?_
  intro h v
  rw [rho,rho,shift_pot,sub_neg_eq_add]

end DirtyBH.Pressure
