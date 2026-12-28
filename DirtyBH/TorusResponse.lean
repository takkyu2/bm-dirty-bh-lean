module

public import DirtyBH.Axis

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


theorem twist_eq (ht : 0 < t) (hb : 0 < β) (μ : ℝ) (a : Bool) (ω : Site → ℝ) (L : ℕ) :
    helicity t μ β a ω L = transverse t μ β a 0 ω L := by
  have hp : 0 < part (periodic t μ (window L ω)) β := part_pos (window L ω) μ (torus ht.le).nn hb.le
  rw [helicity,twist,(static_identity _ _ _ hb hp).deriv,static_scale,static,transverse]
  simp only [zero_mul,Real.cos_zero,mul_one,paired_right (periodic t μ (window L ω)) β _
    (bond t) (direction a)]

def rowPair (H : Mat (Torus L)) (t β u : ℝ) (a : Bool) (B : Torus L → Torus L → Torus L → ℝ)
    (k l : Torus L) :=
  bond t k l * direction a k l * paired H β u (flow (bond t) (B k)) (hop k l)

def liftGrad (a : Bool) (k : Torus L) := grad (gauge a k)

theorem rowPair_ct (H : Mat (Torus L)) (t β : ℝ) (a : Bool)
    (B : Torus L → Torus L → Torus L → ℝ) (k l : Torus L) :
    Continuous fun u => rowPair H t β u a B k l :=
  continuous_const.mul (paired_ct _ _ _ _)

theorem ward_sum (v : Torus L → ℝ) (t μ β : ℝ) (a : Bool) :
    let H := periodic t μ v
    (∫ u in (0:ℝ)..β, ∑ k, ∑ l, rowPair H t β u a (liftGrad a) k l) =
      -contact H β (bond t) (direction a) (direction a) := by
  intro H
  have hi (k l : Torus L) := (rowPair_ct H t β a (liftGrad a) k l).intervalIntegrable 0 β
    (μ := volume)
  have hj (k : Torus L) := (continuous_finsetSum univ
    fun l _ => rowPair_ct H t β a (liftGrad a) k l).intervalIntegrable 0 β (μ := volume)
  rw [intervalIntegral.integral_finsetSum (f := fun k u => ∑ l, rowPair H t β u a (liftGrad a) k l)
    (fun k _ => hj k),contact_sum]
  simp only [← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_finsetSum (f := fun l u => rowPair H t β u a (liftGrad a) k l)
    (fun l _ => hi k l)]
  apply sum_congr rfl
  intro l _
  simp only [H,periodic,rowPair,liftGrad,intervalIntegral.integral_const_mul,
    ward v μ β (bond t) (gauge a k) k l,gauge_at]
  ring

def contraction (H : Mat (Torus L)) (t β u : ℝ) (a : Bool)
    (B : Torus L → Torus L → Torus L → ℝ) :=
  ∑ k, ∑ l, bond t k l * direction a k l *
    ∑ i, ∑ j, bond t i j * B k i j * link H β u i j k l

theorem contraction_ct (H : Mat (Torus L)) (t β : ℝ) (a : Bool)
    (B : Torus L → Torus L → Torus L → ℝ) :
    Continuous fun u => contraction H t β u a B :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (link_ct H _ _ _ _ _))

theorem response_repr (ht : 0 < t) (μ β : ℝ) (a : Bool) (p : ℝ) (ω : Site → ℝ) (L : ℕ) :
    let H := periodic t μ (window L ω)
    transverse t μ β a p ω L =
      (∫ u in (0:ℝ)..β, contraction H t β u a (probe a p - liftGrad a))/(L:ℝ)^2 := by
  intro H
  have hs : Hᵀ = H := ham_symm _ _ (torus ht.le).symm
  let F := fun (B : Torus L → Torus L → Torus L → ℝ) u => ∑ k, ∑ l, rowPair H t β u a B k l
  have hc B : Continuous (F B) := continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => rowPair_ct H t β a B _ _
  have hi (u : ℝ) : contraction H t β u a (probe a p - liftGrad a) =
      F (probe a p) u - F (liftGrad a) u := by
    simp only [F,rowPair,contraction,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]
    have h₁ (k l) := pair_link hs β u _ _ (probe_skew t a p k) k l
    have h₂ (k l) := pair_link hs β u _ (liftGrad a k) (grad_skew t (gauge a k)) k l
    simp only [h₁,h₂]
  simp_rw [hi]
  rw [intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _)
    ((hc _).intervalIntegrable _ _)]
  have hw : (∫ u in (0:ℝ)..β, F (liftGrad a) u) = -contact H β (bond t) (direction a) (direction a) :=
    ward_sum _ t μ β a
  rw [hw,sub_neg_eq_add,add_comm]
  rfl

end DirtyBH.Optics
