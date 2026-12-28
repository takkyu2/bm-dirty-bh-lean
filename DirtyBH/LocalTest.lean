module

public import DirtyBH.Track
public import DirtyBH.ScalarCut

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {d : I → I → ℕ} {x y : I}

abbrev Tag (I : Type) := I × Bool

def scope (d : I → I → ℕ) (i : Tag I) := ball d i.1 (if i.2 then 26 else 3)

def hit (d : I → I → ℕ) (J : I → I → ℝ) (W μ : ℝ) (i : Tag I) : Set (I → ℝ) :=
  if i.2 then {v | high J (ball d i.1 26) i.1 (energy W μ v)}
  else {v | obstacle J (energy W μ v) i.1}

def chance (i : Tag I) : ℝ := if i.2 then (2^23:ℝ)⁻¹ else 0.000057

def price (i : Tag I) : ℝ := if i.2 then 2 else 1

def rad (i : Tag I) : ℕ := if i.2 then 53 else 30

def touch (d : I → I → ℕ) (i j : Tag I) : Prop :=
  d i.1 j.1 ≤ rad i + rad j + 1

theorem hit_reads (g : Layout d J t) (i : Tag I) :
    Reads (scope d i) (hit d J W μ i) := by
  intro v w h
  unfold hit
  split
  · next hi =>
    simp only [scope,hi,ite_true] at h
    simp only [Set.mem_ofPred_eq,high,shadow]
    rw [solve_congr (u' := energy W μ w) (fun j hj => by
      simp only [energy,h j hj])]
  · next hi =>
    simp only [scope,hi,Bool.false_eq_true,ite_false] at h
    have he : burden J (energy W μ v) i.1 = burden J (energy W μ w) i.1 := by
      unfold burden
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hl := g.edge _ _ (mem_mates.mp hj)
      rw [show energy W μ v j = energy W μ w j by
        simp only [energy,h j (mem_ball.mpr (by omega))]]
      unfold side
      congr 2
      refine sum_congr rfl fun k hk => ?_
      have hk' := g.edge _ _ (mem_mates.mp (mem_of_mem_erase hk))
      have := g.tri i.1 j k
      simp only [energy,h k (mem_ball.mpr (by omega))]
    simp only [Set.mem_ofPred_eq,obstacle,he]
    simp only [energy,h _ (inside g (by decide : 0 < 3) i.1)]

theorem hit_meas (i : Tag I) : MeasurableSet (hit d J W μ i) := by
  unfold hit
  split
  · unfold high shadow
    exact measurableSet_lt measurable_const ((solve_meas ..).comp energy_ct.measurable)
  · unfold obstacle burden side risk weight energy level
    apply measurableSet_le <;> fun_prop

def Slopes (d : I → I → ℕ) (J : I → I → ℝ) :=
  ∀ x, ∃ w, Tilt J (ball d x 26) x w

theorem hit_prob (g : Layout d J t) (hw : Sparse J) (hs : Slopes d J)
    (hW : 0 < W) (i : Tag I) :
    (iid I W).real (hit d J W μ i) ≤ chance i := by
  unfold hit chance
  split
  · obtain ⟨w,h⟩ := hs i.1
    exact h.high_prob hW (inside g (by norm_num) _)
  · exact obstacle_prob hW hw _

end DirtyBH.Barrier
