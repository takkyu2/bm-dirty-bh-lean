module

public import DirtyBH.BondMean

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Mobility

open HC Wire Scale Pressure Optics Neutral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {u s : ℝ} {d : I → I → ℕ} {v : I → ℝ}

variable {L N : ℕ}

def ray (a : Bool) : Site := if a then (0,1) else (1,0)

def along (a : Bool) (k : ℕ) (hl : k < L) : Torus L :=
  let i : Fin L := ⟨0,by omega⟩
  let j : Fin L := ⟨k,hl⟩
  if a then (i,j) else (j,i)

theorem ray_len (a : Bool) {k : ℕ} (h : 2*k < L) :
    radius (along a 0 (by omega : 0 < L)) (along a k (by omega : k < L)) = k := by
  cases a <;> simp [along,radius,circ] <;> omega

theorem ray_step (a : Bool) (t : ℝ) {k : ℕ} (h : k+1 < L) (hl : 2 < L) :
    let x := along a k (by omega : k < L)
    let y := along a (k+1) h
    x ≠ y ∧ bond t x y = t ∧ shift x (ray a) = y := by
  dsimp only
  refine ⟨?_,?_,shift_eq ?_⟩
  · cases a <;> simp [along]
  · cases a <;> simp [along,bond,circ] <;> omega
  · cases a <;> simp [along,ray,disp,offset] <;> split_ifs <;> omega

theorem ray_mem (a : Bool) {m : ℕ} (hm : 2 ≤ m) : ray a ∈ frame m := by
  cases a <;> simp [ray,frame_mem] <;> omega

theorem cold_dia_le (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (μ : ℝ)
    (a : Bool) : t * zeroObs W t μ 0 true 0 0 (ray a) ≤ coldDia W t μ a := by
  let f l := gridBond t 0 l * increment a 0 l *
    (increment a 0 l * zeroObs W t μ 0 true 0 0 l)
  have h (l : Site) : 0 ≤ f l := by
    have hg : 0 ≤ gridBond t 0 l := by unfold gridBond; split <;> linarith
    have hn := body_nn hW ht ht' μ l
    exact (mul_nonneg (mul_nonneg hg (sq_nonneg (increment a 0 l))) hn).trans_eq
      (by unfold f; ring)
  have hh : f (ray a) = t * zeroObs W t μ 0 true 0 0 (ray a) := by
    cases a <;> norm_num [f,gridBond,increment,lin,ray]
  rw [← hh]
  exact single_le_sum (f := f) (fun l _ => h l) (ray_mem a le_rfl)

def bill (W t u z : ℝ) := (1/u+t)*z + 8*t*lip W t*u

theorem chain (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hu : 0 < u) (hb : u ≤ β) (a : Bool) (hn : 41 ≤ N) (hL : 4*len (N+1) < L)
    (k : ℕ) (hk : 1 ≤ k) (hl : k < L) :
    t * mismatch W (bond t) β μ (along a 0 (by omega : 0 < L)) (along a k hl) ≤
      k * bill W t u (bulkObs W t μ β 0 true 0 0 (ray a) + 27 * eps N) := by
  let g := torus (L := L) ht.le
  let b := bill W t u (bulkObs W t μ β 0 true 0 0 (ray a) + 27 * eps N)
  have hN : 2 ≤ len N := by
    change 2 ≤ 16^N
    exact le_trans (by decide : 2 ≤ (16:ℕ)^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have he (j : ℕ) (hj : j+1 < L) :
      t * mismatch W (bond t) β μ (along a j (by omega : j < L)) (along a (j+1) hj) ≤ b := by
    have hs := ray_step a t hj (by rw [len_succ] at hL; omega)
    have hh := hop_avg_est hW ht ht' μ (hu.le.trans hb) (along a j (by omega : j < L)) hn
      (ray_mem a hN) hL
    rw [hs.2.2] at hh
    unfold b bill
    exact (mismatch_edge g hW ht μ hu hb hs.1 hs.2.1).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hh).2])
        (by positivity : (0:ℝ) ≤ 1/u+t)) _)
  induction k,hk using Nat.le_induction with
  | base => rw [Nat.cast_one,one_mul]; exact he 0 hl
  | succ k hk ih =>
    have hd := mismatch_triangle g hW (hu.le.trans hb) μ (along a 0 (by omega : 0 < L))
      (along a k (by omega : k < L)) (along a (k+1) hl)
    refine (mul_le_mul_of_nonneg_left hd ht.le).trans ?_
    rw [mul_add,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (by omega) he) (he k hl)

end DirtyBH.Mobility
