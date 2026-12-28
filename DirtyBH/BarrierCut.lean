module

public import DirtyBH.Basin
public import DirtyBH.FullSusc

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Barrier

open HC Wire Scale
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {d : I → I → ℕ} {v : I → ℝ} {x y z z' : I} {S : Finset (Tag I)}
  {k : Tag I} {M : ℝ}

theorem safe_tests (g : Layout d J t) (hv : Cover d J W μ v S)
    (hz : Safe d x y S z) :
    (∀ i ∈ ball d z 26, ¬obstacle J (energy W μ v) i) ∧
      ¬high J (ball d z 26) z (energy W μ v) := by
  constructor
  · intro i hi hh
    have hh' : v ∈ hit d J W μ (i,false) := by simpa [hit] using hh
    obtain ⟨j,hj,_,he⟩ := hv.catches _ hh'
    obtain ⟨l,hl,hl'⟩ := not_disjoint_iff.mp he
    have ha := hz.2.2 _ hj
    have hb := mem_ball.mp hi
    have hc : d i l < 3 := by simpa [scope] using hl
    have hd := g.tri z i l
    have hf := g.tri z l j.1
    rw [g.sym l _] at hf
    rw [scope,mem_ball] at hl'
    unfold rad at ha
    split_ifs at ha hl' <;> omega
  · intro hh
    have hh' : v ∈ hit d J W μ (z,true) := by simpa [hit] using hh
    obtain ⟨j,hj,ht,he⟩ := hv.catches _ hh'
    obtain ⟨l,hl,hl'⟩ := not_disjoint_iff.mp he
    have ha := hz.2.2 _ hj
    have hb := g.tri z l j.1
    rw [g.sym l _] at hb
    have he := ht rfl
    simp only [scope,mem_ball,rad,he,ite_true] at hl hl' ha
    omega

theorem safe_value (g : Layout d J t) (hw : Sparse J) (hb : 0 ≤ β)
    (hW : 0 < W) (ht : t ≤ W/850) (hJ : ∀ i j, J i j ≤ t)
    (hM : 0 < M) (hm : ∀ i j, susc (ham v μ J) β i j ≤ M)
    (hv : Cover d J W μ v S) (hz : Safe d x y S z) :
    let H := ham v μ J
    susc H β x z ≤ (2^140:ℝ)⁻¹*M ∧ susc H β z y ≤ (2^140:ℝ)⁻¹*M := by
  dsimp only
  obtain ⟨hs,hh⟩ := safe_tests g hv hz
  rw [susc_symm (ham_symm v μ g.symm) β x z]
  have h := fun {a} => shield_value (y := a) g hw hb hW ht hJ hM hm (inside g (by decide : 0 < 26) z)
  exact ⟨h (by rw [mem_ball,g.sym]; exact hz.1.not_gt) hs hh,
    h (by rw [mem_ball,g.sym]; exact hz.2.1.not_gt) hs hh⟩

theorem barrier_cut (g : Layout d J t) (hw : Sparse J) (hb : 0 ≤ β)
    (hW : 0 < W) (ht : t ≤ W/850) (hJ : ∀ i j, J i j ≤ t)
    (hM : 0 < M) (hm : ∀ i j, susc (ham v μ J) β i j ≤ M)
    (hn : v ∉ longRoute d J W μ) (hxy : 32768 ≤ d x y + 1) :
    susc (ham v μ J) β x y ≤
      Fintype.card I * (4*t) * ((2^140:ℝ)⁻¹*M)^2 := by
  obtain ⟨S,hv⟩ := cover_exists g W μ v
  have hx : x ∈ basin d x S := mem_basin.mpr (.inl (by rw [g.self]; decide))
  have hy : y ∉ basin d x S := by
    intro h
    have := basin_far g hv hn hxy h
    rw [g.self] at this
    omega
  let r := (2^140:ℝ)⁻¹*M
  have hs (i j : I) (he : J i j ≠ 0) (ha : across (basin d x S) i j) :
      Safe d x y S i ∧ Safe d x y S j := by
    have h := g.edge i j he
    rcases ha with ⟨hi,hj⟩|⟨hi,hj⟩
    · exact safe_edge g hv hn hxy hi hj h
    · rw [g.sym] at h
      exact (safe_edge g hv hn hxy hj hi h).symm
  refine (full_susc v μ g.nn hx hy hb).trans ?_
  rw [sum_comm]
  refine le_trans (b := ∑ _ : I, 4*t*r^2) (sum_le_sum fun j _ => ?_) ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (g.weight j) (sq_nonneg r))
    rw [Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    split
    · next ha =>
      by_cases he : J i j = 0
      · simp [he]
      obtain ⟨hi,hj⟩ := hs i j he ha
      have h := fun {z} => safe_value (x := x) (y := y) (z := z) g hw hb hW ht hJ hM hm hv
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h hj).1 (h hi).2
        (susc_nonneg v μ g.nn hb i y) (by unfold r; positivity)) (g.nn _ _)
    · exact mul_nonneg (g.nn _ _) (sq_nonneg _)
  · rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc]

end DirtyBH.Barrier
