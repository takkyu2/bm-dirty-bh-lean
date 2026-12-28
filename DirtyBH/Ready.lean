module

public import DirtyBH.Equipped

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {B : Basis H} {i i' j k l : Conf I} {q b δ p a c z T ε ζ : ℝ}

theorem First.eq_of_stays (h : First B q i) (g : First B q i') (hb : 0 < b)
    (hs : stays B i b) : i' = i := by
  by_contra he
  linarith only [g.low i h.sector,hb,hs _ he (g.sector.trans h.sector.symm)]

variable {J₀ : I → I → ℝ} {dist : I → I → ℕ} {v v' : I → ℝ} {n : ℕ} {x y : I}

theorem equipped.ready (u : equipped (ham v μ J₀) x y v' q b a z c)
    (hs : Shield dist v μ t J J₀ n) (hr : Resolution I t b δ p n)
    (s : Precision p T c ζ ε) (ha : 2*δ ≤ a) (hf : 2*b ≤ z)
    (B : Basis (ham v μ J)) : Res.ready B y q b a δ c := by
  obtain ⟨C,Q,rfl,rfl,rfl,rfl,-,hy⟩ := u
  exact (hs.accurate Q hr B).prepare s ha hf hy

def resolveAt (μ : ℝ) (hs : ∀ i j, J i j = J j i) (v : I → ℝ) : Basis (ham v μ J) :=
  Classical.choice (resolved (ham_symm v μ hs) (charge_ham v μ J))

omit [Fintype I] in
theorem adjust_zero (v : I → ℝ) (x : I) : adjust v x 0 = v := by simp [adjust]

theorem adjusted_series (D : ∀ v, Basis (ham v μ J)) (x : I) (v : I → ℝ)
    (hi : First (D v) q i) (hj : Next (D v) (q+1) j k) (hl : First (D v) (q+2) l)
    (hb : 0 < b) (h₀ : stays (D v) i b) (h₁ : stays (D v) j b) :
    let E := fun z => D (adjust v x z)
    ∃ i' j' k' l', Series E q i' j' k' l' ∧ transfer E i' j' x 0 = |source (D v) x i j| := by
  obtain ⟨i',j',k',l',s⟩ := make_series (fun z => D (adjust v x z)) hi hj hl
  refine ⟨i',j',k',l',s,?_⟩
  have h₀' := s.zero 0
  have h₁' := (s.one 0).toFirst
  change First (D (adjust v x 0)) q (i' 0) at h₀'
  change First (D (adjust v x 0)) (q+1) (j' 0) at h₁'
  rw [adjust_zero] at h₀' h₁'
  change |source (D (adjust v x 0)) x (i' 0) (j' 0)| = _
  rw [adjust_zero,hi.eq_of_stays h₀' hb h₀,hj.toFirst.eq_of_stays h₁' hb h₁]

end DirtyBH.Res
