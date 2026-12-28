module

public import DirtyBH.Geometry

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Scale

open HC Wire ProbabilityTheory
variable {I : Type} [Fintype I] [DecidableEq I]
  {d : I → I → ℕ} {J : I → I → ℝ} {t W μ β a b : ℝ} {l : ℕ}

variable {v : I → ℝ} {x y : I}

theorem step (g : Layout d J t) (hl : 0 < l) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 ≤ β) (h : near d J t μ β l a v x)
    (hy : l ≤ d x y) (hB : ∀ z, d x z ≤ l → susc (ham v μ J) β z y ≤ b) :
    susc (ham v μ J) β x y ≤ a * b := by
  have hey : y ∉ ball d x l := fun e => hy.not_gt (mem_ball.mp e)
  have hh := integrated_cut v μ g.nn (ball d x l) x y (inside g hl x) hβ
  simp only [hey,↓reduceIte,sub_zero] at hh
  refine ((le_abs_self _).trans hh).trans (cross_sum g hl ht ha hb _ ?_)
  intro i j hi hj he
  obtain ⟨hd,hj⟩ := border g hl h hβ hi hj he
  exact mul_le_mul ((le_div_iff₀' (cost_pos ht hl)).mpr hj) (hB _ hd)
    (susc_nonneg v μ g.nn hβ i y) (div_nonneg ha (cost_pos ht hl).le)

theorem step_time (g : Layout d J t) (hl : 0 < l) (ht : 0 < t) (ha : 0 ≤ a)
    {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) (h : near d J t μ β l a v x) (y : I) :
    |green (ham v μ J) β u x y - (if y ∈ ball d x l then
      green (ham v μ (restrictJ (ball d x l) J)) β u x y else 0)| ≤ a := by
  refine (edge_cut v μ g.nn g.symm (ball d x l) (inside g hl x) hu hb y).trans ?_
  refine le_trans (cross_sum g hl ht ha zero_le_one (fun _ j =>
    susc (ham v μ (restrictJ (ball d x l) J)) β x j) ?_) (mul_one a).le
  intro i j hi hj he
  rw [mul_one]
  exact (le_div_iff₀' (cost_pos ht hl)).mpr (border g hl h (hu.trans hb) hi hj he).2

def miss (d : I → I → ℕ) (J : I → I → ℝ) (t μ β : ℝ) (l : ℕ) (a : ℝ) :=
  {v | ¬tight d J t μ β l a v}

def pairMiss (d : I → I → ℕ) (J : I → I → ℝ) (t μ β : ℝ) (l : ℕ) (a : ℝ) :=
  double (fun x => ball d x l) (fun x => miss (sub d (ball d x l)) (sub J (ball d x l)) t μ β l a)

def clearAt (d : I → I → ℕ) (J : I → I → ℝ) (t μ β : ℝ) (l : ℕ) (a : ℝ)
    (v : I → ℝ) (x : I) := ∀ z, d x z ≤ 7*l → near d J t μ β l a v z

theorem clear_end (g : Layout d J t) (h : v ∉ pairMiss d J t μ β l a)
    (hxy : 16*l ≤ d x y + 1) :
    clearAt d J t μ β l a v x ∨ clearAt d J t μ β l a v y := by
  by_contra! hn
  unfold clearAt at hn
  push Not at hn
  obtain ⟨⟨p,hp,hbad⟩,⟨q,hq,hbad'⟩⟩ := hn
  refine h ⟨p,q,?_,hbad,hbad'⟩
  by_contra hd
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp hd
  have h₁ := mem_ball.mp hz
  have h₂ := mem_ball.mp hz'
  have h₃ := g.tri x p z
  have h₄ := g.tri y q z
  have h₅ := g.tri x z y
  rw [g.sym z y] at h₅
  omega

theorem iterate (g : Layout d J t) (hl : 0 < l) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 ≤ β) (h : clearAt d J t μ β l a v x)
    (hy : 16*l ≤ d x y + 1) (hB : ∀ w z, susc (ham v μ J) β w z ≤ b) :
    susc (ham v μ J) β x y ≤ a^8 * b := by
  suffices ∀ k : ℕ, ∀ z, d x z + k*l ≤ 8*l → susc (ham v μ J) β z y ≤ a^k * b from
    this 8 x (by simp [g.self])
  intro k
  induction k with
  | zero => exact fun z _ => by simpa using hB z y
  | succ k ih =>
    intro z hz
    rw [Nat.succ_mul] at hz
    have hc := h z (by omega)
    rw [pow_succ',mul_assoc]
    refine step g hl ht ha (mul_nonneg (pow_nonneg ha _) hb) hβ hc ?_ ?_
    · have := g.tri x z y; omega
    · exact fun w hw => ih w (by have := g.tri x z w; omega)

theorem upgrade (g : Layout d J t) (hl : 0 < l) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hp : v ∉ pairMiss d J t μ β l a)
    (hB : ∀ w z, susc (ham v μ J) β w z ≤ b) {a' : ℝ}
    (hcost : cost t (16*l) * (a^8*b) ≤ a') : tight d J t μ β (16*l) a' v := by
  intro x y hxy
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (cost_pos ht (by omega : 0 < 16*l)).le) hcost
  rcases clear_end g hp hxy with h|h
  · exact iterate g hl ht ha hb hβ h hxy hB
  · rw [susc_symm (ham_symm v μ g.symm)]
    rw [g.sym] at hxy
    exact iterate g hl ht ha hb hβ h hxy hB

end DirtyBH.Scale
