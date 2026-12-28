module

public import DirtyBH.SquareBound

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Band Real
variable {τ c K B s v u z : ℝ} {k n m L : ℕ}

/-- The constants for a fixed chemical potential and spectral centre. -/
structure Fixed (W μ t τ c K B s v : ℝ) (k : ℕ) : Prop where
  hw : Interior W μ t τ
  core : WideCore t τ k
  pos : 0 < c
  see : 32*c*coreCost t (4*W) (2*k) (cap (k+1)) ≤ 1
  large : 3 ≤ K
  shift : 110 ≤ K*(32*c)
  reserve : 1 ≤ B
  loss : exp (-B) ≤ c
  centre : s*exp v = log 2
  sp : 0 < s

theorem fixed_exists (hw : Interior W μ t τ) (hs : 0 < s) :
    ∃ c K B v k, Fixed W μ t τ c K B s v k := by
  obtain ⟨k,hk⟩ := wide_exists hw.ht hw.pos
  have hW := hw.width
  have hr := coreCost_pos hw.ht (show 0 < 4*W by positivity) (2*k) (cap (k+1))
  let c := 1/(32*coreCost t (4*W) (2*k) (cap (k+1)))
  have hc : 0 < c := by unfold c; positivity
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨c,max 3 (110/(32*c)),max 1 (-log c),log (log 2/s),k,
    hw,hk,hc,?_,le_max_left _ _,?_,le_max_left _ _,?_,?_,hs⟩
  · unfold c
    field_simp
    exact le_rfl
  · exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  · rw [← log_le_log_iff (exp_pos _) hc,log_exp]
    linarith only [le_max_right (1:ℝ) (-log c)]
  · rw [exp_log (by positivity)]
    field_simp

/-- The two large variables are the log frequency u and the allowed
exponential loss z. -/
structure Fine (n : ℕ) (u z : ℝ) : Prop where
  big : 10000 ≤ (n:ℝ)
  gap : 10000*n ≤ z
  tiny : 1000*z ≤ u
  time : u ≤ exp (2*n)

theorem Fine.npos (x : Fine n u z) : 0 < (n:ℝ) := by linarith only [x.big]
theorem Fine.zpos (x : Fine n u z) : 0 < z := by linarith only [x.gap,x.big]
theorem Fine.upos (x : Fine n u z) : 0 < u := by linarith only [x.tiny,x.zpos]

structure Sweep (W μ t τ c K B s v : ℝ) (k n : ℕ) (u z : ℝ) : Prop
    extends Fixed W μ t τ c K B s v k, Fine n u z where
  work : 2*K+1 ≤ n
  scale : B ≤ n
  above : v ≤ n
  below : -(n:ℝ) ≤ v
  freq : -(n:ℝ) ≤ log s
  cost : log (coreCost t (4*W) (2*k) (cap (k+1)) *
    (coreCost t (4*W) (2*k) (cap (k+1))+1)) ≤ n
  slope : log (W+|μ|+4*t) ≤ n
  hop : log t ≤ n
  hop' : -(n:ℝ) ≤ log t
  width : log W ≤ n
  width' : -(n:ℝ) ≤ log W
  toll : -(n:ℝ) ≤ log τ

theorem logBound {r : ℝ} (hr : 0 < r) : log r ≤ r := (log_le_sub_one_of_pos hr).trans
  (by linarith)

theorem Sweep.cost' (x : Sweep W μ t τ c K B s v k n u z) : -(n:ℝ) ≤ log c := by
  have h := log_le_log (exp_pos _) x.loss
  rw [log_exp] at h
  linarith only [h,x.scale]

theorem Sweep.bpos (x : Sweep W μ t τ c K B s v k n u z) : 0 < B := by
  linarith only [x.reserve]

theorem Sweep.kpos (x : Sweep W μ t τ c K B s v k n u z) : 0 < K := by
  linarith only [x.large]

theorem Fixed.eventually (f : Fixed W μ t τ c K B s v k) :
    ∀ᶠ n in atTop, ∀ u z, Fine n u z → Sweep W μ t τ c K B s v k n u z := by
  have hb (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)
  let D := coreCost t (4*W) (2*k) (cap (k+1))
  filter_upwards [hb (2*K+1),hb B,hb v,hb (-v),hb (-log s),hb (log (D*(D+1))),
    hb (log (W+|μ|+4*t)),hb (log t),hb (-log t),hb (log W),hb (-log W),hb (-log τ)]
    with n a b d e g h i j l o p q u z x
  exact ⟨f,x,a,b,d,neg_le.mp e,neg_le.mp g,h,i,j,neg_le.mp l,o,neg_le.mp p,neg_le.mp q⟩

end DirtyBH.Res
