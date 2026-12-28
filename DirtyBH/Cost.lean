module

public import DirtyBH.SourceWeights

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {i j : Conf I} {B : Basis H} {v : I → ℝ} {x : I} {d L u : ℝ}

theorem Cross.timelines (h : Cross B i j) (x : I) (u : ℝ) :
    let e := above B (B.e i)
    let T := hot0 H (B.e i) u
    let ρ := source B x i j
    atTime (univ.erase j) e (plusW B x i j) u = qPlus B T x i j - density B x j * ρ ∧
    atTime (univ.erase i) e (minusW B x i j) u = qMinus B T x i j - density B x i * ρ ∧
    atTime (univ.erase j) e (sourceW B x i) u = greens B T x i - ρ^2 := by
  have hj : above B (B.e i) j = 0 := sub_eq_zero.mpr h.eq
  have hi : above B (B.e i) i = 0 := sub_self _
  dsimp only
  rw [atTime_sub _ _ _ _ hj,atTime_sub _ _ _ _ hi,atTime_sub _ _ _ _ hj,
    qPlus_sum,qMinus_sum,greens_sum]
  exact ⟨rfl,rfl,rfl⟩

theorem approx_alg {p m g x y ρ : ℝ} (h : ρ ≠ 0)
    (hp : |p/ρ-g| ≤ (x+y+ρ^2)/2) (hm : |m/ρ| ≤ x+y) :
    |(p-y*ρ+(m-x*ρ))/ρ - (g-ρ^2)| ≤ 3*(x+y+ρ^2) := by
  rw [show (p-y*ρ+(m-x*ρ))/ρ = p/ρ-y+m/ρ-x by field_simp; ring,abs_le]
  constructor <;> linarith only [(abs_le.mp hp).1,(abs_le.mp hp).2,(abs_le.mp hm).1,
    (abs_le.mp hm).2,sq_nonneg ρ]

theorem integral_err {p m g : ℝ → ℝ} {M ρ : ℝ} (hp : Continuous p) (hm : Continuous m)
    (hg : Continuous g) (hl : 0 ≤ L) (h : ∀ u, 0 ≤ u → |(p u+m u)/ρ - g u| ≤ M) :
    |((∫ u in (0:ℝ)..L, p u)+(∫ u in (0:ℝ)..L, m u))/ρ - (∫ u in (0:ℝ)..L, g u)| ≤
      L*M := by
  have hi : Continuous (fun u => (p u + m u)/ρ) := (hp.add hm).div_const ρ
  rw [← intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
    ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  exact (intervalIntegral.abs_integral_le_integral_abs hl).trans
    ((intervalIntegral.integral_mono_on hl ((hi.sub hg).abs.intervalIntegrable _ _)
      intervalIntegrable_const (fun u hu => h u hu.1)).trans_eq (by
        rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]))

theorem cut_err {p m g P M A r ρ c : ℝ}
    (hp : |p-P| ≤ r) (hm : |m-M| ≤ r) (hg : |g-A| ≤ r)
    (h : |(P+M)/ρ - A| ≤ c) : |(p+m)/ρ - g| ≤ c + 2*r/|ρ| + r := by
  have hh : |(p-P+(m-M))/ρ| ≤ 2*r/|ρ| := by
    rw [abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    linarith only [hp,hm,abs_add_le (p-P) (m-M)]
  rw [show (p+m)/ρ - g = (P+M)/ρ - A + (p-P+(m-M))/ρ + -(g-A) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h hh)) ((abs_neg _).le.trans hg))

def slopeCost (B : Basis H) (x : I) (i j : Conf I) :=
  let e := above B (B.e i)
  (integralCost (univ.erase j) e (plusW B x i j) +
    integralCost (univ.erase i) e (minusW B x i j))/source B x i j

def susceptibility (B : Basis H) (x : I) (i j : Conf I) :=
  integralCost (univ.erase j) (above B (B.e i)) (sourceW B x i)

theorem Cross.cost {B : Basis (ham v μ J)} (h : Cross B i j) (hJ : ∀ i j, 0 ≤ J i j)
    (hi : stays B i d) (hj : stays B j d) (hd : 0 < d) (hl : 0 ≤ L)
    (hp : source B x i j ≠ 0) :
    let ρ := source B x i j
    let m := density B x i + density B x j
    |slopeCost B x i j - susceptibility B x i j| ≤
      L*(3*(m+ρ^2)) + 2*(Real.exp (-L*d)/d)/|ρ| + Real.exp (-L*d)/d := by
  obtain ⟨ha,hb,hc⟩ := h.weights hi hj x
  refine cut_err (ha.residual hd hl) (hb.residual hd hl) (hc.residual hd hl)
    (integral_err (atTime_ct _ _ _) (atTime_ct _ _ _) (atTime_ct _ _ _) hl ?_)
  intro u hu
  obtain ⟨h₁,h₂,h₃⟩ := h.timelines x u
  rw [h₁,h₂,h₃]
  obtain ⟨h₄,h₅⟩ := h.relative hJ x hp hu
  exact approx_alg hp h₄ h₅

end DirtyBH.Res
