module

public import DirtyBH.Shell

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Pressure

open HC Wire Scale
variable {σ : ℝ}
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}



open ProbabilityTheory

variable {d : I → I → ℕ}

def fluct (W : ℝ) (J : I → I → ℝ) (β σ μ : ℝ) (x : I) (v : I → ℝ) :=
  siteG J β σ x μ v - integralG W J β σ x μ

theorem fluct_ct (W μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ σ) (hb : σ ≤ β) (x : I) :
    Continuous (fluct W J β σ μ x) :=
  (green_ct μ σ hJ (hu.trans hb) x x).sub continuous_const

theorem fluct_bound (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) (x : I) (v : I → ℝ) :
    |fluct W J β σ μ x v| ≤ 1 := by
  let _ := iid_prob (I := I) hW
  have h : integralG W J β σ x μ ∈ Set.Icc (0:ℝ) 1 := avg_unit (iid_int hW (green_ct μ σ hJ (hu.trans hb) x x))
    (fun v => green_range v μ hJ hs hu hb x x)
  have h' := green_range v μ hJ hs hu hb x x
  rw [fluct,siteG,abs_le]
  constructor <;> linarith [h.1,h.2,h'.1,h'.2]

theorem fluct_zero (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) (x : I) :
    (∫ v, fluct W J β σ μ x v ∂iid I W) = 0 := by
  let _ := iid_prob (I := I) hW
  have hi : Integrable (siteG J β σ x μ) (iid I W) := iid_int hW (green_ct μ σ hJ (hu.trans hb) x x)
  unfold fluct
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,integralG,sub_self]

theorem fluct_local (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ σ) (hb : σ ≤ β)
    (W μ : ℝ) {D : Finset I} {x : I} (hx : x ∈ D) :
    ∃ f : (D → ℝ) → ℝ, Continuous f ∧ fluct W (restrictJ D J) β σ μ x = f ∘ draw D := by
  let y : D := ⟨x,hx⟩
  have hd (i j : D) : 0 ≤ Scale.sub J D i j := hJ _ _
  refine ⟨fun v => siteG (Scale.sub J D) β σ y μ v - integralG W (restrictJ D J) β σ x μ,
    (green_ct μ σ hd (hu.trans hb) y y).sub continuous_const,?_⟩
  have hD : ∀ i, i ∈ D ↔ i ∈ Set.range (Subtype.val : D → I) :=
    fun i => ⟨fun hi => ⟨⟨i,hi⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.2⟩
  ext v
  exact congrArg (· - integralG W (restrictJ D J) β σ x μ)
    ((Block.embedding v μ J Subtype.val_injective hD (hu.trans hb) y y).1 σ)

theorem cov_zero (hW : 0 < W) (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ σ) (hb : σ ≤ β)
    (μ : ℝ) {D E : Finset I} {x y : I} (hx : x ∈ D) (hy : y ∈ E) (h : Disjoint D E) :
    (∫ v, fluct W (restrictJ D J) β σ μ x v * fluct W (restrictJ E J) β σ μ y v ∂iid I W) = 0 := by
  have hi : IndepFun (draw D) (draw E) (iid I W) :=
    (independent hW).indepFun_finset D E h (fun i => measurable_pi_apply i)
  have hf : IndepFun (fluct W (restrictJ D J) β σ μ x) (fluct W (restrictJ E J) β σ μ y)
      (iid I W) := by
    obtain ⟨f,hf,ef⟩ := fluct_local hJ hu hb W μ hx
    obtain ⟨g,hg,eg⟩ := fluct_local hJ hu hb W μ hy
    rw [ef,eg]
    exact hi.comp hf.measurable hg.measurable
  rw [hf.integral_fun_mul_eq_mul_integral
      (fluct_ct W μ (nonneg_restrict D hJ) hu hb x).aestronglyMeasurable
      (fluct_ct W μ (nonneg_restrict E hJ) hu hb y).aestronglyMeasurable,
    fluct_zero hW (nonneg_restrict D hJ) hu hb μ x,zero_mul]

theorem mean_fluct (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) (n : ℕ) (x : I) :
    (∫ v, |fluct W J β σ μ x v - fluct W (restrictJ (ball d x (len n)) J) β σ μ x v|
      ∂iid I W) ≤ 2 * err n := by
  let _ := iid_prob (I := I) hW
  let K := restrictJ (ball d x (len n)) J
  have h := near_free hW ht ht' (hu.trans hb) μ n g x
  have hj := trim_at g hW ht hu hb n x continuous_id h
  have hk : |integralG W J β σ x μ - integralG W K β σ x μ| ≤ err n := trim_at_mean g hW ht hu hb n x continuous_id h
  have hc := nonneg_restrict (ball d x (len n)) g.nn
  have h₁ := iid_int hW ((fluct_ct W μ g.nn hu hb x).sub (fluct_ct W μ hc hu hb x)).abs
  have h₂ : Integrable (fun v => |siteG J β σ x μ v - siteG K β σ x μ v|) (iid I W) :=
    iid_int hW ((green_ct μ σ g.nn (hu.trans hb) x x).sub (green_ct μ σ hc (hu.trans hb) x x)).abs
  refine (integral_mono h₁ (h₂.add (integrable_const (err n))) ?_).trans ?_
  · intro v
    simp only [Pi.add_apply,Pi.sub_apply,fluct]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add le_rfl hk)
  · simp only [Pi.add_apply]
    rw [integral_add h₂ (integrable_const _),integral_const,probReal_univ,one_smul,two_mul]
    exact add_le_add hj le_rfl


theorem product_est {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    a*b ≤ c*d + |a-c| + |b-d| := by
  have h₁ := (le_abs_self ((a-c)*b)).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb : |(a-c)*b| ≤ |a-c|)
  have h₂ := (le_abs_self ((b-d)*c)).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hc : |(b-d)*c| ≤ |b-d|)
  linarith

def cov (W : ℝ) (J : I → I → ℝ) (β σ μ : ℝ) (x y : I) :=
  ∫ v, fluct W J β σ μ x v * fluct W J β σ μ y v ∂iid I W

theorem cov_near (g : Layout d J t) (hW : 0 < W) (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) (x y : I) :
    cov W J β σ μ x y ≤ 1 := by
  let _ := iid_prob (I := I) hW
  have hc := iid_int hW ((fluct_ct W μ g.nn hu hb x).mul (fluct_ct W μ g.nn hu hb y))
  refine (integral_mono hc (integrable_const 1) ?_).trans_eq (by simp)
  intro v
  refine (le_abs_self _).trans ?_
  rw [Pi.mul_apply,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (fluct_bound hW g.nn g.symm hu hb μ y v)).trans
    (fluct_bound hW g.nn g.symm hu hb μ x v)

theorem cov_far (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) (n : ℕ) {x y : I} (hxy : 2*len n ≤ d x y) :
    cov W J β σ μ x y ≤ 4 * err n := by
  let D := fun x => ball d x (len n)
  let K := fun x => restrictJ (D x) J
  let F := fluct W J β σ μ
  let G := fun x => fluct W (K x) β σ μ x
  have hF (x) : Continuous (F x) := fluct_ct W μ g.nn hu hb x
  have hG (x) : Continuous (G x) := fluct_ct W μ (nonneg_restrict _ g.nn) hu hb x
  have hp : Integrable (fun v => G x v * G y v) (iid I W) :=
    iid_int hW ((hG x).mul (hG y))
  have hq (x) : Integrable (fun v => |F x v - G x v|) (iid I W) :=
    iid_int hW ((hF x).sub (hG x)).abs
  have hz : (∫ v, G x v * G y v ∂iid I W) = 0 :=
    cov_zero hW g.nn hu hb μ (inside g (len_pos n) x) (inside g (len_pos n) y)
      (disjoint_balls g hxy)
  refine (integral_mono (iid_int hW ((hF x).mul (hF y))) ((hp.add (hq x)).add (hq y))
    (fun v => product_est (fluct_bound hW g.nn g.symm hu hb μ y v)
      (fluct_bound hW (nonneg_restrict (D x) g.nn) (symm_restrict (D x) g.symm) hu hb μ x v))).trans ?_
  rw [integral_add' (hp.add (hq x)) (hq y),integral_add' hp (hq x),hz,zero_add]
  exact (add_le_add (mean_fluct g hW ht ht' hu hb μ n x) (mean_fluct g hW ht ht' hu hb μ n y)).trans_eq
    (by ring)

variable {L : ℕ}

def noise (t β σ W μ : ℝ) (v : Torus L → ℝ) :=
  (∑ x, fluct W (bond t) β σ μ x v) / (L:ℝ)^2

theorem noise_ct (ht : 0 < t) (hu : 0 ≤ σ) (hb : σ ≤ β) (W μ : ℝ) (L : ℕ) :
    Continuous (noise (L := L) t β σ W μ) :=
  (continuous_finsetSum _ fun x _ => fluct_ct W μ (torus ht.le).nn hu hb x).div_const _

theorem noise_second (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hu : 0 ≤ σ) (hb : σ ≤ β) (μ : ℝ) (hl : 0 < L) :
    (∫ v, (noise t β σ W μ v)^2 ∂iid (Torus L) W) ≤ varianceCap / (L:ℝ)^2 := by
  have g := torus (L := L) ht.le
  let F := fluct W (bond (L := L) t) β σ μ
  have hc (x) : Continuous (F x) := fluct_ct W μ g.nn hu hb x
  have hrow (x : Torus L) : (∑ y, cov W (bond t) β σ μ x y) ≤ varianceCap :=
    torus_sum ht x _ (cov_near g hW hu hb μ x) fun n _ hd => cov_far g hW ht ht' hu hb μ n hd
  have he (v : Torus L → ℝ) : (noise t β σ W μ v)^2 =
      (∑ x, ∑ y, F x v * F y v) / ((L:ℝ)^2)^2 := by
    rw [noise,div_pow,sq (∑ x, fluct W (bond t) β σ μ x v),sum_mul_sum]
  simp_rw [he]
  rw [integral_div]
  have hi (x y) : Integrable (fun v => F x v * F y v) (iid (Torus L) W) :=
    iid_int hW ((hc x).mul (hc y))
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y)]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun x _ => hrow x)) (by positivity)).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Torus,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp

end DirtyBH.Pressure
