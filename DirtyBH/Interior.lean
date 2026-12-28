module

public import DirtyBH.EmbedPair

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


variable {d : I → I → ℕ} {n : ℕ}


/-- The sharper small-box estimates remain available at very small hopping. -/
def Enough (W t : ℝ) (n : ℕ) := t ≤ W/2^64 ∨ 41 ≤ n

theorem Enough.mono {m : ℕ} (h : Enough W t n) (hn : n ≤ m) : Enough W t m :=
  Or.imp_right (fun he => he.trans hn) h

theorem enough_prob (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) (hn : Enough W t n) (x : I) :
    (iid I W).real {v | ¬near d J t μ β (len n) (rate n) v x} ≤ fail n := by
  rcases hn with h|h
  · exact near_prob hW ht h hb μ _ g _
  · exact near_wide hW ht ht' hb μ _ h g _

theorem enough_green (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) (μ : ℝ) (hn : Enough W t n) (g : Layout d J t)
    (x y : I) (hd : len n ≤ d x y) :
    (∫ v, green (ham v μ J) β u x y ∂iid I W) ≤ rate n + fail n := by
  let _ := iid_prob (I := I) hW
  refine le_trans (Scale.rare (rate_pos n).le zero_le_one
    (enough_prob g hW ht ht' (hu.trans hb) μ hn x)
    (iid_int hW (green_ct μ u g.nn (hu.trans hb) x y))
    (fun v => (green_range v μ g.nn g.symm hu hb x y).2)
    (fun _ hv => outside g ht n (not_not.mp hv) hd hu hb)) ?_
  rw [mul_one]

def eps (n : ℕ) : ℝ := (2^(2^n:ℕ))⁻¹

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_spent (n : ℕ) : fail (n+1)/2 + cap (len (n+1)) * fail n ≤ eps n := by
  have he : fail (n+1) ≤ eps n := by
    apply inv_anti₀ (by positivity : (0:ℝ) < 2^(2^n:ℕ))
    apply pow_le_pow_right₀ (by norm_num)
    unfold P; rw [pow_succ]; omega
  have h : (cap (len (n+1)):ℝ) * fail n ≤ eps n / 2 := by
    rw [cap_len,fail,eps,← div_eq_mul_inv,inv_eq_one_div,← div_mul_eq_div_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    simp only [← pow_succ,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold P; omega
  linarith

theorem interior_cost (hW : 0 < W) (_ht : 0 < t) (ht' : t ≤ W/850) (hn : 4 ≤ n) :
    Scale.cost t (len (n+1)) * (rate n * (8 / width W (n+1))) ≤ eps n := by
  have hp : 5 + (2+8*(n+1)) + T (n+1) + 2^n ≤ A n := by
    unfold T P A
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => simp only [pow_succ] at *; omega
  have htw : t ≤ W := ht'.trans (div_le_self hW.le (by norm_num))
  refine le_trans (b := Scale.cost W (len (n+1)) * (rate n * (8 / width W (n+1)))) ?_ ?_
  · have := rate_pos n
    have := width_pos hW (n+1)
    unfold Scale.cost
    gcongr
  · rw [Scale.cost,cap_len,rate,width,eps]
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
    rw [pow_add,pow_add,pow_add] at hh
    norm_num at hh
    field_simp
    linarith

def flaw (W t μ β : ℝ) (d : I → I → ℕ) (J : I → I → ℝ) (n : ℕ) :=
  large W μ β J (n+1) ∪ ⋃ x, {v | ¬near d J t μ β (len n) (rate n) v x}

theorem flaw_prob (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) (hn : Enough W t n) (hq : Fintype.card I ≤ cap (len (n+1))) :
    (iid I W).real (flaw W t μ β d J n) ≤ eps n := by
  let _ := iid_prob (I := I) hW
  refine (measureReal_union_le _ _).trans ((add_le_add (large_prob g hW hb μ hq)
    ((measureReal_iUnion_fintype_le _).trans ?_)).trans (eps_spent n))
  refine (sum_le_sum fun x _ => enough_prob g hW ht ht' hb μ hn x).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (fail_pos _).le


def centred (W t μ β : ℝ) (d : I → I → ℕ) (J : I → I → ℝ) (n : ℕ) (x : I) :=
  let D := ball d x (len (n+1))
  draw D ⁻¹' flaw W t μ β (sub d D) (sub J D) n

theorem centred_prob (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) (μ : ℝ) (n : ℕ) (hn : Enough W t n) (x : I) :
    (iid I W).real (centred W t μ β d J n x) ≤ eps n :=
  (pre_prob _ _ hW).trans (flaw_prob (g.subgraph _) hW ht ht' hb μ hn (size g (len_pos _) x))

theorem interior_leak (g : Layout d J t) (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hb : 0 ≤ β) {v : I → ℝ} (hn : 4 ≤ n) {x y : I} (hy : d x y ≤ 2*len n)
    (hv : v ∉ centred W t μ β d J n x) :
    let D := ball d x (len (n+1))
    leak (ham v μ (restrictJ D J)) β D J y ≤ eps n := by
  intro D
  have hl := len_pos n
  have hym : y ∈ D := mem_ball.mpr (by rw [len_succ]; omega)
  let z : D := ⟨y,hym⟩
  have hD : ∀ i, i ∈ D ↔ i ∈ Set.range (Subtype.val : D → I) :=
    fun i => ⟨fun hi => ⟨⟨i,hi⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.2⟩
  have h : draw D v ∉ flaw W t μ β (sub d D) (sub J D) n := hv
  have hn' : near (sub d D) (sub J D) t μ β (len n) (rate n) (draw D v) z :=
    not_not.mp fun hh => h (Or.inr (Set.mem_iUnion.mpr ⟨z,hh⟩))
  have hlarge : draw D v ∉ large W μ β (sub J D) (n+1) := fun he => h (Or.inl he)
  have hp := width_pos hW (n+1)
  have ha := rate_pos n
  have hc := cost_pos ht (len_pos (n+1))
  refine (cross_sum (x := x) g (len_pos (n+1)) ht (eps_pos n).le zero_le_one
    (fun _ j => susc (ham v μ (restrictJ D J)) β y j) ?_).trans_eq (mul_one _)
  intro i j hi hj he
  have hi' := le_of_not_gt (fun hi' => hi (mem_ball.mpr hi'))
  have hyj := g.tri x y j
  have hij := g.tri x j i
  have hg := g.edge j i (by rwa [g.symm])
  let w : D := ⟨j,hj⟩
  have hdist : len n ≤ sub d D z w := by
    change len n ≤ d y j
    rw [len_succ] at hi'
    omega
  rw [mul_one]
  refine ((Block.embedding v μ J Subtype.val_injective hD hb z w).2.le.trans
    (step (g.subgraph D) hl ht ha.le (by positivity : 0 ≤ 8 / width W (n+1)) hb hn'
      hdist (fun p _ => small_of_not_large hlarge p w))).trans ?_
  exact (le_div_iff₀' hc).mpr (interior_cost hW ht ht' hn)

end DirtyBH.Optics
