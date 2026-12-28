module

public import DirtyBH.Split

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Block

variable {I O K : Type} [Fintype I] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq O] [DecidableEq K]

open scoped Matrix.Norms.Operator
open NormedSpace
open Wire

variable (e : I ⊕ O ≃ K) {D : Finset K}

def subJ (J : K → K → ℝ) (i j : I) := J (L e i) (L e j)

theorem split_kin (J : K → K → ℝ)
    (hi : ∀ i, L e i ∈ D) (ho : ∀ i, R e i ∉ D) :
    splitM e (∑ i, ∑ j, restrictJ D J i j • hop i j) =
      liftL O (∑ i, ∑ j, subJ e J i j • hop i j) := by
  have hL (i : I) : e (.inl i) ∈ D := hi i
  have hR (j : O) : e (.inr j) ∉ D := ho j
  rw [← e.sum_comp (fun i => ∑ j, restrictJ D J i j • hop i j),Fintype.sum_sum_type]
  have hz : (∑ i : O, ∑ j, restrictJ D J (e (.inr i)) j • hop (e (.inr i)) j) = 0 := by
    simp [restrictJ,hR]
  rw [hz,add_zero,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp (fun j => restrictJ D J (e (.inl i)) j • hop (e (.inl i)) j),
    Fintype.sum_sum_type]
  simp only [restrictJ,hL,hR,and_false,↓reduceIte,zero_smul,sum_const_zero,add_zero,map_sum]
  refine sum_congr rfl fun j _ => ?_
  change splitM e (subJ e J i j • hop (L e i) (L e j)) = (subJ e J i j • hop i j) ⊗ₖ (1:Mat O)
  rw [map_smul,split_hop,smul_kronecker]

theorem split_ham (v : K → ℝ) (μ : ℝ) (J : K → K → ℝ)
    (hi : ∀ i, L e i ∈ D) (ho : ∀ i, R e i ∉ D) :
    splitM e (ham v μ (restrictJ D J)) =
      (ham (v ∘ L e) μ (subJ e J) ⊗ₖ (1:Mat O)) +
      ((1:Mat I) ⊗ₖ ham (v ∘ R e) μ 0) := by
  rw [ham, map_sub,split_diag,split_kin e J hi ho,add_sub_right_comm]
  have hz : ham (v ∘ R e) μ 0 = diagonal (diagE (v ∘ R e) μ) := by simp [ham]
  rw [hz,ham]
  congr 1
  exact (map_sub (liftL O) _ _).symm

theorem split_heat (v : K → ℝ) (μ : ℝ) (J : K → K → ℝ)
    (hi : ∀ i, L e i ∈ D) (ho : ∀ i, R e i ∉ D) (u : ℝ) :
    splitM e (heat (ham v μ (restrictJ D J)) u) =
      heat (ham (v ∘ L e) μ (subJ e J)) u ⊗ₖ heat (ham (v ∘ R e) μ 0) u := by
  rw [heat,split_exp,map_smul,split_ham e v μ J hi ho,smul_add,
    ← smul_kronecker,← kronecker_smul,factor_exp]
  rfl

theorem decouple (v : K → ℝ) (μ : ℝ) (J : K → K → ℝ)
    (hi : ∀ i, L e i ∈ D) (ho : ∀ i, R e i ∉ D)
    {β : ℝ} (hb : 0 ≤ β) (u : ℝ) (x y : I) :
    green (ham v μ (restrictJ D J)) β u (L e x) (L e y) =
      green (ham (v ∘ L e) μ (subJ e J)) β u x y := by
  rw [green,rawG,part,← split_tr e,← split_tr e (heat _ β),map_mul,map_mul,map_mul,
    split_lower,split_upper,split_heat e v μ J hi ho,split_heat e v μ J hi ho,
    split_heat e v μ J hi ho]
  simp only [← mul_kronecker_mul,mul_one,heat_mul,sub_add_cancel,trace_kronecker]
  exact mul_div_mul_right _ _ (part_pos (v ∘ R e) μ (J := 0) (fun _ _ => le_rfl) hb).ne'

theorem decouple_X (v : K → ℝ) (μ : ℝ) (J : K → K → ℝ)
    (hi : ∀ i, L e i ∈ D) (ho : ∀ i, R e i ∉ D)
    {β : ℝ} (hb : 0 ≤ β) (x y : I) :
    susc (ham v μ (restrictJ D J)) β (L e x) (L e y) =
      susc (ham (v ∘ L e) μ (subJ e J)) β x y := by
  apply intervalIntegral.integral_congr
  exact fun u _ => decouple e v μ J hi ho hb u x y

theorem embedding (v : K → ℝ) (μ : ℝ) (J : K → K → ℝ)
    {f : I → K} (hf : Function.Injective f) (hD : ∀ j, j ∈ D ↔ j ∈ Set.range f)
    {β : ℝ} (hb : 0 ≤ β) (x y : I) :
    (∀ u, green (ham v μ (restrictJ D J)) β u (f x) (f y) =
      green (ham (v ∘ f) μ (fun i j => J (f i) (f j))) β u x y) ∧
    susc (ham v μ (restrictJ D J)) β (f x) (f y) =
      susc (ham (v ∘ f) μ (fun i j => J (f i) (f j))) β x y := by
  classical
  let P := fun i => i ∈ Set.range f
  let g := (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl {i // ¬P i})).trans
    (Equiv.sumCompl P)
  have hi : ∀ i, L g i ∈ D := fun i => (hD _).mpr ⟨i,rfl⟩
  have ho : ∀ i, R g i ∉ D := fun i h => i.2 ((hD _).mp h)
  exact ⟨fun u => decouple g v μ J hi ho hb u x y,decouple_X g v μ J hi ho hb x y⟩

end DirtyBH.Block
