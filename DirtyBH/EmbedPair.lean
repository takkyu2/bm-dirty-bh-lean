module

public import DirtyBH.Leak

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Block

variable {I O K : Type} [Fintype I] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq O] [DecidableEq K]

open scoped Matrix.Norms.Operator
open NormedSpace
open Wire Optics Scale

variable (e : I ⊕ O ≃ K) {D : Finset K}

theorem decouplePair (v : K → ℝ) (μ : ℝ) (J : K → K → ℝ)
    (hi : ∀ i, L e i ∈ D) (ho : ∀ i, R e i ∉ D)
    {β : ℝ} (hb : 0 ≤ β) (u : ℝ) (i j k l : I) :
    paired (ham v μ (restrictJ D J)) β u (hop (L e i) (L e j)) (hop (L e k) (L e l)) =
      paired (ham (v ∘ L e) μ (subJ e J)) β u (hop i j) (hop k l) := by
  rw [paired,part,← split_tr e,← split_tr e (heat _ β),map_mul,map_mul,map_mul,
    split_hop,split_hop,split_heat e v μ J hi ho,split_heat e v μ J hi ho,
    split_heat e v μ J hi ho]
  simp only [← mul_kronecker_mul,mul_one,heat_mul,sub_add_cancel,trace_kronecker]
  exact mul_div_mul_right _ _ (part_pos (v ∘ R e) μ (J := 0) (fun _ _ => le_rfl) hb).ne'


theorem embedPair (v : K → ℝ) (μ : ℝ) (J : K → K → ℝ)
    {f : I → K} (hf : Function.Injective f) (hD : ∀ j, j ∈ D ↔ j ∈ Set.range f)
    {β : ℝ} (hb : 0 ≤ β) (u : ℝ) (i j k l : I) :
    paired (ham v μ (restrictJ D J)) β u (hop (f i) (f j)) (hop (f k) (f l)) =
      paired (ham (v ∘ f) μ (fun i j => J (f i) (f j))) β u (hop i j) (hop k l) := by
  classical
  let P := fun i => i ∈ Set.range f
  let g := (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl {i // ¬P i})).trans
    (Equiv.sumCompl P)
  have hi : ∀ i, L g i ∈ D := fun i => (hD _).mpr ⟨i,rfl⟩
  have ho : ∀ i, R g i ∉ D := fun i h => i.2 ((hD _).mp h)
  exact decouplePair g v μ J hi ho hb u i j k l

theorem embedLink (v : K → ℝ) (μ : ℝ) (J : K → K → ℝ)
    {f : I → K} (hf : Function.Injective f) (hD : ∀ j, j ∈ D ↔ j ∈ Set.range f)
    {β : ℝ} (hb : 0 ≤ β) (u : ℝ) (i j k l : I) :
    link (ham v μ (restrictJ D J)) β u (f i) (f j) (f k) (f l) =
      link (ham (v ∘ f) μ (fun i j => J (f i) (f j))) β u i j k l := by
  simp only [link,embedPair v μ J hf hD hb,equal_time,(embedding v μ J hf hD hb i j).1,
    (embedding v μ J hf hD hb k l).1]

end DirtyBH.Block
