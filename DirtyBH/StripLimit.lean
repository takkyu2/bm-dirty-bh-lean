module

public import DirtyBH.Strip

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Spectral

open scoped NNReal

variable {α : Type} {l : Filter α} {a : α → Measure ℝ}
    {A B : Measure ℝ} {b u : ℝ} {c : ℝ → ℝ} {M : ℝ}

def realizes (b : ℝ) (c : ℝ → ℝ) (A : Measure ℝ) :=
  Integrable (weight b) A ∧ ∀ n, lap A (times b n) = c (times b n)

theorem realizes_unique (hb : 0 < b) (hA : realizes b c A) (hB : realizes b c B) :
    A = B := unique_strip hb hA.1 hB.1 fun n => (hA.2 n).trans (hB.2 n).symm

theorem realizes_cluster (g : Ultrafilter α) (hb : 0 < b)
    (h : ∀ᶠ i in (g : Filter α), Integrable (weight b) (a i) ∧ (∫ E, weight b E ∂a i) ≤ M)
    (ht : ∀ n, Tendsto (fun i => lap (a i) (times b n)) (g : Filter α) (𝓝 (c (times b n)))) :
    ∃ A, realizes b c A ∧ ∀ f, admissible b f →
      Tendsto (fun i => ∫ E, f E ∂a i) (g : Filter α) (𝓝 (∫ E, f E ∂A)) := by
  obtain ⟨A,hA,ha⟩ := extract g a M h
  refine ⟨A,⟨hA,fun n => ?_⟩,ha⟩
  obtain ⟨hn,hm⟩ := times_mem hb n
  exact tendsto_nhds_unique (ha _ (admissible_exp ((half_pos hb).trans hn) hm)) (ht n)

theorem strip_converge [l.NeBot] (hb : 0 < b)
    (h : ∀ᶠ i in l, Integrable (weight b) (a i) ∧ (∫ E, weight b E ∂a i) ≤ M)
    (ht : ∀ n, Tendsto (fun i => lap (a i) (times b n)) l (𝓝 (c (times b n)))) :
    ∃ A, realizes b c A ∧ ∀ f, admissible b f →
      Tendsto (fun i => ∫ E, f E ∂a i) l (𝓝 (∫ E, f E ∂A)) := by
  obtain ⟨A,hA,_⟩ := realizes_cluster (c := c) (Ultrafilter.of l) hb
    (h.filter_mono (Ultrafilter.of_le l)) (fun n => (ht n).mono_left (Ultrafilter.of_le l))
  refine ⟨A,hA,fun f hf => (tendsto_iff_ultrafilter ..).mpr fun g hg => ?_⟩
  obtain ⟨B,hB,hb'⟩ := realizes_cluster (c := c) g hb (h.filter_mono hg)
    (fun n => (ht n).mono_left hg)
  rw [realizes_unique hb hA hB]
  exact hb' f hf

theorem weight_small (h : Integrable (weight b) A) (hu : 0 ≤ u) (hb : u ≤ b) :
    Integrable (weight u) A := by
  have : IsFiniteMeasure A := finite_weight h
  exact (integrable_const _).add (exp_int h hu hb)

theorem all_temperatures [l.NeBot]
    (h : ∀ b : ℝ, 0 < b → ∀ᶠ i in l,
      Integrable (weight b) (a i) ∧ (∫ E, weight b E ∂a i) ≤ M)
    (ht : ∀ u, 0 < u → Tendsto (fun i => lap (a i) u) l (𝓝 (c u))) :
    ∃ A, IsFiniteMeasure A ∧ (∀ b, 0 < b → Integrable (weight b) A) ∧
      (∀ u, 0 < u → lap A u = c u) ∧ ∀ f, admissible 1 f →
        Tendsto (fun i => ∫ E, f E ∂a i) l (𝓝 (∫ E, f E ∂A)) := by
  have hs (b : ℝ) (hb : 0 < b) := strip_converge (c := c) hb (h b hb)
    (fun n => ht _ ((half_pos hb).trans (times_mem hb n).1))
  obtain ⟨A,hA,ha⟩ := hs 1 one_pos
  have hv (b : ℝ) (hb : 1 ≤ b) : Integrable (weight b) A ∧
      ∀ u, 0 < u → u < b → lap A u = c u := by
    obtain ⟨B,hB,hb'⟩ := hs b (zero_lt_one.trans_le hb)
    have he (u : ℝ) (hu : 0 < u) (hu' : u < b) : lap B u = c u :=
      tendsto_nhds_unique (hb' _ (admissible_exp hu hu')) (ht u hu)
    have h₁ : realizes 1 c B := ⟨weight_small hB.1 zero_le_one hb,fun n =>
      he _ ((half_pos one_pos).trans (times_mem one_pos n).1) ((times_mem one_pos n).2.trans_le hb)⟩
    rw [realizes_unique one_pos hA h₁]
    exact ⟨hB.1,he⟩
  refine ⟨A,finite_weight hA.1,fun b hb => ?_,fun u hu => ?_,ha⟩
  · exact weight_small (hv (b+1) (by linarith)).1 hb.le (by linarith)
  · exact (hv (u+1) (by linarith)).2 _ hu (by linarith)

end DirtyBH.Spectral
