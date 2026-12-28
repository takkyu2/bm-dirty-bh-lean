module

public import DirtyBH.Wire

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open Function

variable {s t d : Ports} {a b : ℕ} {f g : Fn}

def turn (d : Ports) (c : Paint) : Paint := fun i => if i ∈ d then !(c i) else c i

def excess (d : Ports) (c : Paint) : ℤ := ∑ i ∈ d, if c i then (1 : ℤ) else -1

theorem turn_invol (d : Ports) (c : Paint) : turn d (turn d c) = c := by
  ext i; by_cases h : i ∈ d <;> simp [turn,h]

theorem turn_update (d : Ports) (c : Paint) {a : ℕ} (ha : a ∉ d) (u : Bool) :
    turn d (update c a u) = update (turn d c) a u := by
  ext i
  by_cases hi : i = a
  · subst i; simp [turn,ha]
  · simp [turn,hi]

theorem excess_update (d : Ports) (c : Paint) {a : ℕ} (ha : a ∉ d) (u : Bool) :
    excess d (update c a u) = excess d c := by
  apply sum_congr rfl
  intro i hi
  simp [ne_of_mem_of_not_mem hi ha]

def Exit (s d : Ports) (f : Fn) (c : Paint) : Prop :=
  ∃ i ∈ d, c i = true ∧ ∃ j ∈ s \ d, c j = false ∧
    f (update (update c i false) j true) = f c

theorem Match.cut (h : Match s f) (c : Paint) (hf : f c ≠ 0) (hd : d ⊆ s) :
    Exit s d f c ∨ (excess d c ≤ 0 ∧ (excess d c = 0 → f (turn d c) = f c)) := by
  induction h generalizing d with
  | empty =>
    have he := subset_empty.mp hd
    subst d
    right; simp [excess]
  | @join s f x y hx hy hxy h ih =>
    rw [Pi.mul_apply] at hf
    have hne : c x ≠ c y := by
      intro he; simp [edge,he] at hf
    have hsub : d ∩ s ⊆ s := inter_subset_right
    have hjoin : d = (if x ∈ d then {x} else ∅) ∪
        ((if y ∈ d then {y} else ∅) ∪ (d ∩ s)) := by
      ext i
      split_ifs <;> simp only [mem_union,mem_singleton,mem_inter,notMem_empty] <;> grind
    have hc : excess d c =
        (if x ∈ d then (if c x then 1 else -1) else 0) +
        ((if y ∈ d then (if c y then 1 else -1) else 0) + excess (d ∩ s) c) := by
      conv => lhs; rw [hjoin]
      by_cases x' : x ∈ d <;> by_cases y' : y ∈ d <;> simp [x',y',excess,Ne.symm hxy,hx,hy]
      exact add_left_comm ..
    rcases ih (right_ne_zero_of_mul hf) hsub with ht | ⟨hlt,he⟩
    · obtain ⟨i,hi,hci,j,hj,hcj,hg⟩ := ht
      have his := (mem_inter.mp hi).2
      have hjs := (mem_sdiff.mp hj).1
      left
      refine ⟨i,(mem_inter.mp hi).1,hci,j,by simp [hjs, show j ∉ d from fun h => (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨h,hjs⟩)], hcj, ?_⟩
      have hxi := (ne_of_mem_of_not_mem his hx).symm
      have hyi := (ne_of_mem_of_not_mem his hy).symm
      have hxj := (ne_of_mem_of_not_mem hjs hx).symm
      have hyj := (ne_of_mem_of_not_mem hjs hy).symm
      simp [Pi.mul_apply,hg,edge,hxi,hyi,hxj,hyj]
    have ht : f (turn d c) = f (turn (d ∩ s) c) := by
      apply h.loc
      intro i hi
      simp [turn,hi]
    by_cases pc : x ∈ d ∧ c x = true ∧ y ∉ d
    · obtain ⟨hx',cx,hy'⟩ := pc
      have cy : c y = false := by simpa [cx] using hne.symm
      left
      refine ⟨x,hx',cx,y,by simp [hy'],cy,?_⟩
      simp [edge,h.loc.upd hy,h.loc.upd hx,cx,cy,hxy]
    by_cases qc : y ∈ d ∧ c y = true ∧ x ∉ d
    · obtain ⟨hy',cy,hx'⟩ := qc
      have cx : c x = false := by simpa [cy] using hne
      left
      refine ⟨y,hy',cy,x,by simp [hx'],cx,?_⟩
      simp [edge,h.loc.upd hy,h.loc.upd hx,cx,cy,Ne.symm hxy]
    right
    have hdif : excess d c ≤ excess (d ∩ s) c ∧
        (excess d c = 0 → (x ∈ d ↔ y ∈ d)) := by
      split_ifs at hc <;> grind
    refine ⟨hdif.1.trans hlt,fun h0 => ?_⟩
    rw [Pi.mul_apply,ht,he (by omega)]
    have heq := hdif.2 h0
    by_cases hdy : y ∈ d <;> simp [edge,turn,heq,hdy]

/-- g is the trace with a marked leg going out across the cut. -/
def fee (s d : Ports) (f g : Fn) (c : Paint) (i : ℕ) : ℝ :=
  if c i then g (update c i false) +
    ∑ j ∈ s \ d, if c j then 0 else f (update (update c i false) j true) else 0

def cost (s d : Ports) (f g : Fn) (c : Paint) : ℝ :=
  (if excess d c = 0 then f (turn d c) else 0) + ∑ i ∈ d, fee s d f g c i

structure Switch (s : Ports) (f g : Fn) : Prop where
  pos : ∀ c, 0 ≤ f c
  mark : ∀ c, 0 ≤ g c
  bound : ∀ (d : Ports), d ⊆ s → ∀ (c : Paint), 0 ≤ excess d c → f c ≤ cost s d f g c

theorem Match.switch (h : Match s f) : Switch s f 0 := by
  refine ⟨h.nn, fun _ => le_rfl, fun d hd c hc => ?_⟩
  have hn (i j : ℕ) : 0 ≤ (if c j then 0 else f (update (update c i false) j true)) := by
    split
    · exact le_rfl
    · exact h.nn _
  have hp (i : ℕ) (_ : i ∈ d) : 0 ≤ fee s d f 0 c i := by
    unfold fee
    split
    · exact add_nonneg le_rfl (sum_nonneg (fun j _ => hn i j))
    · exact le_rfl
  have hz : 0 ≤ (if excess d c = 0 then f (turn d c) else 0) := by
    split
    · exact h.nn _
    · exact le_rfl
  unfold cost
  by_cases he : f c = 0
  · rw [he]
    exact add_nonneg hz (sum_nonneg hp)
  rcases h.cut c he hd with ⟨i,hi,ci,j,hj,cj,hij⟩ | ⟨hle, heq⟩
  · refine le_add_of_nonneg_of_le hz (le_trans ?_ (single_le_sum hp hi))
    simp only [fee, ci, ↓reduceIte, Pi.zero_apply, zero_add]
    simpa [cj,hij] using
      (single_le_sum (f := fun j => if c j then 0 else f (update (update c i false) j true))
        (fun j _ => hn i j) hj)
  · simp only [le_antisymm hle hc, ↓reduceIte, heq (le_antisymm hle hc)]
    exact le_add_of_nonneg_right (sum_nonneg hp)

theorem Switch.zero (s : Ports) : Switch s 0 0 := by
  refine ⟨fun _ => le_rfl,fun _ => le_rfl,fun d _ c _ => ?_⟩
  simp [cost,fee]

theorem Switch.add {f' g' : Fn} (p : Switch s f g) (q : Switch s f' g') :
    Switch s (f + f') (g + g') := by
  refine ⟨fun c => add_nonneg (p.pos c) (q.pos c),
    fun c => add_nonneg (p.mark c) (q.mark c),fun d hd c hc => ?_⟩
  have e (i : ℕ) : fee s d (f+f') (g+g') c i = fee s d f g c i + fee s d f' g' c i := by
    by_cases hi : c i = true
    · simp only [fee, hi, ↓reduceIte, Pi.add_apply]
      rw [add_add_add_comm (g _) (∑ _ ∈ _, _) (g' _) _, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun j _ => by split <;> simp
    · simp [fee, hi]
  simp only [cost,e,sum_add_distrib,Pi.add_apply]
  have hh := add_le_add (p.bound d hd c hc) (q.bound d hd c hc)
  unfold cost at hh
  split_ifs at * <;> linarith

theorem Switch.scale {k : ℝ} (hk : 0 ≤ k) (p : Switch s f g) : Switch s (k • f) (k • g) := by
  refine ⟨fun c => mul_nonneg hk (p.pos c),fun c => mul_nonneg hk (p.mark c),
    fun d hd c hc => ?_⟩
  have h := mul_le_mul_of_nonneg_left (p.bound d hd c hc) hk
  simpa only [cost,fee,Pi.smul_apply,smul_eq_mul,mul_add,mul_ite,mul_zero,mul_sum] using h

theorem Net.switch (hf : Net s f) : Switch s f 0 := by
  induction hf with
  | wire h => exact h.switch
  | zero => exact .zero _
  | add _ _ p q => simpa using p.add q
  | scale hk _ p => simpa using Switch.scale hk p

/-- Pin the half-edge that is coupled only to the first copy. When it is
a minus leg, record one extra term with its colour reversed. -/
theorem Switch.pin (h : Switch (insert a s) f g) (ha : a ∉ s) (u : Bool) :
    Switch s (fun c => f (update c a u))
      (fun c => g (update c a u) + if u then 0 else f (update c a true)) := by
  refine ⟨fun _ => h.pos _,fun _ => add_nonneg (h.mark _) (by split; exact le_rfl; exact h.pos _),
    fun d hd c hc => ?_⟩
  have had : a ∉ d := fun h => ha (hd h)
  have hh := h.bound d (hd.trans (subset_insert a s)) (update c a u)
    (by rwa [excess_update d c had])
  refine hh.trans_eq ?_
  unfold cost
  rw [excess_update d c had,turn_update d c had]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hia := ne_of_mem_of_not_mem (hd hi) ha
  have hs : insert a s \ d = insert a (s \ d) := by ext; simp; grind
  have hsd : a ∉ s \ d := fun h => ha (mem_sdiff.mp h).1
  simp only [fee,update_of_ne hia]
  split
  · rw [hs, sum_insert hsd, update_self, update_comm hia.symm, update_idem, ← add_assoc]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hja := ne_of_mem_of_not_mem (mem_sdiff.mp hj).1 ha
    rw [update_of_ne hja, update_comm hja.symm]
  · rfl

theorem Switch.limit {α : Type*} {l : Filter α} [l.NeBot] {F G : α → Fn}
    (h : ∀ i, Switch s (F i) (G i)) (hf : ∀ c, Tendsto (fun i => F i c) l (𝓝 (f c)))
    (hg : ∀ c, Tendsto (fun i => G i c) l (𝓝 (g c))) : Switch s f g := by
  refine ⟨fun c => ge_of_tendsto (hf c) (.of_forall fun i => (h i).pos c),
    fun c => ge_of_tendsto (hg c) (.of_forall fun i => (h i).mark c),fun d hd c hc => ?_⟩
  apply le_of_tendsto_of_tendsto (hf c)
    (show Tendsto (fun i => cost s d (F i) (G i) c) l (𝓝 (cost s d f g c)) from ?_)
    (.of_forall fun i => (h i).bound d hd c hc)
  apply Tendsto.add
  · by_cases he : excess d c = 0
    · simpa only [he, ↓reduceIte] using hf (turn d c)
    · simp only [he, ↓reduceIte]; exact tendsto_const_nhds
  · refine tendsto_finsetSum _ fun j _ => ?_
    unfold fee
    by_cases hj : c j = true
    · simp only [hj, ↓reduceIte]
      apply (hg _).add
      refine tendsto_finsetSum _ fun k _ => ?_
      by_cases hk : c k = true
      · simp only [hk, ↓reduceIte]; exact tendsto_const_nhds
      · simp only [hk]; exact hf _
    · simp only [hj]; exact tendsto_const_nhds

end DirtyBH.Wire
