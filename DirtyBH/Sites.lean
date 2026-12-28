module

public import DirtyBH.Action

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open Function

variable {I : Type} [Fintype I] [DecidableEq I] {D : Finset I} {i j : I}

def first (A : Mat I) : Twin I := A ⊗ₖ (1 : Mat I)
def other (A : Mat I) : Twin I := (1 : Mat I) ⊗ₖ A
def tool (r : Bool) (i : I) : Mat I := if r then (lower i)ᵀ else lower i
def choose (r : Bool) (i : I) (u : Bool) : Twin I :=
  if u = r then first (tool r i) else other (tool r i)

theorem tool_apply (r : Bool) (i : I) (m n : Conf I) :
    tool r i m n = if (∀ j ≠ i, m j = n j) then bare r (m i) (n i) else 0 := by
  have eq (p q : Conf I) : q = update p i true ↔ (∀ j ≠ i, p j = q j) ∧ q i = true := by
    constructor
    · rintro rfl
      exact ⟨fun j hj => by simp [hj],by simp⟩
    · rintro ⟨h,f⟩; funext j
      by_cases hj : j = i
      · simp [hj,f]
      · simp [hj,h j hj]
  cases r <;> simp [tool,lower,bare,eq] <;> split_ifs <;> grind

theorem site_leg (r : Bool) (i : I) (a : ℕ) (c : Paint) :
    site i (leg r a c) = choose r i (c a) := by
  ext ⟨m,p⟩ ⟨n,q⟩
  have eq (u v : Conf I) : u = v ↔ u i = v i ∧ (∀ j ≠ i, u j = v j) :=
    ⟨fun h => by rw [h]; simp,fun ⟨h,k⟩ => funext fun j =>
      if e : j = i then e ▸ h else k _ e⟩
  rw [site_apply]
  change (if ∀ j ≠ i, (m j,p j) = (n j,q j) then
    leg r a c (m i,p i) (n i,q i) else 0) = _
  by_cases he : c a = r <;>
    simp [choose,leg,first,other,tool_apply,he,Matrix.one_apply,eq] <;>
      split_ifs <;> (try simp) <;> grind

theorem choose_probe (hi : i ∈ D) (r : Bool) (a : ℕ) :
    Probe D {a} (fun c => choose r i (c a)) := by
  simp_rw [← site_leg r i a]
  exact Probe.site i ⟨fun _ => .leg r a,fun h => False.elim (h hi)⟩

theorem external_probe (hi : i ∉ D) (r : Bool) :
    Probe D ∅ (same (first (tool r i))) := by
  let c : Paint := fun _ => r
  have he : first (tool r i) = site i (leg r 0 c) := by
    simp [site_leg,choose,c]
  rw [he]
  apply Probe.site i (A := fun _ => leg r 0 c)
  refine ⟨fun h => False.elim (hi h),fun _ => ⟨rfl,_,rfl,fun m n => ?_⟩⟩
  simp [leg,c,bare,Matrix.one_apply]
  split_ifs <;> norm_num

theorem first_mul (A B : Mat I) : first (A*B) = first A * first B := by
  simp [first,← mul_kronecker_mul]

theorem other_mul (A B : Mat I) : other (A*B) = other A * other B := by
  simp [other,← mul_kronecker_mul]

theorem both (A B : Mat I) : first A * other B = A ⊗ₖ B := by
  simp [first,other,← mul_kronecker_mul]

theorem inner_hop (hi : i ∈ D) (hj : j ∈ D) :
    Apply D (first (hop i j) + other (hop i j)) 0 := by
  have h := Apply.internal (D := D) (fun x y => choose true i x * choose false j y)
    (fun a b hab => by
      simpa using! (choose_probe hi true a).mul (choose_probe hj false b) (by simp [hab]))
  simpa [choose,tool,hop,first_mul,other_mul] using h

theorem out_hop (hi : i ∉ D) (hj : j ∉ D) :
    Apply D (first (hop i j)) 0 := by
  apply Apply.left0
  have hh := (external_probe hi true).mul (external_probe hj false) (by simp)
  rw [empty_union] at hh
  rw [hop,first_mul]
  exact hh

theorem cross_in (hi : i ∈ D) (hj : j ∉ D) :
    Apply D (first (hop i j)) 0 := by
  have h := Apply.boundary (D := D) (fun x => choose true i x * first (tool false j))
    (fun a => by
      simpa using! (choose_probe hi true a).mul (external_probe hj false) (by simp)) true
  simpa [choose,tool,hop,first_mul] using h

theorem cross_out (hi : i ∉ D) (hj : j ∈ D) :
    Apply D (first (hop i j)) ((lower i)ᵀ ⊗ₖ lower j) := by
  have h := Apply.boundary (D := D) (fun x => first (tool true i) * choose false j x)
    (fun a => by
      simpa using! (external_probe hi true).mul (choose_probe hj false a) (by simp)) false
  simpa [choose,tool,hop,first_mul,both] using h

end DirtyBH.Wire
