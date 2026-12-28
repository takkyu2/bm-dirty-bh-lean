module

public import DirtyBH.Interior

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Optics

open HC Wire Scale Pressure
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

variable {L : ℕ}


open scoped Classical

def shift (x : Torus L) (z : Site) : Torus L :=
  if h : ∃ y, disp x y = z then h.choose else x

theorem shift_eq {x y : Torus L} {z : Site} (h : disp x y = z) : shift x z = y := by
  have he : ∃ y, disp x y = z := ⟨y,h⟩
  rw [shift,dite_eq_left he]
  exact disp_inj x (he.choose_spec.trans h.symm)

theorem shift_self (x : Torus L) : shift x 0 = x := by
  apply shift_eq
  simp [disp,offset,not_lt.mpr (Int.natCast_nonneg L)]

theorem disp_shift (x : Torus L) {m : ℕ} {z : Site} (hz : z ∈ frame m) (hl : 2*m < L) :
    disp x (shift x z) = z := by
  have h := (frame_mem z).mp hz
  obtain ⟨i,hi⟩ := offset_range x.1 z.1 (by omega)
  obtain ⟨j,hj⟩ := offset_range x.2 z.2 (by omega)
  have he : disp x (i,j) = z := Prod.ext hi hj
  rw [shift_eq he,he]

theorem rad_shift (x : Torus L) {m : ℕ} {z : Site} (hz : z ∈ frame m) (hl : 2*m < L) :
    radius x (shift x z) < m := by
  rw [← show disp x (shift x z) ∈ frame m ↔ radius x (shift x z) < m by
    simp [frame_mem,radius,disp,offset_len],disp_shift x hz hl]
  exact hz

theorem located (x : Torus L) {n : ℕ} (hl : 4 * len n < L) :
    ∃ e : Patch n → Torus L, Function.Injective e ∧ e (root n) = x ∧
      (∀ z, disp x (e z) = z.val) ∧
      (∀ y, y ∈ ball radius x (len n) ↔ y ∈ Set.range e) ∧
      ∀ i j, bond t (e i) (e j) = localJ t n i j := by
  have hb (z : Patch n) : z.val.1.natAbs < len n ∧ z.val.2.natAbs < len n :=
    max_lt_iff.mp ((frame_mem _).mp z.property)
  have hh (z : Patch n) : ∃ y, disp x y = z.val := by
    obtain ⟨i,hi⟩ := offset_range x.1 z.val.1 (by have := (hb z).1; omega)
    obtain ⟨j,hj⟩ := offset_range x.2 z.val.2 (by have := (hb z).2; omega)
    exact ⟨(i,j),Prod.ext hi hj⟩
  choose e he using hh
  refine ⟨e,?_,?_,he,?_,?_⟩
  · intro i j hij
    apply Subtype.ext
    rw [← he,← he,hij]
  · apply disp_inj x
    rw [he]
    simp [root,disp,offset,not_lt.mpr (Int.natCast_nonneg L)]
    rfl
  · intro y
    have hy : y ∈ ball radius x (len n) ↔ disp x y ∈ frame (len n) := by
      simp [radius,frame_mem,disp,offset_len]
    rw [hy]
    exact ⟨fun h => ⟨⟨disp x y,h⟩,disp_inj x (he _)⟩,
      by rintro ⟨i,rfl⟩; rw [he]; exact i.property⟩
  · intro i j
    have ha (z : Patch n) : offset x.1 (e z).1 = z.val.1 := congrArg Prod.fst (he z)
    have hc (z : Patch n) : offset x.2 (e z).2 = z.val.2 := congrArg Prod.snd (he z)
    have h₁ (z : Patch n) : 4*(offset x.1 (e z).1).natAbs < L := by
      rw [ha]; have := (hb z).1; omega
    have h₂ (z : Patch n) : 4*(offset x.2 (e z).2).natAbs < L := by
      rw [hc]; have := (hb z).2; omega
    unfold bond localJ Scale.sub gridBond
    rw [← offset_local _ _ _ (h₁ i) (h₁ j),← offset_local _ _ _ (h₂ i) (h₂ j),ha,ha,hc,hc]


def placeAt (n : ℕ) (y : Site) : Patch n :=
  if h : y ∈ frame (len n) then ⟨y,h⟩ else root n

theorem placeAt_val {n m : ℕ} {z : Site} (hz : z ∈ frame (len m)) (hn : m ≤ n) :
    (placeAt n z).val = z := by
  have hx : z ∈ frame (len n) := (frame_mem z).mpr (((frame_mem _).mp hz).trans_le
    (Nat.pow_le_pow_right (by decide : 16 > 0) hn))
  rw [placeAt,dite_eq_left hx]

theorem large_frame (z : Site) : ∀ᶠ n in atTop, z ∈ frame (len n) := by
  filter_upwards [eventually_ge_atTop (max z.1.natAbs z.2.natAbs)] with n hn
  exact (frame_mem _).mpr (hn.trans_lt (Nat.lt_pow_self (by decide : 1 < 16)))

end DirtyBH.Optics
