module

public import DirtyBH.Sew

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

namespace DirtyBH.Wire


open Function

abbrev Pair := Bool × Bool
abbrev Cell := Matrix Pair Pair ℝ

inductive Level
  | empty | solo | full
  deriving DecidableEq

open Level

def fill : Level → Bool → Pair
  | empty, _ => (false,false)
  | solo, c => (c,!c)
  | full, _ => (true,true)

def side : Level → ℕ → Ports
  | solo, i => {i}
  | _, _ => ∅

/-- Matrix legs for the output use the reversed sign. -/
def readout (A : Paint → Cell) (m n : Level) (x y : ℕ) : Fn :=
  fun c => A c (fill m (!(c x))) (fill n (c y))

structure Ready (s : Ports) (A : Paint → Cell) : Prop where
  loc : Local s A
  data : ∀ m n x y, x ∉ s → y ∉ s → x ≠ y →
    Net (side m x ∪ side n y ∪ s) (readout A m n x y)

variable {s t : Ports} {A B : Paint → Cell} {a b : ℕ}

def diagPair (u v w : ℝ) : Cell :=
  diagonal fun p => if p.1 then (if p.2 then w else v) else if p.2 then v else u

theorem Ready.diag {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Ready ∅ (fun _ => diagPair u v w) := by
  refine ⟨fun _ _ _ => rfl,fun m n x y _ _ hxy => ?_⟩
  cases m <;> cases n
  all_goals try
    have hz : ∀ (r : Ports) (f : Fn), (∀ c, f c = 0) → Net r f :=
      fun r f h => (funext h : f = 0) ▸ Net.zero r
    apply hz
    intro c
    cases hc : c x <;> cases hd : c y <;> simp [readout,fill,diagPair,hc,hd]
    done
  · convert Net.const hu using 1
    · simp [side]
    · funext c; simp [readout,fill,diagPair]
  · have h : readout (fun _ => diagPair u v w) solo solo x y = v • edge x y := by
      funext c
      cases hc : c x <;> cases hd : c y <;> simp [readout,fill,diagPair,hc,hd,edge]
    rw [h]
    simpa [side] using Net.scale hv (Net.pair hxy)
  · convert Net.const hw using 1
    · simp [side]
    · funext c; simp [readout,fill,diagPair]

theorem Ready.one : Ready ∅ (1 : Paint → Cell) := by
  have he : (1 : Cell) = diagPair 1 1 1 := by simp [diagPair]
  change Ready ∅ (fun _ => (1 : Cell))
  rw [he]
  exact .diag zero_le_one zero_le_one zero_le_one

/-- true indicates creation. A plus is creation on the first copy or removal on the second. -/
def bare (raise : Bool) : Matrix Bool Bool ℝ :=
  fun m n => if m = raise ∧ n = !raise then 1 else 0

def leg (raise : Bool) (a : ℕ) (c : Paint) : Cell :=
  if c a = raise then bare raise ⊗ₖ (1 : Matrix Bool Bool ℝ) else
    (1 : Matrix Bool Bool ℝ) ⊗ₖ bare raise

theorem Ready.leg (r : Bool) (a : ℕ) : Ready {a} (Wire.leg r a) := by
  refine ⟨fun c d he => by simp [Wire.leg, he a (by simp)],fun m n x y hx hy hxy => ?_⟩
  simp only [mem_singleton] at hx hy
  have emptyCase (q : Ports) (f : Fn) (h : ∀ c, f c = 0) : Net q f := by
    rw [show f = 0 from funext h]; exact .zero _
  have test (f : Fn) (i : ℕ) (hi : i ≠ a) (he : ∀ c, f c = edge i a c) :
      Net {i,a} f := by rw [funext he]; exact Net.pair hi
  cases r <;> cases m <;> cases n <;> simp only [side,empty_union,union_empty,singleton_union]
  case' false.empty.solo | false.solo.full | true.full.solo | true.solo.empty =>
    first | apply test _ _ hx | apply test _ _ hy
  all_goals try apply emptyCase
  all_goals intro c; cases ca : c a <;> cases cx : c x <;> cases cy : c y <;>
    simp [readout,fill,Wire.leg,ca,cx,cy,bare,edge]

theorem cell_sum (f : Pair → ℝ) : (∑ p : Pair, f p) =
    f (false,false) + f (true,true) + (f (true,false) + f (false,true)) := by
  simp [Fintype.sum_prod_type]; ring

theorem side_sub (m : Level) (x : ℕ) : side m x ⊆ {x} := by
  cases m <;> simp [side]

theorem Ready.mul (hA : Ready s A) (hB : Ready t B) (hd : Disjoint s t) :
    Ready (s ∪ t) (A * B) := by
  refine ⟨fun c d he => congrArg₂ (· * ·) (hA.loc c d (fun i hi => he i (mem_union_left _ hi)))
    (hB.loc c d (fun i hi => he i (mem_union_right _ hi))),fun m n x y hx hy hxy => ?_⟩
  obtain ⟨a,ha⟩ := fresh (insert x (insert y (s ∪ t)))
  obtain ⟨b,hb⟩ := fresh (insert a (insert x (insert y (s ∪ t))))
  simp only [mem_insert, mem_union, not_or] at ha hb hx hy
  have hm := side_sub m x
  have hn := side_sub n y
  let L := side m x ∪ side n y ∪ (s ∪ t)
  have pair (q : Level) : Net (side m x ∪ side q a ∪ s ∪ (side q b ∪ side n y ∪ t))
      (readout A m q x a * readout B q n b y) := by
    have ha' := side_sub q a
    have hb' := side_sub q b
    exact (hA.data _ _ _ _ hx.1 ha.2.2.1 (Ne.symm ha.1)).mul
      (hB.data _ _ _ _ hb.2.2.2.2 hy.2 hb.2.2.1) (by
        rw [Finset.disjoint_left] at hd ⊢
        grind)
  have base (q : Level) (hq : q ≠ solo) :
      Net L (readout A m q x a * readout B q n b y) := by
    convert pair q using 1
    cases q <;> simp [side,L] <;> grind
  have hs : Net (insert b (insert a L))
      (readout A m solo x a * readout B solo n b y) := by
    convert pair solo using 1
    ext; simp [side,L]; tauto
  have ha' : a ∉ L := by unfold L; grind
  have hb' : b ∉ L := by unfold L; grind
  have ht := ((base empty (by decide)).add (base full (by decide))).add
    (hs.close hb' ha' hb.1)
  convert ht using 1
  funext c
  simp only [readout,Pi.mul_apply,Matrix.mul_apply,cell_sum,Pi.add_apply,sew,
    hA.loc.upd ha.2.2.1,hA.loc.upd hb.2.2.2.1,hB.loc.upd ha.2.2.2,hB.loc.upd hb.2.2.2.2,
    update_self,update_of_ne (Ne.symm hb.2.1),update_of_ne (Ne.symm ha.1),update_of_ne (Ne.symm hb.2.2.1),
    update_of_ne (Ne.symm ha.2.1),update_of_ne hb.1,fill,Bool.not_true,Bool.not_false]
  ring

theorem Ready.trace (h : Ready s A) : Net s (fun c => Matrix.trace (A c)) := by
  obtain ⟨x,hx⟩ := fresh s
  obtain ⟨y,hy⟩ := fresh (insert x s)
  simp only [mem_insert,not_or] at hy
  have hz : Net s (readout A empty empty x y) := by
    simpa [side] using h.data empty empty x y hx hy.2 (Ne.symm hy.1)
  have hd : Net s (readout A full full x y) := by
    simpa [side] using h.data full full x y hx hy.2 (Ne.symm hy.1)
  have hs : Net (insert x (insert y s)) (readout A solo solo x y) := by
    convert h.data solo solo x y hx hy.2 (Ne.symm hy.1) using 1
    ext; simp [side]
  convert (hz.add hd).add (hs.close hx hy.2 (Ne.symm hy.1)) using 1
  funext c
  rw [Matrix.trace, cell_sum]
  simp [readout,fill,sew,h.loc.upd hx,h.loc.upd hy.2,(Ne.symm hy.1),add_comm]

end DirtyBH.Wire
