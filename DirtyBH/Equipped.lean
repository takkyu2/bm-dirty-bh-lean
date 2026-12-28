module

public import DirtyBH.Lit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Matrix
open Finset hiding choose
open scoped Kronecker

namespace DirtyBH.Res

open HC Wire Scale Pressure Charge Spectral
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → I → ℝ}
    {W β μ t η : ℝ} {H : Mat I}

open Block
variable {O K : Type} [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
    {G : Mat O} {A : Mat K}


variable {e : I ⊕ O ≃ K} {B : Basis H} {C : Basis G}
    {b q r z a c : ℝ}

/-- A cut system with its four columns and calibrated local measurements. -/
def equipped (H : Mat I) (x y : I) (v : I → ℝ) (q b a z c : ℝ) :=
  ∃ (B : Basis H) (Q : Quartet B),
    Q.N = q ∧ Q.b = b ∧ Q.A = a ∧ Q.F = z ∧ Marked Q x y (chargeTest v) c ∧
      32*c ≤ source B y Q.o Q.u ^ 2

theorem Well.equip (h : Well B b z) (g : Central C q b a) (d : decomposed e A H G)
    (hb : 0 < b) (ha : 0 ≤ a) (ha' : a ≤ b/100) (hz : -b ≤ z)
    {x : I} {y : O} {v : K → ℝ} {D : ℝ}
    (hl : Lit g y (v ∘ R e) c D)
    (hs : 32*c ≤ density B x h.u) (hm : D+1 ≤ moment B (v ∘ L e) h.u) :
    equipped A (L e x) (R e y) v q b a z c := by
  refine ⟨_,h.quartet g d hb ha ha' hz,rfl,rfl,rfl,rfl,h.marked g d hb ha ha' hz hl hs hm,?_⟩
  simpa only [Well.quartet,joinBasis.sourceR] using hl.signal

variable {J₀ : I → I → ℝ} {dist : I → I → ℕ} {v v' : I → ℝ} {n : ℕ} {δ p : ℝ} {x y : I}

theorem equipped.picture (u : equipped (ham v μ J₀) x y v' q b a z c)
    (hs : Shield dist v μ t J J₀ n) (hr : Resolution I t b δ p n)
    (B : Basis (ham v μ J)) : picture B x y (chargeTest v') q b z δ p c := by
  obtain ⟨C,Q,rfl,rfl,rfl,rfl,hm,-⟩ := u
  exact ⟨_,C,Q,rfl,rfl,rfl,hs.accurate Q hr B,hm⟩

/-- Initial absolute levels in the uncut system, at the potential
before the mobile well is selected. -/
def ready (B : Basis H) (y : I) (q b a δ c : ℝ) :=
  ∃ i j k l, First B q i ∧ Next B (q+1) j k ∧ First B (q+2) l ∧
    Initial B i j b ∧ B.e j-B.e i ≤ a+2*δ ∧ stays B i b ∧ stays B j b ∧ c ≤ |source B y i j|

theorem Accurate.prepare {C : Basis G} {G' : Mat O} {C' : Basis G'} {y' : O} {Q : Quartet C} {T ζ ε : ℝ}
    (h : Accurate Q C' δ p) (s : Precision p T c ζ ε) (ha : 2*δ ≤ Q.A)
    (hf : 2*Q.b ≤ Q.F) (hy : 32*c ≤ source C y' Q.o Q.u^2) :
    ready C' y' Q.N Q.b Q.A δ c := by
  obtain ⟨i₀,hi₀⟩ := First.exists C ⟨Q.o,Q.qo⟩
  obtain ⟨j₀,k₀,hj₀⟩ := Next.exists C ⟨Q.u,Q.w,Q.qu,Q.qw,Q.diff⟩
  obtain ⟨l₀,hl₀⟩ := First.exists C ⟨Q.r,Q.qr⟩
  obtain ⟨i,hi⟩ := hi₀.copy C'
  obtain ⟨j,k,hj⟩ := hj₀.copy C'
  obtain ⟨l,hl⟩ := hl₀.copy C'
  obtain ⟨hu,hv⟩ := h.start hi hj hf ha
  refine ⟨i,j,k,l,hi,hj,hl,hu,hv,h.zero_gap hi,?_,?_⟩
  · intro m hm hq
    linarith only [hj.stays m hm hq,h.far_gap hj hf]
  have ho := align (C'.normal i) (C.normal Q.o) (h.zero_mode hi) s.projection
  have hu' := align (C'.normal j) (C.normal Q.u) (h.far_mode hj.toFirst hf) s.projection
  have he := (abs_le.mp (ho.source_error hu' s.tiny y')).1
  have hx := mul_le_of_le_one_left (abs_nonneg (source C' y' i j)) (source_le C' y' i j)
  rw [← sq,sq_abs] at hx
  linarith only [he,hx,hy,s.threshold,s.pos]

end DirtyBH.Res
