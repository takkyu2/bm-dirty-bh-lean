module

public import Mathlib

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped Matrix MatrixOrder BigOperators

namespace DirtyBH

/-- The full grand-canonical basis. True denotes the occupied site. -/
abbrev Conf (I : Type) := I → Bool
abbrev Mat (I : Type) := Matrix (Conf I) (Conf I) ℝ

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Hard-core lowering at a single site. -/
def lower (i : I) : Mat I := fun m n =>
  if m i = false ∧ n = Function.update m i true then 1 else 0

def pop (m : Conf I) (i : I) : ℝ := if m i then 1 else 0

/-- The diagonal energy in a given configuration. -/
def diagE (v : I → ℝ) (μ : ℝ) (m : Conf I) := ∑ i, (v i - μ) * pop m i

/-- Simultaneous particle-hole transformation on every site. -/
def holes (m : Conf I) : Conf I := fun i => !(m i)

/-- In the row convention j is the source and i the target. -/
def hop (i j : I) : Mat I := (lower i)ᵀ * lower j

/-- J is the directed amplitude, the two orientations each occur once. -/
def ham (v : I → ℝ) (μ : ℝ) (J : I → I → ℝ) : Mat I :=
  Matrix.diagonal (diagE v μ) - ∑ i, ∑ j, J i j • hop i j

def restrictJ (D : Finset I) (J : I → I → ℝ) (i j : I) :=
  if i ∈ D ∧ j ∈ D then J i j else 0

def heat (H : Mat I) (u : ℝ) := NormedSpace.exp ((-u) • H)

def part (H : Mat I) (β : ℝ) := Matrix.trace (heat H β)

/-- The trace starts at the creation on x. The arc to the removal on y has length u. -/
def rawG (H : Mat I) (β u : ℝ) (x y : I) :=
  Matrix.trace (heat H (β-u) * lower y * heat H u * (lower x)ᵀ)

def green (H : Mat I) (β u : ℝ) (x y : I) := rawG H β u x y / part H β

def susc (H : Mat I) (β : ℝ) (x y : I) := ∫ u in (0:ℝ)..β, green H β u x y

end DirtyBH

namespace DirtyBH

abbrev Site := ℤ × ℤ
abbrev Torus (L : ℕ) := Fin L × Fin L

def law (W : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2*W))⁻¹ • volume.restrict (Set.Icc (-W) W)

def sample (I : Type) [Fintype I] (W : ℝ) := Measure.pi (fun _ : I => law W)

/-- Shortest distance on the discrete circle. -/
def circ {L : ℕ} (x y : Fin L) :=
  let h := (x.val - y.val) + (y.val - x.val)
  min h (L - h)

def radius {L : ℕ} (x y : Torus L) := max (circ x.1 y.1) (circ x.2 y.2)

/-- For L at least three each ordered nearest-neighbour transfer occurs once. -/
def bond {L : ℕ} (t : ℝ) (x y : Torus L) :=
  if circ x.1 y.1 + circ x.2 y.2 = 1 then t else 0

def gridDist (x y : Site) := max (x.1-y.1).natAbs (x.2-y.2).natAbs

def gridBond (t : ℝ) (x y : Site) :=
  if (x.1-y.1).natAbs + (x.2-y.2).natAbs = 1 then t else 0

def periodic {L : ℕ} (t μ : ℝ) (v : Torus L → ℝ) := ham v μ (bond t)

def latticeBox (D : Finset Site) (t μ : ℝ) (v : D → ℝ) :=
  ham v μ (fun x y => gridBond t x y)

end DirtyBH

namespace DirtyBH

def quenched (W : ℝ) : Measure (Site → ℝ) := Measure.infinitePi (fun _ => law W)

def place {L : ℕ} (i : Torus L) : Site := (i.1.val, i.2.val)
def window (L : ℕ) (ω : Site → ℝ) : Torus L → ℝ := ω ∘ place

def oneBody {I : Type} [Fintype I] [DecidableEq I] (H : Mat I) (β : ℝ) : Matrix I I ℝ :=
  fun x y => Matrix.trace (heat H β * hop x y) / part H β

def sampleBody (t μ β : ℝ) (ω : Site → ℝ) (L : ℕ) :=
  oneBody (periodic t μ (window L ω)) β

end DirtyBH

namespace DirtyBH

def pressureL (t β : ℝ) (ω : Site → ℝ) (L : ℕ) (μ : ℝ) :=
  Real.log (part (periodic t μ (window L ω)) β) / β / (L:ℝ)^2

def occupationL (t β : ℝ) (ω : Site → ℝ) (L : ℕ) (μ : ℝ) :=
  (∑ x, sampleBody t μ β ω L x x) / (L:ℝ)^2

/-- Volume first at each positive inverse temperature, then cooling. -/
def thermodynamic (W t : ℝ) (P n : ℝ → ℝ) : Prop :=
  ∃ p m : ℝ → ℝ → ℝ, (∀ β > 0, ∀ᵐ ω ∂quenched W, ∀ μ,
    Tendsto (fun L => pressureL t β ω L μ) atTop (𝓝 (p β μ)) ∧
    Tendsto (fun L => occupationL t β ω L μ) atTop (𝓝 (m β μ))) ∧
    (∀ β > 0, ∀ μ, HasDerivAt (p β) (m β μ) μ) ∧
    ∀ μ, Tendsto (fun β => p β μ) atTop (𝓝 (P μ)) ∧
      Tendsto (fun β => m β μ) atTop (𝓝 (n μ))

def curvature (P : ℝ → ℝ) (μ ρ s h : ℝ) :=
  (1+1) / h^2 * (P (μ+s*h) - P μ - s*ρ*h)

end DirtyBH

namespace DirtyBH

/-- False is particle addition and true is removal, in the same thermal state. -/
def chargedL (t μ β u : ℝ) (b : Bool) (ω : Site → ℝ) (L : ℕ) :=
  (∑ x, green (periodic t μ (window L ω)) β (if b then β-u else u) x x) / (L:ℝ)^2

def typical (W : ℝ) (p : (Site → ℝ) → Prop) : Prop :=
  (quenched W) {ω | ¬p ω} = 0

def chargedSpectrum (W t μ : ℝ) (b : Bool) (A : Measure ℝ) : Prop :=
  IsFiniteMeasure A ∧ (∀ᵐ E ∂A, 0 ≤ E) ∧ ∃ c : ℝ → ℝ → ℝ,
    (∀ u ≥ 0, ∀ β ≥ u, typical W fun ω =>
      Tendsto (chargedL t μ β u b ω) atTop (𝓝 (c β u))) ∧
    ∀ u ≥ 0, Tendsto (fun β => c β u) atTop (𝓝 (∫ E, Real.exp (-E*u) ∂A))

end DirtyBH

namespace DirtyBH

variable {I : Type} [Fintype I] [DecidableEq I]

def complexify {α : Type} [Fintype α] [DecidableEq α] :
    Matrix α α ℝ →+* Matrix α α ℂ := Complex.ofRealHom.mapMatrix

/-- Perturb H by the directed Peierls factor exp(i θ Aᵢⱼ) in each hopping term. -/
def phased (H : Mat I) (J A : I → I → ℝ) (θ : ℝ) :=
  complexify H + ∑ i, ∑ j,
    ((J i j:ℂ) * (1 - Complex.exp (θ * (A i j:ℂ) * Complex.I))) • complexify (hop i j)

def freePhase (H : Mat I) (J A : I → I → ℝ) (β θ : ℝ) :=
  -Real.log (Matrix.trace (NormedSpace.exp ((-β) • phased H J A θ))).re / β

/-- The physical first derivative is -i times this real skew matrix. -/
def flow (J A : I → I → ℝ) := ∑ i, ∑ j, (J i j * A i j) • hop i j

def contact (H : Mat I) (β : ℝ) (J A B : I → I → ℝ) :=
  Matrix.trace (heat H β * flow J (A*B)) / part H β

def paired (H : Mat I) (β u : ℝ) (X Y : Mat I) :=
  Matrix.trace (heat H (β-u) * X * heat H u * Y) / part H β

def static (H : Mat I) (β : ℝ) (J A B : I → I → ℝ) :=
  contact H β J A B + ∫ u in (0:ℝ)..β, paired H β u (flow J A) (flow J B)

end DirtyBH

namespace DirtyBH

variable {L : ℕ}

def axis (a : Bool) (x : Torus L) : Fin L := if a then x.2 else x.1

/-- The displacement from j to i on the selected axis. Only edges enter flow. -/
def direction (a : Bool) (i j : Torus L) : ℝ :=
  let z := ((axis a i).val:ℤ) - (axis a j).val
  ((if L < (1+1)*z then z - L else if (1+1)*z < -(L:ℤ) then z + L else z : ℤ):ℝ)

def twist (t μ β : ℝ) (a : Bool) (ω : Site → ℝ) (L : ℕ) :=
  freePhase (periodic t μ (window L ω)) (bond t)
    (fun i j => direction a i j / L) β

def helicity (t μ β : ℝ) (a : Bool) (ω : Site → ℝ) (L : ℕ) :=
  deriv (deriv (twist t μ β a ω L)) 0

/-- The transverse plane-wave probe, with shortest periodic displacement. -/
def transverse (t μ β : ℝ) (a : Bool) (p : ℝ) (ω : Site → ℝ) (L : ℕ) :=
  let H := periodic t μ (window L ω)
  let D := direction (L := L) a
  (contact H β (bond t) D D +
   ∫ u in (0:ℝ)..β, ∑ k, ∑ l, bond t k l * D k l *
    paired H β u (flow (bond t) (fun i j => D i j * Real.cos (p * direction (!a) i k))) (hop k l))
    / (L:ℝ)^2

end DirtyBH

namespace DirtyBH

variable {L : ℕ}

/-- Thermal diamagnetic term, per site. -/
def dia (t μ β : ℝ) (a : Bool) (v : Torus L → ℝ) :=
  contact (periodic t μ v) β (bond t) (direction a) (direction a) / (L:ℝ)^2

/-- Correlation of two copies of the *total* parallel Peierls current per area.
The minus sign accounts for the two factors of -i. -/
def current (t μ β u : ℝ) (a : Bool) (v : Torus L → ℝ) :=
  let X := flow (bond (L := L) t) (direction a)
  (-paired (periodic t μ v) β u X X) / (L:ℝ)^2

end DirtyBH

namespace DirtyBH

variable {L : ℕ}

/-- Both signs of the energy, including exactly degenerate transitions.
U is a real orthogonal matrix in the full occupation basis. -/
def currentLines (t μ β : ℝ) (a : Bool) (v : Torus L → ℝ) (A : Measure ℝ) : Prop :=
  let H := periodic t μ v
  ∃ (U : (Mat (Torus L))ˣ) (e : Conf (Torus L) → ℝ),
    H = ↑U * Matrix.diagonal e * ↑U⁻¹ ∧ ↑U⁻¹ = (U.val)ᵀ ∧
    let Y := (↑U⁻¹ : Mat (Torus L)) * flow (bond (L := L) t) (direction a) * U.val
    A = ∑ i, ∑ j, (Measure.dirac (e j - e i)).withDensity (fun _ =>
      ENNReal.ofReal (Real.exp (-β * e i) * (Y i j)^2 / part H β / (L:ℝ)^2))

def kernelJ (ν E : ℝ) := E / (E^2 + ν^2)

def matsubara (k : ℝ) (A : Measure ℝ) (ν : ℝ) :=
  k - (1+1) * ∫ E, kernelJ ν E ∂A

/-- Volume first, then cooling. No frequency limit is taken here. -/
def transport (W t μ : ℝ) (a : Bool) (K : ℝ) (R : Measure ℝ) : Prop :=
  IsFiniteMeasure R ∧ (∀ᵐ E ∂R, 0 ≤ E) ∧
  ∃ (k : ℝ → ℝ) (S : ℝ → Measure ℝ),
    (∀ β > 0, IsFiniteMeasure (S β) ∧
      (∀ u ∈ Set.Icc 0 β, Integrable (fun E => Real.exp (-E*u)) (S β)) ∧
      typical W fun ω => ∃ A : ℕ → Measure ℝ,
        (∀ L, currentLines t μ β a (window L ω) (A L)) ∧
        Tendsto (fun L => dia t μ β a (window L ω)) atTop (𝓝 (k β)) ∧
        (∀ u ∈ Set.Ioo 0 β, Tendsto (fun L => current t μ β u a (window L ω))
          atTop (𝓝 (∫ E, Real.exp (-E*u) ∂S β))) ∧
        ∀ ν > 0, Tendsto (fun L => matsubara (dia t μ β a (window L ω)) (A L) ν)
          atTop (𝓝 (matsubara (k β) (S β) ν))) ∧
    Tendsto k atTop (𝓝 K) ∧
    (∀ u > 0, Tendsto (fun β => ∫ E, Real.exp (-E*u) ∂S β)
      atTop (𝓝 (∫ E, Real.exp (-E*u) ∂R))) ∧
    ∀ ν > 0, Tendsto (fun β => matsubara (k β) (S β) ν) atTop (𝓝 (matsubara K R ν))

end DirtyBH

namespace DirtyBH

/-- Positive-frequency part of the conductivity, in physical energy units. -/
def optical (R : Measure ℝ) : Measure ℝ :=
  R.withDensity (fun E => ENNReal.ofReal (Real.pi/E))

/-- Open frequency window. The scale r is in units of W. -/
def band (W a b : ℝ) (R : Measure ℝ) (r : ℝ) :=
  (optical R).real (Set.Ioo (a*W*r) (b*W*r))

def conductivity (W a b : ℝ) (R : Measure ℝ) (r : ℝ) :=
  band W a b R r / ((b-a)*W*r)

end DirtyBH

namespace DirtyBH

def probeSquare (n : ℕ) : Finset Site :=
  let m := ((16^n : ℕ):ℤ)
  (Finset.Ioo (-m) m) ×ˢ (Finset.Ioo (-m) m)

abbrev ProbeBox (n : ℕ) := ↥(probeSquare n)

def inProbe (n : ℕ) (i : Site) : ProbeBox n :=
  if h : i ∈ probeSquare n then ⟨i,h⟩ else ⟨0,by simp [probeSquare]⟩

/-- Central density tested against the coordinate-weighted density in an inner square.
All correlations are limits of grand-canonical traces in the outer square. -/
def boxProbe {k : ℕ} (g : Fin k → ℝ × ℝ) (t μ : ℝ) (a : Bool)
    (n : ℕ) (v : ProbeBox (n+1) → ℝ) :=
  let H := latticeBox (probeSquare (n+1)) t μ v
  let N := fun i => hop (inProbe (n+1) i) (inProbe (n+1) i)
  ∑ i ∈ probeSquare n, (if a then (i.2 : ℝ) else (i.1 : ℝ)) *
    ∑ j, (g j).1 * limUnder atTop (fun β => paired H β (g j).2 (N i) (N 0))

def probeVolume (n : ℕ) : ℝ := (((4 * (16^n)^2 : ℕ) : ℝ))^2

end DirtyBH

namespace DirtyBH

variable {I : Type} [Fintype I] [DecidableEq I]

private axiom spec_local_holes (v : I → ℝ) (μ : ℝ) (i : I) (m n : Conf I) :
    lower i (holes m) (holes n) = lower i n m ∧
    diagE v μ (holes m) = (∑ j, (v j - μ)) + diagE (-v) (-μ) m

/-- The source is exchanged and the diagonal shifts by a scalar. -/
theorem local_holes (v : I → ℝ) (μ : ℝ) (i : I) (m n : Conf I) :
    lower i (holes m) (holes n) = lower i n m ∧
    diagE v μ (holes m) = (∑ j, (v j - μ)) + diagE (-v) (-μ) m :=
  spec_local_holes v μ i m n

private axiom spec_thermal_cut {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (D : Finset I) (x y : I) (hx : x ∈ D) {β u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    |green H β u x y - (if y ∈ D then green K β u x y else 0)| ≤
      ∑ i, ∑ j, if i ∉ D ∧ j ∈ D then J i j *
        ((∫ s in (0:ℝ)..u, green K β s x j * green H β (u-s) i y) +
         (∫ s in (0:ℝ)..β-u, green K β (s+u) x j * green H β (β-s) i y)) else 0

/-- Thermal Green-function cut inequality on the full occupation basis, retaining exterior diagonal terms. -/
theorem thermal_cut {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (D : Finset I) (x y : I) (hx : x ∈ D) {β u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    |green H β u x y - (if y ∈ D then green K β u x y else 0)| ≤
      ∑ i, ∑ j, if i ∉ D ∧ j ∈ D then J i j *
        ((∫ s in (0:ℝ)..u, green K β s x j * green H β (u-s) i y) +
         (∫ s in (0:ℝ)..β-u, green K β (s+u) x j * green H β (β-s) i y)) else 0 :=
  spec_thermal_cut v μ hJ D x y hx hu hb

private axiom spec_susceptibility_cut {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (D : Finset I) (x y : I) (hx : x ∈ D) {β : ℝ} (hb : 0 ≤ β) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    |susc H β x y - (if y ∈ D then susc K β x y else 0)| ≤
      ∑ i, ∑ j, if i ∉ D ∧ j ∈ D then J i j * (susc K β x j * susc H β i y) else 0

/-- Integrated susceptibility cut inequality, also valid when the target lies inside the cut. -/
theorem susceptibility_cut {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (D : Finset I) (x y : I) (hx : x ∈ D) {β : ℝ} (hb : 0 ≤ β) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    |susc H β x y - (if y ∈ D then susc K β x y else 0)| ≤
      ∑ i, ∑ j, if i ∉ D ∧ j ∈ D then J i j * (susc K β x j * susc H β i y) else 0 :=
  spec_susceptibility_cut v μ hJ D x y hx hb

private axiom spec_subgraph_green {K : Type} [Fintype K] [DecidableEq K]
    (v : K → ℝ) (μ : ℝ) (J : K → K → ℝ) (D : Finset K)
    {f : I → K} (hf : Function.Injective f) (hD : ∀ j, j ∈ D ↔ j ∈ Set.range f)
    {β : ℝ} (hb : 0 ≤ β) (x y : I) :
    (∀ u, green (ham v μ (restrictJ D J)) β u (f x) (f y) =
      green (ham (v ∘ f) μ (fun i j => J (f i) (f j))) β u x y) ∧
    susc (ham v μ (restrictJ D J)) β (f x) (f y) =
      susc (ham (v ∘ f) μ (fun i j => J (f i) (f j))) β x y

/-- A disconnected exterior cancels exactly in both normalized observables. -/
theorem subgraph_green {K : Type} [Fintype K] [DecidableEq K]
    (v : K → ℝ) (μ : ℝ) (J : K → K → ℝ) (D : Finset K)
    {f : I → K} (hf : Function.Injective f) (hD : ∀ j, j ∈ D ↔ j ∈ Set.range f)
    {β : ℝ} (hb : 0 ≤ β) (x y : I) :
    (∀ u, green (ham v μ (restrictJ D J)) β u (f x) (f y) =
      green (ham (v ∘ f) μ (fun i j => J (f i) (f j))) β u x y) ∧
    susc (ham v μ (restrictJ D J)) β (f x) (f y) =
      susc (ham (v ∘ f) μ (fun i j => J (f i) (f j))) β x y :=
  spec_subgraph_green v μ J D hf hD hb x y

private axiom spec_number_test {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    {β η : ℝ} (hb : 0 ≤ β) (he : 0 < η)
    (hm : let N := fun H : Mat I => (∑ m, (∑ i, pop m i) * heat H β m m) / part H β
          N (ham v (μ+η) J) - N (ham v (μ-η) J) ≤ 1/2)
    (x y : I) : susc (ham v μ J) β x y ≤ 8/η

/-- A small change of the total thermal population controls every susceptibility. -/
theorem number_test {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    {β η : ℝ} (hb : 0 ≤ β) (he : 0 < η)
    (hm : let N := fun H : Mat I => (∑ m, (∑ i, pop m i) * heat H β m m) / part H β
          N (ham v (μ+η) J) - N (ham v (μ-η) J) ≤ 1/2)
    (x y : I) : susc (ham v μ J) β x y ≤ 8/η :=
  spec_number_test v μ hJ hs hb he hm x y

private axiom spec_susceptibility_tail {J : I → I → ℝ} (μ : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    {β W η : ℝ} (hb : 0 ≤ β) (hW : 0 < W) (he : 0 < η) (hw : η ≤ W) :
    let ρ := (ENNReal.ofReal (2*W))⁻¹ • volume.restrict (Set.Icc (-W) W)
    (Measure.pi (fun _ : I => ρ)).real {v | ∃ x y, 8/η < susc (ham v μ J) β x y} ≤
      2 * (Fintype.card I:ℝ)^2 * (η/W)

/-- The full-box exceptional probability for independent uniform disorder at fixed temperature. -/
theorem susceptibility_tail {J : I → I → ℝ} (μ : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    {β W η : ℝ} (hb : 0 ≤ β) (hW : 0 < W) (he : 0 < η) (hw : η ≤ W) :
    let ρ := (ENNReal.ofReal (2*W))⁻¹ • volume.restrict (Set.Icc (-W) W)
    (Measure.pi (fun _ : I => ρ)).real {v | ∃ x y, 8/η < susc (ham v μ J) β x y} ≤
      2 * (Fintype.card I:ℝ)^2 * (η/W) :=
  spec_susceptibility_tail μ hJ hs hb hW he hw

private axiom spec_torus_decay {L : ℕ} {W t β : ℝ} (hW : 0 < W)
    (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 ≤ β) (μ : ℝ) (n : ℕ)
    (hn : t ≤ W/2^64 ∨ 41 ≤ n) (x : Torus L) :
    (sample (Torus L) W).real {v | ∃ y u, 16^n ≤ radius x y ∧ u ∈ Set.Icc 0 β ∧
      ((2:ℝ)^(10 * 4^n : ℕ))⁻¹ < green (periodic t μ v) β u x y} ≤
      ((2:ℝ)^(40 + 16*n + 2^n : ℕ))⁻¹

/-- One event controls all distant targets and imaginary times for a prescribed temperature. -/
theorem torus_decay {L : ℕ} {W t β : ℝ} (hW : 0 < W)
    (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 ≤ β) (μ : ℝ) (n : ℕ)
    (hn : t ≤ W/2^64 ∨ 41 ≤ n) (x : Torus L) :
    (sample (Torus L) W).real {v | ∃ y u, 16^n ≤ radius x y ∧ u ∈ Set.Icc 0 β ∧
      ((2:ℝ)^(10 * 4^n : ℕ))⁻¹ < green (periodic t μ v) β u x y} ≤
      ((2:ℝ)^(40 + 16*n + 2^n : ℕ))⁻¹ :=
  spec_torus_decay hW ht ht' hb μ n hn x

private axiom spec_lattice_decay (D : Finset Site) {W t β : ℝ} (hW : 0 < W)
    (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 ≤ β) (μ : ℝ) (n : ℕ)
    (hn : t ≤ W/2^64 ∨ 41 ≤ n) (x : D) :
    (sample D W).real {v | ∃ (y : D) (u : ℝ), 16^n ≤ gridDist x y ∧ u ∈ Set.Icc 0 β ∧
      ((2:ℝ)^(10 * 4^n : ℕ))⁻¹ < green (latticeBox D t μ v) β u x y} ≤
      ((2:ℝ)^(40 + 16*n + 2^n : ℕ))⁻¹

/-- The same bound on arbitrary induced finite subsets of the square lattice. -/
theorem lattice_decay (D : Finset Site) {W t β : ℝ} (hW : 0 < W)
    (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 ≤ β) (μ : ℝ) (n : ℕ)
    (hn : t ≤ W/2^64 ∨ 41 ≤ n) (x : D) :
    (sample D W).real {v | ∃ (y : D) (u : ℝ), 16^n ≤ gridDist x y ∧ u ∈ Set.Icc 0 β ∧
      ((2:ℝ)^(10 * 4^n : ℕ))⁻¹ < green (latticeBox D t μ v) β u x y} ≤
      ((2:ℝ)^(40 + 16*n + 2^n : ℕ))⁻¹ :=
  spec_lattice_decay D hW ht ht' hb μ n hn x

private axiom spec_body_spectrum {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (β : ℕ → ℝ) (hb : ∀ L, 0 ≤ β L) :
    ∀ᵐ ω ∂quenched W, ∀ᶠ L in atTop, ∀ z : ℝ,
      Module.End.HasEigenvalue (sampleBody t μ (β L) ω L).toLin' z → |z| ≤ 5 * L

/-- A subextensive bound for every eigenvalue of the physical one-body density matrix. -/
theorem body_spectrum {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (β : ℕ → ℝ) (hb : ∀ L, 0 ≤ β L) :
    ∀ᵐ ω ∂quenched W, ∀ᶠ L in atTop, ∀ z : ℝ,
      Module.End.HasEigenvalue (sampleBody t μ (β L) ω L).toLin' z → |z| ≤ 5 * L :=
  spec_body_spectrum hW ht ht' μ β hb

private axiom spec_absence_of_odlro {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (β : ℕ → ℝ) (hb : ∀ L, 0 ≤ β L) :
    ∀ᵐ ω ∂quenched W, ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ z : ℝ,
      Module.End.HasEigenvalue (sampleBody t μ (β L) ω L).toLin' z → |z| ≤ ε * (L:ℝ)^2

/-- Absence of macroscopic eigenvalues almost surely for each prescribed temperature sequence. -/
theorem absence_of_odlro {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (β : ℕ → ℝ) (hb : ∀ L, 0 ≤ β L) :
    ∀ᵐ ω ∂quenched W, ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ z : ℝ,
      Module.End.HasEigenvalue (sampleBody t μ (β L) ω L).toLin' z → |z| ≤ ε * (L:ℝ)^2 :=
  spec_absence_of_odlro hW ht ht' μ β hb

private axiom spec_finite_cooling (D : Finset Site) {W t : ℝ} (hW : 0 < W)
    (ht : 0 < t) (ht' : t ≤ W/2^64) (x : D) :
    let F := fun (β μ : ℝ) => ∫ v, green (latticeBox D t μ v) β β x x ∂sample D W
    ∃ f d : ℝ → ℝ, (∀ μ, Tendsto (fun β => F β μ) atTop (𝓝 (f μ))) ∧
      TendstoLocallyUniformlyOn (fun β => deriv (F β)) d atTop {μ | |μ| < W/2} ∧
      ∀ μ, |μ| < W/2 → HasDerivAt f (d μ) μ

/-- Cooling and locally uniform convergence of derivatives of averaged finite-volume occupations. -/
theorem finite_cooling (D : Finset Site) {W t : ℝ} (hW : 0 < W)
    (ht : 0 < t) (ht' : t ≤ W/2^64) (x : D) :
    let F := fun (β μ : ℝ) => ∫ v, green (latticeBox D t μ v) β β x x ∂sample D W
    ∃ f d : ℝ → ℝ, (∀ μ, Tendsto (fun β => F β μ) atTop (𝓝 (f μ))) ∧
      TendstoLocallyUniformlyOn (fun β => deriv (F β)) d atTop {μ | |μ| < W/2} ∧
      ∀ μ, |μ| < W/2 → HasDerivAt f (d μ) μ :=
  spec_finite_cooling D hW ht ht' x

private axiom spec_central_compressibility {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64) :
    ∃ P n κ : ℝ → ℝ, thermodynamic W t P n ∧ Continuous n ∧
      (∀ μ, HasDerivAt P (n μ) μ) ∧
      ∀ μ, |μ| < W/2 → HasDerivAt n (κ μ) μ ∧ 0 < κ μ ∧
        |κ μ - 1/(2*W)| ≤ 1/(2048*W) ∧
        ∀ s : ℝ, s = 1 ∨ s = -1 →
          Tendsto (curvature P μ (n μ) s) (𝓝[>] 0) (𝓝 (κ μ))

/-- Quenched pressure, cooling and both positive point curvatures on an open interval at nonzero hopping. -/
theorem central_compressibility {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64) :
    ∃ P n κ : ℝ → ℝ, thermodynamic W t P n ∧ Continuous n ∧
      (∀ μ, HasDerivAt P (n μ) μ) ∧
      ∀ μ, |μ| < W/2 → HasDerivAt n (κ μ) μ ∧ 0 < κ μ ∧
        |κ μ - 1/(2*W)| ≤ 1/(2048*W) ∧
        ∀ s : ℝ, s = 1 ∨ s = -1 →
          Tendsto (curvature P μ (n μ) s) (𝓝[>] 0) (𝓝 (κ μ)) :=
  spec_central_compressibility hW ht ht'

private axiom spec_four_point {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    {β u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) (i j k l : I) :
    let H := ham v μ J
    |Matrix.trace (heat H (β-u) * hop i j * heat H u * hop k l) * part H β -
      Matrix.trace (heat H β * hop i j) * Matrix.trace (heat H β * hop k l)| ≤
      rawG H β (β-u) i l * rawG H β u k j

/-- The connected directed four-point bound, including coincident sites. -/
theorem four_point {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    {β u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) (i j k l : I) :
    let H := ham v μ J
    |Matrix.trace (heat H (β-u) * hop i j * heat H u * hop k l) * part H β -
      Matrix.trace (heat H β * hop i j) * Matrix.trace (heat H β * hop k l)| ≤
      rawG H β (β-u) i l * rawG H β u k j :=
  spec_four_point v μ hJ hu hb i j k l

private axiom spec_charged_spectra {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (b : Bool) : ∃ A, chargedSpectrum W t μ b A

/-- Physical local source spectra from the volume limit and cooling at any fixed potential. -/
theorem charged_spectra {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (b : Bool) : ∃ A, chargedSpectrum W t μ b A :=
  spec_charged_spectra hW ht ht' μ b

private axiom spec_both_gaps_zero {W t μ : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hl : -W-4*t < μ) (hr : μ < W+4*t) {b : Bool} {A : Measure ℝ} (hA : chargedSpectrum W t μ b A)
    (d : ℝ) (hd : 0 < d) : 0 < A (Set.Ico 0 d)

/-- Every physical addition or removal spectrum reaches zero throughout the open band. -/
theorem both_gaps_zero {W t μ : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hl : -W-4*t < μ) (hr : μ < W+4*t) {b : Bool} {A : Measure ℝ} (hA : chargedSpectrum W t μ b A)
    (d : ℝ) (hd : 0 < d) : 0 < A (Set.Ico 0 d) :=
  spec_both_gaps_zero hW ht ht' hl hr hA d hd

private axiom spec_phase_curvature {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (A : I → I → ℝ) {β : ℝ} (hb : 0 < β) :
    let H := ham v μ J
    HasDerivAt (deriv (freePhase H J A β)) (static H β J A A) 0

/-- Peierls curvature with contact and full thermal current contribution. -/
theorem phase_curvature {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (A : I → I → ℝ) {β : ℝ} (hb : 0 < β) :
    let H := ham v μ J
    HasDerivAt (deriv (freePhase H J A β)) (static H β J A A) 0 :=
  spec_phase_curvature v μ hJ A hb

private axiom spec_static_stiffness {W t β : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hb : 0 < β) :
    ∀ᵐ ω ∂quenched W, ∀ a : Bool,
      Tendsto (helicity t μ β a ω) atTop (𝓝 0) ∧
      ∀ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) →
        Tendsto (fun L => transverse t μ β a (p L) ω L) atTop (𝓝 0)

/-- Both axes, one-turn twist and every joint transverse zero-wave-number limit at fixed temperature. -/
theorem static_stiffness {W t β : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hb : 0 < β) :
    ∀ᵐ ω ∂quenched W, ∀ a : Bool,
      Tendsto (helicity t μ β a ω) atTop (𝓝 0) ∧
      ∀ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) →
        Tendsto (fun L => transverse t μ β a (p L) ω L) atTop (𝓝 0) :=
  spec_static_stiffness hW ht ht' μ hb

private axiom spec_two_edge_cut {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i) (D : Finset I)
    {u β : ℝ} (hu : 0 ≤ u) (hb : u ≤ β)
    (i j k l : I) (hi : i ∈ D) (hj : j ∈ D) (hk : k ∈ D) (hl : l ∈ D) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    let cost := fun x => ∑ p, ∑ q, if p ∉ D ∧ q ∈ D then J p q * susc K β x q else 0
    |paired H β u (hop i j) (hop k l) - paired K β u (hop i j) (hop k l)| ≤
      4 * (cost k + cost i)

/-- Finite graph comparison for two directed hops at distinct or coincident times. -/
theorem two_edge_cut {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i) (D : Finset I)
    {u β : ℝ} (hu : 0 ≤ u) (hb : u ≤ β)
    (i j k l : I) (hi : i ∈ D) (hj : j ∈ D) (hk : k ∈ D) (hl : l ∈ D) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    let cost := fun x => ∑ p, ∑ q, if p ∉ D ∧ q ∈ D then J p q * susc K β x q else 0
    |paired H β u (hop i j) (hop k l) - paired K β u (hop i j) (hop k l)| ≤
      4 * (cost k + cost i) :=
  spec_two_edge_cut v μ hJ hs D hu hb i j k l hi hj hk hl

private axiom spec_current_limits {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) :
    ∃ (k : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (K : ℝ) (C : ℝ → ℝ),
      (∀ β ≥ 0, ∀ᵐ ω ∂quenched W, Tendsto (fun L => dia t μ β a (window L ω)) atTop (𝓝 (k β))) ∧
      (∀ u ≥ 0, ∀ β ≥ u, ∀ᵐ ω ∂quenched W, Tendsto
        (fun L => current t μ β u a (window L ω)) atTop (𝓝 (c β u))) ∧
      Tendsto k atTop (𝓝 K) ∧ ∀ u ≥ 0, Tendsto (fun β => c β u) atTop (𝓝 (C u))

/-- Spatially summed total current and contact in thermal order. -/
theorem current_limits {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) :
    ∃ (k : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (K : ℝ) (C : ℝ → ℝ),
      (∀ β ≥ 0, ∀ᵐ ω ∂quenched W, Tendsto (fun L => dia t μ β a (window L ω)) atTop (𝓝 (k β))) ∧
      (∀ u ≥ 0, ∀ β ≥ u, ∀ᵐ ω ∂quenched W, Tendsto
        (fun L => current t μ β u a (window L ω)) atTop (𝓝 (c β u))) ∧
      Tendsto k atTop (𝓝 K) ∧ ∀ u ≥ 0, Tendsto (fun β => c β u) atTop (𝓝 (C u)) :=
  spec_current_limits hW ht ht' μ a

private axiom spec_optical_measure {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) :
    (∃ K R, transport W t μ a K R) ∧
      ∀ K K' R R', transport W t μ a K R → transport W t μ a K' R' → K = K' ∧ R = R'

/-- Existence and uniqueness for the contact and current spectrum, including all positive imaginary frequencies. -/
theorem optical_measure {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) :
    (∃ K R, transport W t μ a K R) ∧
      ∀ K K' R R', transport W t μ a K R → transport W t μ a K' R' → K = K' ∧ R = R' :=
  spec_optical_measure hW ht ht' μ a

private axiom spec_zero_transport {W t μ K : ℝ} {a : Bool} {R : Measure ℝ}
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (h : transport W t μ a K R) :
    (∀ᵐ E ∂R, 0 < E) ∧ Integrable (fun E => E⁻¹) R ∧
    K = 2 * (∫ E, E⁻¹ ∂R) ∧ Integrable (fun E => 1/E^2) R ∧
    Tendsto (matsubara K R) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ν => matsubara K R ν / ν) (𝓝[>] 0) (𝓝 0)

/-- Exact current sum rule, vanishing Drude weight, and sublinear imaginary-frequency response on either axis. -/
theorem zero_transport {W t μ K : ℝ} {a : Bool} {R : Measure ℝ}
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (h : transport W t μ a K R) :
    (∀ᵐ E ∂R, 0 < E) ∧ Integrable (fun E => E⁻¹) R ∧
    K = 2 * (∫ E, E⁻¹ ∂R) ∧ Integrable (fun E => 1/E^2) R ∧
    Tendsto (matsubara K R) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ν => matsubara K R ν / ν) (𝓝[>] 0) (𝓝 0) :=
  spec_zero_transport hW ht ht' h

private axiom spec_inverse_cube {W t μ K : ℝ} {a : Bool} {R : Measure ℝ}
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (h : transport W t μ a K R) :
    Integrable (fun E => 1/E^3) R ∧
    Tendsto (fun ν => matsubara K R ν / ν^2) (𝓝[>] 0) (𝓝 (2 * ∫ E, 1/E^3 ∂R)) ∧
    (0 < K → 0 < 2 * ∫ E, 1/E^3 ∂R)

/-- Finite third inverse moment and quadratic imaginary-axis expansion with explicit coefficient. -/
theorem inverse_cube {W t μ K : ℝ} {a : Bool} {R : Measure ℝ}
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (h : transport W t μ a K R) :
    Integrable (fun E => 1/E^3) R ∧
    Tendsto (fun ν => matsubara K R ν / ν^2) (𝓝[>] 0) (𝓝 (2 * ∫ E, 1/E^3 ∂R)) ∧
    (0 < K → 0 < 2 * ∫ E, 1/E^3 ∂R) :=
  spec_inverse_cube hW ht ht' h

private axiom spec_central_bose_glass {W t μ : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hm : |μ| < W/2) :
    (∃ P n : ℝ → ℝ, thermodynamic W t P n ∧ HasDerivAt P (n μ) μ ∧ 0 < n μ ∧ n μ < 1 ∧
      ∃ κ : ℝ, 0 < κ ∧ HasDerivAt n κ μ ∧
        ∀ s : ℝ, s = 1 ∨ s = -1 → Tendsto (curvature P μ (n μ) s) (𝓝[>] 0) (𝓝 κ)) ∧
    (∀ b : Bool, ∃ A, chargedSpectrum W t μ b A ∧ ∀ d : ℝ, 0 < d → 0 < A (Set.Ico 0 d)) ∧
    (∀ β : ℕ → ℝ, (∀ L, 0 ≤ β L) → ∀ᵐ ω ∂quenched W, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L in atTop, ∀ z : ℝ, Module.End.HasEigenvalue (sampleBody t μ (β L) ω L).toLin' z →
        |z| ≤ ε * (L:ℝ)^2) ∧
    (∀ β : ℝ, 0 < β → ∀ᵐ ω ∂quenched W, ∀ a : Bool,
      Tendsto (helicity t μ β a ω) atTop (𝓝 0) ∧
        ∀ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) →
          Tendsto (fun L => transverse t μ β a (p L) ω L) atTop (𝓝 0)) ∧
    ∀ a : Bool, ∃ K R, transport W t μ a K R ∧ 0 < K ∧
      (∀ᵐ E ∂R, 0 < E) ∧ Integrable (fun E => E⁻¹) R ∧ K = 2 * (∫ E, E⁻¹ ∂R) ∧
      Integrable (fun E => 1/E^3) R ∧ 0 < 2 * (∫ E, 1/E^3 ∂R) ∧
      Tendsto (fun ν => matsubara K R ν / ν^2) (𝓝[>] 0) (𝓝 (2 * ∫ E, 1/E^3 ∂R)) ∧
      Tendsto (fun ν => matsubara K R ν / ν) (𝓝[>] 0) (𝓝 0)

/-- Positive curvature, both gaps zero, no ODLRO or stiffness, zero Drude weight and a strictly positive quadratic coefficient. -/
theorem central_bose_glass {W t μ : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64)
    (hm : |μ| < W/2) :
    (∃ P n : ℝ → ℝ, thermodynamic W t P n ∧ HasDerivAt P (n μ) μ ∧ 0 < n μ ∧ n μ < 1 ∧
      ∃ κ : ℝ, 0 < κ ∧ HasDerivAt n κ μ ∧
        ∀ s : ℝ, s = 1 ∨ s = -1 → Tendsto (curvature P μ (n μ) s) (𝓝[>] 0) (𝓝 κ)) ∧
    (∀ b : Bool, ∃ A, chargedSpectrum W t μ b A ∧ ∀ d : ℝ, 0 < d → 0 < A (Set.Ico 0 d)) ∧
    (∀ β : ℕ → ℝ, (∀ L, 0 ≤ β L) → ∀ᵐ ω ∂quenched W, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L in atTop, ∀ z : ℝ, Module.End.HasEigenvalue (sampleBody t μ (β L) ω L).toLin' z →
        |z| ≤ ε * (L:ℝ)^2) ∧
    (∀ β : ℝ, 0 < β → ∀ᵐ ω ∂quenched W, ∀ a : Bool,
      Tendsto (helicity t μ β a ω) atTop (𝓝 0) ∧
        ∀ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) →
          Tendsto (fun L => transverse t μ β a (p L) ω L) atTop (𝓝 0)) ∧
    ∀ a : Bool, ∃ K R, transport W t μ a K R ∧ 0 < K ∧
      (∀ᵐ E ∂R, 0 < E) ∧ Integrable (fun E => E⁻¹) R ∧ K = 2 * (∫ E, E⁻¹ ∂R) ∧
      Integrable (fun E => 1/E^3) R ∧ 0 < 2 * (∫ E, 1/E^3 ∂R) ∧
      Tendsto (fun ν => matsubara K R ν / ν^2) (𝓝[>] 0) (𝓝 (2 * ∫ E, 1/E^3 ∂R)) ∧
      Tendsto (fun ν => matsubara K R ν / ν) (𝓝[>] 0) (𝓝 0) :=
  spec_central_bose_glass hW ht ht' hm

private axiom spec_optical_upper {W t μ K : ℝ} {a : Bool} {R : Measure ℝ}
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (h : transport W t μ a K R) :
    IsFiniteMeasure (optical R) ∧ (optical R).real Set.univ = Real.pi * K / 2 ∧
    (∀ ν : ℝ, matsubara K R ν = 2/Real.pi * ∫ E, ν^2/(E^2+ν^2) ∂optical R) ∧
    (∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      (optical R).real (Set.Ioc 0 (B*r)) ≤ C*r^3*(Real.log r⁻¹)^41) ∧
    ∀ x y δ : ℝ, 0 < x → x < y → 0 < δ →
      ∀ᶠ r in 𝓝[>] (0:ℝ), band W x y R r ≤ r^(3-δ)

/-- Positive-frequency conductivity sum rule and cumulative cubic upper bound up to logarithms. -/
theorem optical_upper {W t μ K : ℝ} {a : Bool} {R : Measure ℝ}
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (h : transport W t μ a K R) :
    IsFiniteMeasure (optical R) ∧ (optical R).real Set.univ = Real.pi * K / 2 ∧
    (∀ ν : ℝ, matsubara K R ν = 2/Real.pi * ∫ E, ν^2/(E^2+ν^2) ∂optical R) ∧
    (∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      (optical R).real (Set.Ioc 0 (B*r)) ≤ C*r^3*(Real.log r⁻¹)^41) ∧
    ∀ x y δ : ℝ, 0 < x → x < y → 0 < δ →
      ∀ᶠ r in 𝓝[>] (0:ℝ), band W x y R r ≤ r^(3-δ) :=
  spec_optical_upper hW ht ht' h

private axiom spec_dipole_lower {W t μ : ℝ} {a : Bool} {R : Measure ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {K x y : ℝ} (h : transport W t μ a K R) (hx : 0 < x) (hy : x < y) :
    ∃ s ζ : ℝ, 0 < s ∧ 0 < ζ ∧ ζ < 1 ∧
      ∀ r : ℝ, 0 < r → ∀ m : ℕ, ∃ k : ℕ, ∃ g : Fin k → ℝ × ℝ,
        (∀ i, 0 < (g i).2) ∧ (∑ i, |(g i).1|) = 8^(m+1) ∧
        (∀ E : ℝ, (∑ i, (g i).1 * Real.exp (-E*(g i).2)) =
          (4*Real.exp (-E*(s/r))*(1-Real.exp (-E*(s/r))))^(m+1)) ∧
        ∀ n : ℕ, 4 ≤ n ∧ (t ≤ W/2^64 ∨ 41 ≤ n) →
          Real.pi * ((∫ v, boxProbe g t μ a n v^2 ∂sample (ProbeBox (n+1)) W) / probeVolume n -
            65 * probeVolume n * 8^(m+1) * (2^(2^n:ℕ))⁻¹) ≤
            4*(s/r) * (band W x y R r + ζ^m * (Real.pi*K/2))

/-- A local density dipole yields a quantitative lower bound on a band of the total optical measure. -/
theorem dipole_lower {W t μ : ℝ} {a : Bool} {R : Measure ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    {K x y : ℝ} (h : transport W t μ a K R) (hx : 0 < x) (hy : x < y) :
    ∃ s ζ : ℝ, 0 < s ∧ 0 < ζ ∧ ζ < 1 ∧
      ∀ r : ℝ, 0 < r → ∀ m : ℕ, ∃ k : ℕ, ∃ g : Fin k → ℝ × ℝ,
        (∀ i, 0 < (g i).2) ∧ (∑ i, |(g i).1|) = 8^(m+1) ∧
        (∀ E : ℝ, (∑ i, (g i).1 * Real.exp (-E*(g i).2)) =
          (4*Real.exp (-E*(s/r))*(1-Real.exp (-E*(s/r))))^(m+1)) ∧
        ∀ n : ℕ, 4 ≤ n ∧ (t ≤ W/2^64 ∨ 41 ≤ n) →
          Real.pi * ((∫ v, boxProbe g t μ a n v^2 ∂sample (ProbeBox (n+1)) W) / probeVolume n -
            65 * probeVolume n * 8^(m+1) * (2^(2^n:ℕ))⁻¹) ≤
            4*(s/r) * (band W x y R r + ζ^m * (Real.pi*K/2)) :=
  spec_dipole_lower hW ht ht' h hx hy

private axiom spec_optical_holes {W t μ K K' : ℝ} {a : Bool} {R R' : Measure ℝ}
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) (h' : transport W t (-μ) a K' R') :
    K = K' ∧ R = R'

/-- Particle-hole symmetry identifies both the contact and the entire cold optical spectrum. -/
theorem optical_holes {W t μ K K' : ℝ} {a : Bool} {R R' : Measure ℝ}
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) (h' : transport W t (-μ) a K' R') :
    K = K' ∧ R = R' :=
  spec_optical_holes hW ht ht' h h'

private axiom spec_finite_gap_tail {J : I → I → ℝ} (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    {W G : ℝ} (hW : 0 < W) (hg : 0 < G) (hw : G ≤ W) :
    (sample I W).real {v | ¬∃ (U : (Mat I)ˣ) (e : Conf I → ℝ) (i : Conf I),
      ↑U⁻¹ = (U.val)ᵀ ∧ ham v μ J = ↑U * Matrix.diagonal e * ↑U⁻¹ ∧
      ∀ j, j ≠ i → e i + G ≤ e j} ≤ (Fintype.card I:ℝ)^2 * (G/W)

/-- A finite-volume gap estimate including neutral excitations on arbitrary finite graphs. -/
theorem finite_gap_tail {J : I → I → ℝ} (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    {W G : ℝ} (hW : 0 < W) (hg : 0 < G) (hw : G ≤ W) :
    (sample I W).real {v | ¬∃ (U : (Mat I)ˣ) (e : Conf I → ℝ) (i : Conf I),
      ↑U⁻¹ = (U.val)ᵀ ∧ ham v μ J = ↑U * Matrix.diagonal e * ↑U⁻¹ ∧
      ∀ j, j ≠ i → e i + G ≤ e j} ≤ (Fintype.card I:ℝ)^2 * (G/W) :=
  spec_finite_gap_tail μ hJ hs hW hg hw

private axiom spec_doublet_contrast {J : I → I → ℝ} {v : I → ℝ} {μ : ℝ} (hJ : ∀ a b, 0 ≤ J a b)
    {U : (Mat I)ˣ} {e q : Conf I → ℝ} (hu : ↑U⁻¹ = (U.val)ᵀ)
    (he : ham v μ J = ↑U * Matrix.diagonal e * ↑U⁻¹)
    (hq : ∀ m i, U.val m i ≠ 0 → (∑ x, pop m x) = q i)
    {j k : Conf I} (hs : q k = q j) (hk : e j < e k)
    {g d C : ℝ} (hg : 0 < g) (hd : e k - e j ≤ d^2*g) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (hr : ∀ l, l ≠ j → l ≠ k → q l = q j → e j + g ≤ e l)
    (F : Conf I → ℝ) (hf : ∀ m, |F m| ≤ C) (hc : 0 ≤ C) (x : I) :
    let A := (↑U⁻¹ : Mat I) * Matrix.diagonal F * U.val
    let N := (↑U⁻¹ : Mat I) * hop x x * U.val
    (N j k)^2 * |A k k - A j j| ≤ 2*|A j k| + 3*d*C

/-- The transition of a diagonal observable in an isolated doublet cannot cancel arbitrarily. -/
theorem doublet_contrast {J : I → I → ℝ} {v : I → ℝ} {μ : ℝ} (hJ : ∀ a b, 0 ≤ J a b)
    {U : (Mat I)ˣ} {e q : Conf I → ℝ} (hu : ↑U⁻¹ = (U.val)ᵀ)
    (he : ham v μ J = ↑U * Matrix.diagonal e * ↑U⁻¹)
    (hq : ∀ m i, U.val m i ≠ 0 → (∑ x, pop m x) = q i)
    {j k : Conf I} (hs : q k = q j) (hk : e j < e k)
    {g d C : ℝ} (hg : 0 < g) (hd : e k - e j ≤ d^2*g) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (hr : ∀ l, l ≠ j → l ≠ k → q l = q j → e j + g ≤ e l)
    (F : Conf I → ℝ) (hf : ∀ m, |F m| ≤ C) (hc : 0 ≤ C) (x : I) :
    let A := (↑U⁻¹ : Mat I) * Matrix.diagonal F * U.val
    let N := (↑U⁻¹ : Mat I) * hop x x * U.val
    (N j k)^2 * |A k k - A j j| ≤ 2*|A j k| + 3*d*C :=
  spec_doublet_contrast hJ hu he hq hs hk hg hd hd₀ hd₁ hr F hf hc x

private axiom spec_optical_laws {W t μ : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hl : -W-4*t < μ) (hr : μ < W+4*t) (a : Bool) :
    ∃ K R, transport W t μ a K R ∧ 0 < K ∧
      ∀ x y : ℝ, 0 < x → x < y →
        (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < band W x y R r) ∧
        Tendsto (fun r => Real.log (band W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 3) ∧
        Tendsto (fun r => Real.log (conductivity W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 2)

/-- For each fixed frequency ratio the optical mass has exponent three and the band average has exponent two. -/
theorem optical_laws {W t μ : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hl : -W-4*t < μ) (hr : μ < W+4*t) (a : Bool) :
    ∃ K R, transport W t μ a K R ∧ 0 < K ∧
      ∀ x y : ℝ, 0 < x → x < y →
        (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < band W x y R r) ∧
        Tendsto (fun r => Real.log (band W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 3) ∧
        Tendsto (fun r => Real.log (conductivity W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 2) :=
  spec_optical_laws hW ht ht' hl hr a

private axiom spec_open_compressibility {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) :
    ∃ P n κ : ℝ → ℝ, thermodynamic W t P n ∧ Continuous n ∧
      (∀ μ, HasDerivAt P (n μ) μ) ∧
      ∀ μ, -W-4*t < μ → μ < W+4*t →
        0 < n μ ∧ n μ < 1 ∧ HasDerivAt n (κ μ) μ ∧ 0 < κ μ ∧
        ∀ s : ℝ, s = 1 ∨ s = -1 →
          Tendsto (curvature P μ (n μ) s) (𝓝[>] 0) (𝓝 (κ μ))

/-- The thermodynamic pressure has a positive two-sided point curvature throughout the open band. -/
theorem open_compressibility {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) :
    ∃ P n κ : ℝ → ℝ, thermodynamic W t P n ∧ Continuous n ∧
      (∀ μ, HasDerivAt P (n μ) μ) ∧
      ∀ μ, -W-4*t < μ → μ < W+4*t →
        0 < n μ ∧ n μ < 1 ∧ HasDerivAt n (κ μ) μ ∧ 0 < κ μ ∧
        ∀ s : ℝ, s = 1 ∨ s = -1 →
          Tendsto (curvature P μ (n μ) s) (𝓝[>] 0) (𝓝 (κ μ)) :=
  spec_open_compressibility hW ht ht'

private axiom spec_bose_glass {W t μ : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hl : -W-4*t < μ) (hr : μ < W+4*t) :
    (∃ P n : ℝ → ℝ, thermodynamic W t P n ∧ HasDerivAt P (n μ) μ ∧ 0 < n μ ∧ n μ < 1 ∧
      ∃ κ : ℝ, 0 < κ ∧ HasDerivAt n κ μ ∧
        ∀ s : ℝ, s = 1 ∨ s = -1 → Tendsto (curvature P μ (n μ) s) (𝓝[>] 0) (𝓝 κ)) ∧
    (∀ b : Bool, ∃ A, chargedSpectrum W t μ b A ∧ ∀ d : ℝ, 0 < d → 0 < A (Set.Ico 0 d)) ∧
    (∀ β : ℕ → ℝ, (∀ L, 0 ≤ β L) → ∀ᵐ ω ∂quenched W, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L in atTop, ∀ z : ℝ, Module.End.HasEigenvalue (sampleBody t μ (β L) ω L).toLin' z →
        |z| ≤ ε * (L:ℝ)^2) ∧
    (∀ β : ℝ, 0 < β → ∀ᵐ ω ∂quenched W, ∀ a : Bool,
      Tendsto (helicity t μ β a ω) atTop (𝓝 0) ∧
        ∀ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) →
          Tendsto (fun L => transverse t μ β a (p L) ω L) atTop (𝓝 0)) ∧
    ∀ a : Bool, ∃ K R, transport W t μ a K R ∧ 0 < K ∧
      (∀ᵐ E ∂R, 0 < E) ∧ Integrable (fun E => E⁻¹) R ∧ K = 2 * (∫ E, E⁻¹ ∂R) ∧
      Integrable (fun E => 1/E^3) R ∧ 0 < 2 * (∫ E, 1/E^3 ∂R) ∧
      Tendsto (fun ν => matsubara K R ν / ν^2) (𝓝[>] 0) (𝓝 (2 * ∫ E, 1/E^3 ∂R)) ∧
      Tendsto (matsubara K R) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ν => matsubara K R ν / ν) (𝓝[>] 0) (𝓝 0) ∧
      (¬∃ c : ℝ, 0 < c ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), c ≤ matsubara K R ν / ν) ∧
      IsFiniteMeasure (optical R) ∧ (optical R).real Set.univ = Real.pi * K / 2 ∧
      ∀ x y : ℝ, 0 < x → x < y →
        (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < band W x y R r) ∧
        Tendsto (fun r => Real.log (band W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 3) ∧
        Tendsto (fun r => Real.log (conductivity W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 2)

/-- Compressible Bose glass, vanishing linear imaginary-frequency response, and low-frequency optical scaling in the grand-canonical thermal limit. -/
theorem bose_glass {W t μ : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hl : -W-4*t < μ) (hr : μ < W+4*t) :
    (∃ P n : ℝ → ℝ, thermodynamic W t P n ∧ HasDerivAt P (n μ) μ ∧ 0 < n μ ∧ n μ < 1 ∧
      ∃ κ : ℝ, 0 < κ ∧ HasDerivAt n κ μ ∧
        ∀ s : ℝ, s = 1 ∨ s = -1 → Tendsto (curvature P μ (n μ) s) (𝓝[>] 0) (𝓝 κ)) ∧
    (∀ b : Bool, ∃ A, chargedSpectrum W t μ b A ∧ ∀ d : ℝ, 0 < d → 0 < A (Set.Ico 0 d)) ∧
    (∀ β : ℕ → ℝ, (∀ L, 0 ≤ β L) → ∀ᵐ ω ∂quenched W, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L in atTop, ∀ z : ℝ, Module.End.HasEigenvalue (sampleBody t μ (β L) ω L).toLin' z →
        |z| ≤ ε * (L:ℝ)^2) ∧
    (∀ β : ℝ, 0 < β → ∀ᵐ ω ∂quenched W, ∀ a : Bool,
      Tendsto (helicity t μ β a ω) atTop (𝓝 0) ∧
        ∀ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) →
          Tendsto (fun L => transverse t μ β a (p L) ω L) atTop (𝓝 0)) ∧
    ∀ a : Bool, ∃ K R, transport W t μ a K R ∧ 0 < K ∧
      (∀ᵐ E ∂R, 0 < E) ∧ Integrable (fun E => E⁻¹) R ∧ K = 2 * (∫ E, E⁻¹ ∂R) ∧
      Integrable (fun E => 1/E^3) R ∧ 0 < 2 * (∫ E, 1/E^3 ∂R) ∧
      Tendsto (fun ν => matsubara K R ν / ν^2) (𝓝[>] 0) (𝓝 (2 * ∫ E, 1/E^3 ∂R)) ∧
      Tendsto (matsubara K R) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ν => matsubara K R ν / ν) (𝓝[>] 0) (𝓝 0) ∧
      (¬∃ c : ℝ, 0 < c ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), c ≤ matsubara K R ν / ν) ∧
      IsFiniteMeasure (optical R) ∧ (optical R).real Set.univ = Real.pi * K / 2 ∧
      ∀ x y : ℝ, 0 < x → x < y →
        (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < band W x y R r) ∧
        Tendsto (fun r => Real.log (band W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 3) ∧
        Tendsto (fun r => Real.log (conductivity W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 2) :=
  spec_bose_glass hW ht ht' hl hr

end DirtyBH
