module

public import DirtyBH.JumpLaw

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped Matrix MatrixOrder BigOperators

namespace DirtyBH

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Thermal Green-function cut inequality on the full occupation basis, retaining exterior diagonal terms. -/
theorem thermal_cut {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (D : Finset I) (x y : I) (hx : x ∈ D) {β u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    |green H β u x y - (if y ∈ D then green K β u x y else 0)| ≤
      ∑ i, ∑ j, if i ∉ D ∧ j ∈ D then J i j *
        ((∫ s in (0:ℝ)..u, green K β s x j * green H β (u-s) i y) +
         (∫ s in (0:ℝ)..β-u, green K β (s+u) x j * green H β (β-s) i y)) else 0 :=
  Wire.normalized_cut v μ hJ D x y hx hu hb

/-- Integrated susceptibility cut inequality, also valid when the target lies inside the cut. -/
theorem susceptibility_cut {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (D : Finset I) (x y : I) (hx : x ∈ D) {β : ℝ} (hb : 0 ≤ β) :
    let H := ham v μ J
    let K := ham v μ (restrictJ D J)
    |susc H β x y - (if y ∈ D then susc K β x y else 0)| ≤
      ∑ i, ∑ j, if i ∉ D ∧ j ∈ D then J i j * (susc K β x j * susc H β i y) else 0 :=
  Wire.integrated_cut v μ hJ D x y hx hb

/-- A disconnected exterior cancels exactly in both normalized observables. -/
theorem subgraph_green {K : Type} [Fintype K] [DecidableEq K]
    (v : K → ℝ) (μ : ℝ) (J : K → K → ℝ) (D : Finset K)
    {f : I → K} (hf : Function.Injective f) (hD : ∀ j, j ∈ D ↔ j ∈ Set.range f)
    {β : ℝ} (hb : 0 ≤ β) (x y : I) :
    (∀ u, green (ham v μ (restrictJ D J)) β u (f x) (f y) =
      green (ham (v ∘ f) μ (fun i j => J (f i) (f j))) β u x y) ∧
    susc (ham v μ (restrictJ D J)) β (f x) (f y) =
      susc (ham (v ∘ f) μ (fun i j => J (f i) (f j))) β x y :=
  Block.embedding v μ J hf hD hb x y

/-- A small change of the total thermal population controls every susceptibility. -/
theorem number_test {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    {β η : ℝ} (hb : 0 ≤ β) (he : 0 < η)
    (hm : let N := fun H : Mat I => (∑ m, (∑ i, pop m i) * heat H β m m) / part H β
          N (ham v (μ+η) J) - N (ham v (μ-η) J) ≤ 1/2)
    (x y : I) : susc (ham v μ J) β x y ≤ 8/η :=
  HC.response_control v μ hJ hs hb he hm x y

/-- The full-box exceptional probability for independent uniform disorder at fixed temperature. -/
theorem susceptibility_tail {J : I → I → ℝ} (μ : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    {β W η : ℝ} (hb : 0 ≤ β) (hW : 0 < W) (he : 0 < η) (hw : η ≤ W) :
    let ρ := (ENNReal.ofReal (2*W))⁻¹ • volume.restrict (Set.Icc (-W) W)
    (Measure.pi (fun _ : I => ρ)).real {v | ∃ x y, 8/η < susc (ham v μ J) β x y} ≤
      2 * (Fintype.card I:ℝ)^2 * (η/W) :=
  HC.control_prob μ hJ hs hb hW he hw

/-- One event controls all distant targets and imaginary times for a prescribed temperature. -/
theorem torus_decay {L : ℕ} {W t β : ℝ} (hW : 0 < W)
    (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 ≤ β) (μ : ℝ) (n : ℕ)
    (hn : t ≤ W/2^64 ∨ 41 ≤ n) (x : Torus L) :
    (sample (Torus L) W).real {v | ∃ y u, 16^n ≤ radius x y ∧ u ∈ Set.Icc 0 β ∧
      ((2:ℝ)^(10 * 4^n : ℕ))⁻¹ < green (periodic t μ v) β u x y} ≤
      ((2:ℝ)^(40 + 16*n + 2^n : ℕ))⁻¹ :=
  hn.elim (fun h => Scale.long_probability hW ht h hb μ n (Scale.torus ht.le) x)
    (fun h => Scale.long_wide hW ht ht' hb μ n h (Scale.torus ht.le) x)

/-- The same bound on arbitrary induced finite subsets of the square lattice. -/
theorem lattice_decay (D : Finset Site) {W t β : ℝ} (hW : 0 < W)
    (ht : 0 < t) (ht' : t ≤ W/850) (hb : 0 ≤ β) (μ : ℝ) (n : ℕ)
    (hn : t ≤ W/2^64 ∨ 41 ≤ n) (x : D) :
    (sample D W).real {v | ∃ (y : D) (u : ℝ), 16^n ≤ gridDist x y ∧ u ∈ Set.Icc 0 β ∧
      ((2:ℝ)^(10 * 4^n : ℕ))⁻¹ < green (latticeBox D t μ v) β u x y} ≤
      ((2:ℝ)^(40 + 16*n + 2^n : ℕ))⁻¹ :=
  hn.elim (fun h => Scale.long_probability hW ht h hb μ n (Scale.plane D ht.le) x)
    (fun h => Scale.long_wide hW ht ht' hb μ n h (Scale.plane D ht.le) x)

/-- A subextensive bound for every eigenvalue of the physical one-body density matrix. -/
theorem body_spectrum {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (β : ℕ → ℝ) (hb : ∀ L, 0 ≤ β L) :
    ∀ᵐ ω ∂quenched W, ∀ᶠ L in atTop, ∀ z : ℝ,
      Module.End.HasEigenvalue (sampleBody t μ (β L) ω L).toLin' z → |z| ≤ 5 * L :=
  Scale.no_large_eigen hW ht ht' μ β hb

/-- Absence of macroscopic eigenvalues almost surely for each prescribed temperature sequence. -/
theorem absence_of_odlro {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (β : ℕ → ℝ) (hb : ∀ L, 0 ≤ β L) :
    ∀ᵐ ω ∂quenched W, ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ z : ℝ,
      Module.End.HasEigenvalue (sampleBody t μ (β L) ω L).toLin' z → |z| ≤ ε * (L:ℝ)^2 :=
  Scale.subextensive hW ht ht' μ β hb

/-- Cooling and locally uniform convergence of derivatives of averaged finite-volume occupations. -/
theorem finite_cooling (D : Finset Site) {W t : ℝ} (hW : 0 < W)
    (ht : 0 < t) (ht' : t ≤ W/2^64) (x : D) :
    let F := fun (β μ : ℝ) => ∫ v, green (latticeBox D t μ v) β β x x ∂sample D W
    ∃ f d : ℝ → ℝ, (∀ μ, Tendsto (fun β => F β μ) atTop (𝓝 (f μ))) ∧
      TendstoLocallyUniformlyOn (fun β => deriv (F β)) d atTop {μ | |μ| < W/2} ∧
      ∀ μ, |μ| < W/2 → HasDerivAt f (d μ) μ := by
  let J := Scale.sub (gridBond t) D
  have g := Scale.plane D ht.le
  have h : ∀ i, J i i = 0 := by simp [J,Scale.sub,gridBond]
  refine ⟨Pressure.cm W J x,Pressure.cdm W J x,Pressure.m_limit hW g.nn g.symm x,
    ?_,fun μ hm => Pressure.cm_deriv g hW ht' h x hm⟩
  have hl := Pressure.derivative_lu g hW ht' h x
  rw [Metric.tendstoLocallyUniformlyOn_iff] at hl ⊢
  intro ε he μ hm
  obtain ⟨s,hs,hβ⟩ := hl ε he μ hm
  refine ⟨s,hs,?_⟩
  filter_upwards [hβ,eventually_ge_atTop 0] with β hb hp ν hn
  change dist _ (deriv (Pressure.m W J β x) ν) < ε
  rw [(Pressure.m_deriv hW g.nn hp x ν).deriv]
  exact hb ν hn

/-- Quenched pressure, cooling and both positive point curvatures on an open interval at nonzero hopping. -/
theorem central_compressibility {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/2^64) :
    ∃ P n κ : ℝ → ℝ, thermodynamic W t P n ∧ Continuous n ∧
      (∀ μ, HasDerivAt P (n μ) μ) ∧
      ∀ μ, |μ| < W/2 → HasDerivAt n (κ μ) μ ∧ 0 < κ μ ∧
        |κ μ - 1/(2*W)| ≤ 1/(2048*W) ∧
        ∀ s : ℝ, s = 1 ∨ s = -1 →
          Tendsto (curvature P μ (n μ) s) (𝓝[>] 0) (𝓝 (κ μ)) :=
  ⟨Pressure.bulkP W t,Pressure.filling W t,Pressure.kappa W t,
    Pressure.temperature_order hW ht (Pressure.wider hW ht'),
    Pressure.filling_cont hW ht (Pressure.wider hW ht'),Pressure.bulkP_deriv hW ht (Pressure.wider hW ht'),
    fun _ hm => ⟨Pressure.filling_deriv hW ht ht' hm,Pressure.kappa_pos hW ht ht' hm.le,
      Pressure.kappa_bound hW ht ht' hm.le,fun _ hs => Pressure.curvature_limit hW ht ht' hm hs⟩⟩

/-- The connected directed four-point bound, including coincident sites. -/
theorem four_point {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    {β u : ℝ} (hu : 0 ≤ u) (hb : u ≤ β) (i j k l : I) :
    let H := ham v μ J
    |Matrix.trace (heat H (β-u) * hop i j * heat H u * hop k l) * part H β -
      Matrix.trace (heat H β * hop i j) * Matrix.trace (heat H β * hop k l)| ≤
      rawG H β (β-u) i l * rawG H β u k j :=
  Wire.quad_cut v μ hJ hu hb i j k l

/-- Physical local source spectra from the volume limit and cooling at any fixed potential. -/
theorem charged_spectra {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (b : Bool) : ∃ A, chargedSpectrum W t μ b A :=
  Charge.exists_spectrum hW ht ht' μ b

/-- Every physical addition or removal spectrum reaches zero throughout the open band. -/
theorem both_gaps_zero {W t μ : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hl : -W-4*t < μ) (hr : μ < W+4*t) {b : Bool} {A : Measure ℝ} (hA : chargedSpectrum W t μ b A)
    (d : ℝ) (hd : 0 < d) : 0 < A (Set.Ico 0 d) :=
  Charge.gapless hW ht ht' (FacePin.regular hW ht ht' (Jump.in_region hW ht' hl hr))
    (Jump.positive hW ht ht' hl hr) hA d hd

/-- Peierls curvature with contact and full thermal current contribution. -/
theorem phase_curvature {J : I → I → ℝ} (v : I → ℝ) (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (A : I → I → ℝ) {β : ℝ} (hb : 0 < β) :
    let H := ham v μ J
    HasDerivAt (deriv (freePhase H J A β)) (static H β J A A) 0 :=
  Optics.static_identity _ _ _ hb (Wire.part_pos v μ hJ hb.le)

/-- Both axes, one-turn twist and every joint transverse zero-wave-number limit at fixed temperature. -/
theorem static_stiffness {W t β : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (hb : 0 < β) :
    ∀ᵐ ω ∂quenched W, ∀ a : Bool,
      Tendsto (helicity t μ β a ω) atTop (𝓝 0) ∧
      ∀ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) →
        Tendsto (fun L => transverse t μ β a (p L) ω L) atTop (𝓝 0) :=
  Optics.trans_zero hW ht ht' μ hb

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
  Wire.four_leak v μ hJ hs D hu hb i j k l hi hj hk hl

/-- Spatially summed total current and contact in thermal order. -/
theorem current_limits {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) :
    ∃ (k : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (K : ℝ) (C : ℝ → ℝ),
      (∀ β ≥ 0, ∀ᵐ ω ∂quenched W, Tendsto (fun L => dia t μ β a (window L ω)) atTop (𝓝 (k β))) ∧
      (∀ u ≥ 0, ∀ β ≥ u, ∀ᵐ ω ∂quenched W, Tendsto
        (fun L => current t μ β u a (window L ω)) atTop (𝓝 (c β u))) ∧
      Tendsto k atTop (𝓝 K) ∧ ∀ u ≥ 0, Tendsto (fun β => c β u) atTop (𝓝 (C u)) :=
  ⟨fun β => Optics.bulkDia W t μ β a, fun β u => Optics.bulkJ W t μ β u a,
    Optics.coldDia W t μ a, fun u => Optics.coldJ W t μ u a,
    fun _ hb => Optics.dia_limit hW ht ht' μ hb a,
    fun _ hu _ hb => Optics.current_limit hW ht ht' μ hu hb a,
    Optics.dia_cool hW ht ht' μ a, fun _ hu => Optics.current_cool hW ht ht' μ hu a⟩

/-- Existence and uniqueness for the contact and current spectrum, including all positive imaginary frequencies. -/
theorem optical_measure {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (μ : ℝ) (a : Bool) :
    (∃ K R, transport W t μ a K R) ∧
      ∀ K K' R R', transport W t μ a K R → transport W t μ a K' R' → K = K' ∧ R = R' := by
  obtain ⟨R,hR,_⟩ := Optics.optical_law hW ht ht' μ a
  exact ⟨⟨_,R,hR⟩,fun _ _ _ _ h h' => Optics.unique_transport hW ht ht' h h'⟩

/-- Exact current sum rule, vanishing Drude weight, and sublinear imaginary-frequency response on either axis. -/
theorem zero_transport {W t μ K : ℝ} {a : Bool} {R : Measure ℝ}
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (h : transport W t μ a K R) :
    (∀ᵐ E ∂R, 0 < E) ∧ Integrable (fun E => E⁻¹) R ∧
    K = 2 * (∫ E, E⁻¹ ∂R) ∧ Integrable (fun E => 1/E^2) R ∧
    Tendsto (matsubara K R) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ν => matsubara K R ν / ν) (𝓝[>] 0) (𝓝 0) :=
  ⟨Optics.support_positive hW ht ht' h,(Optics.drude_sum hW ht ht' h).1,
    (Optics.drude_sum hW ht ht' h).2,Optics.second_inverse hW ht ht' h,
    Optics.no_metal hW ht ht' h⟩

/-- Finite third inverse moment and quadratic imaginary-axis expansion with explicit coefficient. -/
theorem inverse_cube {W t μ K : ℝ} {a : Bool} {R : Measure ℝ}
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (h : transport W t μ a K R) :
    Integrable (fun E => 1/E^3) R ∧
    Tendsto (fun ν => matsubara K R ν / ν^2) (𝓝[>] 0) (𝓝 (2 * ∫ E, 1/E^3 ∂R)) ∧
    (0 < K → 0 < 2 * ∫ E, 1/E^3 ∂R) :=
  ⟨Optics.third_inverse hW ht ht' h,Optics.quadratic_response hW ht ht' h,
    Optics.coefficient_pos hW ht ht' h⟩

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
      Tendsto (fun ν => matsubara K R ν / ν) (𝓝[>] 0) (𝓝 0) := by
  have hw := Pressure.wider hW ht'
  have hd := Pressure.filling_deriv hW ht ht' hm
  have hk := Pressure.kappa_pos hW ht ht' hm.le
  obtain ⟨h₁,h₂⟩ := Mobility.inside_band hW ht hw hd hk
  refine ⟨⟨Pressure.bulkP W t,Pressure.filling W t,Pressure.temperature_order hW ht hw,
    Pressure.bulkP_deriv hW ht hw μ,h₁,h₂,_,hk,hd,
    fun _ hs => Pressure.curvature_limit hW ht ht' hm hs⟩,?_,
    absence_of_odlro hW ht hw μ,fun _ hb => static_stiffness hW ht hw μ hb,?_⟩
  · intro b
    obtain ⟨A,ha⟩ := charged_spectra hW ht hw μ b
    exact ⟨A,ha,Charge.gapless hW ht hw hd hk ha⟩
  · intro a
    obtain ⟨K,R,h⟩ := (optical_measure hW ht hw μ a).1
    obtain ⟨hp,hi,he,_,_,hm'⟩ := zero_transport hW ht hw h
    obtain ⟨ht₁,ht₂⟩ := Mobility.quadratic_pos hW ht hw hd hk h
    obtain ⟨h₃,h₄,_⟩ := inverse_cube hW ht hw h
    exact ⟨K,R,h,ht₁,hp,hi,he,h₃,ht₂,h₄,hm'⟩

/-- Positive-frequency conductivity sum rule and cumulative cubic upper bound up to logarithms. -/
theorem optical_upper {W t μ K : ℝ} {a : Bool} {R : Measure ℝ}
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) (h : transport W t μ a K R) :
    IsFiniteMeasure (optical R) ∧ (optical R).real Set.univ = Real.pi * K / 2 ∧
    (∀ ν : ℝ, matsubara K R ν = 2/Real.pi * ∫ E, ν^2/(E^2+ν^2) ∂optical R) ∧
    (∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      (optical R).real (Set.Ioc 0 (B*r)) ≤ C*r^3*(Real.log r⁻¹)^41) ∧
    ∀ x y δ : ℝ, 0 < x → x < y → 0 < δ →
      ∀ᶠ r in 𝓝[>] (0:ℝ), band W x y R r ≤ r^(3-δ) := by
  obtain ⟨hf,hk⟩ := Optics.optical_total hW ht ht' h
  refine ⟨hf,hk,Optics.optical_kernel hW ht ht' h,?_,
    fun _ _ _ hx hy hd => Optics.band_upper hW ht ht' h hx hy hd⟩
  intro B hb
  have := Neutral.log_pos hW
  exact ⟨Real.pi * B * Real.exp B * Neutral.logPrice W,by positivity,Optics.cumulative_log hW ht ht' h hb⟩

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
  Band.filter_transfer hW ht ht' h hx hy

/-- Particle-hole symmetry identifies both the contact and the entire cold optical spectrum. -/
theorem optical_holes {W t μ K K' : ℝ} {a : Bool} {R R' : Measure ℝ}
    (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (h : transport W t μ a K R) (h' : transport W t (-μ) a K' R') :
    K = K' ∧ R = R' :=
  Hole.transport_eq hW ht ht' h h'

/-- A finite-volume gap estimate including neutral excitations on arbitrary finite graphs. -/
theorem finite_gap_tail {J : I → I → ℝ} (μ : ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    {W G : ℝ} (hW : 0 < W) (hg : 0 < G) (hw : G ≤ W) :
    (sample I W).real {v | ¬∃ (U : (Mat I)ˣ) (e : Conf I → ℝ) (i : Conf I),
      ↑U⁻¹ = (U.val)ᵀ ∧ ham v μ J = ↑U * Matrix.diagonal e * ↑U⁻¹ ∧
      ∀ j, j ≠ i → e i + G ≤ e j} ≤ (Fintype.card I:ℝ)^2 * (G/W) :=
  Res.finite_gap μ hJ hs hW hg hw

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
  by
    let B : Res.Basis (ham v μ J) := ⟨U,e,q,hu,he,hq⟩
    have h : Res.Second B j k g := ⟨fun h => hk.ne (congrArg e h.symm),hs,hk,hr⟩
    exact h.contrast hJ hg hd hd₀ hd₁ hf hc x

/-- For each fixed frequency ratio the optical mass has exponent three and the band average has exponent two. -/
theorem optical_laws {W t μ : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850)
    (hl : -W-4*t < μ) (hr : μ < W+4*t) (a : Bool) :
    ∃ K R, transport W t μ a K R ∧ 0 < K ∧
      ∀ x y : ℝ, 0 < x → x < y →
        (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < band W x y R r) ∧
        Tendsto (fun r => Real.log (band W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 3) ∧
        Tendsto (fun r => Real.log (conductivity W x y R r) / Real.log r) (𝓝[>] 0) (𝓝 2) :=
  by
    obtain ⟨K,R,h⟩ := (optical_measure hW ht ht' μ a).1
    exact ⟨K,R,h,Res.resonant_contact hW ht ht' hl hr h,
      fun _ _ hx hy => Band.signal_exponents hW ht ht' h hx hy
        (Res.resonant_signal a hW ht ht' hl hr)⟩

/-- The thermodynamic pressure has a positive two-sided point curvature throughout the open band. -/
theorem open_compressibility {W t : ℝ} (hW : 0 < W) (ht : 0 < t) (ht' : t ≤ W/850) :
    ∃ P n κ : ℝ → ℝ, thermodynamic W t P n ∧ Continuous n ∧
      (∀ μ, HasDerivAt P (n μ) μ) ∧
      ∀ μ, -W-4*t < μ → μ < W+4*t →
        0 < n μ ∧ n μ < 1 ∧ HasDerivAt n (κ μ) μ ∧ 0 < κ μ ∧
        ∀ s : ℝ, s = 1 ∨ s = -1 →
          Tendsto (curvature P μ (n μ) s) (𝓝[>] 0) (𝓝 (κ μ)) :=
  by
    refine ⟨Pressure.bulkP W t,Pressure.filling W t,Pressure.kappa W t,
      Pressure.temperature_order hW ht ht',Pressure.filling_cont hW ht ht',
      Pressure.bulkP_deriv hW ht ht',?_⟩
    intro μ hl hr
    have hm := Jump.in_region hW ht' hl hr
    have hd := FacePin.regular hW ht ht' hm
    have hk := Jump.positive hW ht ht' hl hr
    obtain ⟨h₁,h₂⟩ := Mobility.inside_band hW ht ht' hd hk
    exact ⟨h₁,h₂,hd,hk,fun _ hs => FacePin.curvature_both hW ht ht' hm hs⟩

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
  by
    obtain ⟨P,n,κ,hP,-,hd,hc⟩ := open_compressibility hW ht ht'
    obtain ⟨h₁,h₂,hn,hk,hs⟩ := hc μ hl hr
    refine ⟨⟨P,n,hP,hd μ,h₁,h₂,κ μ,hk,hn,hs⟩,?_,absence_of_odlro hW ht ht' μ,
      fun _ hb => static_stiffness hW ht ht' μ hb,?_⟩
    · intro b
      obtain ⟨A,ha⟩ := charged_spectra hW ht ht' μ b
      exact ⟨A,ha,both_gaps_zero hW ht ht' hl hr ha⟩
    intro a
    obtain ⟨K,R,h,hK,hb⟩ := optical_laws hW ht ht' hl hr a
    obtain ⟨hp,hi,he,_,hD,hm⟩ := zero_transport hW ht ht' h
    obtain ⟨h₃,h₄,h₅⟩ := inverse_cube hW ht ht' h
    obtain ⟨hfin,htotal,_⟩ := optical_upper hW ht ht' h
    refine ⟨K,R,h,hK,hp,hi,he,h₃,h₅ hK,h₄,hD,hm,?_,hfin,htotal,hb⟩
    rintro ⟨c,hpos,hlo⟩
    exact hpos.not_ge (ge_of_tendsto hm hlo)

end DirtyBH
