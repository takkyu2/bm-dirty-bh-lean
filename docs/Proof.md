# Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module inventory](Modules.md) ·
[Verification](Verification.md)

This document traces the mathematical architecture of all 31 formalized theorems
in the `DirtyBH` namespace directly through the Lean 4 source modules under
[`DirtyBH/`](../DirtyBH/). Every theorem is proved from first principles on the
full grand-canonical occupation basis using only Lean's three standard axioms.

## 1. Model, occupation basis, and particle–hole symmetry

The specification preamble is split across eleven linear modules
(`DirtyBH/Statement.lean` through `DirtyBH/Probe.lean`) whose body matches lines
11–291 of [`Challenge.lean`](../Challenge.lean) verbatim:

* **Basis and Hamiltonian** (`DirtyBH/Statement.lean`): On any finite site set
  $I$, configurations are functions $m : I \to \mathrm{Bool}$ (`Conf I`),
  operators are real matrices indexed by `Conf I` (`Mat I`), `lower i` is the
  hard-core annihilation operator $b_i$, `hop i j = (lower i)ᵀ * lower j` is
  $b_i^\dagger b_j$, and
  $H = \mathrm{diag}(\sum_i (v_i - \mu) n_i) - \sum_{i,j} J_{ij} b_i^\dagger b_j$.
  The thermal propagator is $E(u) = \exp(-u H)$ (`heat`), the partition
  function is $Z = \mathrm{Tr}\,E(\beta)$ (`part`), the normalized thermal
  Green function is
  $G(x, y; u) = Z^{-1} \mathrm{Tr}[E(\beta - u) b_y E(u) b_x^\dagger]$
  (`green`), and the integrated susceptibility is
  $X(x, y) = \int_0^\beta G(x, y; u)\,\mathrm{d}u$ (`susc`).
* **Particle–hole conjugation** (`DirtyBH/Conjugation.lean`,
  `DirtyBH/HoleMean.lean`, `DirtyBH/HoleOptics.lean`): Bitwise inversion
  `holes m i = !(m i)` conjugates $b_i \mapsto b_i^\dagger$ and shifts
  `diagE v μ (holes m) = ∑_j (v_j - μ) + diagE (-v) (-μ) m`
  ([`DirtyBH.local_holes`](../Challenge.lean#L303)). Because the disorder law
  $\mathrm{Unif}[-W, W]$ is even, reversing $v \mapsto -v$ identifies the
  disorder-averaged occupations $n(\mu) = 1 - n(-\mu)$, the compressibilities
  $\kappa(\mu) = \kappa(-\mu)$, the local dipole mean squares, and the cold
  optical transport pair $(K, R)(\mu) = (K, R)(-\mu)$
  ([`DirtyBH.optical_holes`](../Challenge.lean#L722)).

## 2. Two-replica switching cuts and correlation inequalities

The 28-module `DirtyBH.Wire` layer and 3-module `DirtyBH.Block` layer establish
exact finite-graph correlation bounds for any nonnegative hopping matrix
$J_{ij} \ge 0$ without sign problems:

* **Doubled occupation space and leg switching** (`Tensor`, `Cell`, `Action`,
  `Wire`, `Sew`, `Switch`, `Arcs`, `ArcsHeat`, `Duhamel`, `Exponential`,
  `Positive`): Tensoring two copies of `Conf I` yields a componentwise
  nonnegative expansion for thermal heat kernels. Rewiring open creation/removal
  legs across the boundary of a subset $D \subset I$ while leaving exterior
  diagonal potentials intact produces the unnormalized switching inequality and,
  after dividing by $Z_H Z_K$, the normalized Green-function cut
  ([`DirtyBH.thermal_cut`](../Challenge.lean#L318), `Cut.normalized_cut`).
* **Integrated susceptibility and exterior cancellation** (`Wrap`, `Split`,
  `Factor`, `FullSusc`): Integrating over the two circular imaginary-time arcs
  yields the susceptibility cut
  ([`DirtyBH.susceptibility_cut`](../Challenge.lean#L336), `Wrap.integrated_cut`).
  Whenever hoppings crossing $\partial D$ are set to zero (`restrictJ D J`), the
  exterior traces factor out identically in numerator and denominator, proving
  exact cancellation of disconnected exterior sites
  ([`DirtyBH.subgraph_green`](../Challenge.lean#L354), `Block.embedding`).
* **Connected four-point and two-edge cuts** (`Quad`, `Wick`, `CrossFour`,
  `MarkEdges`, `Leak`): Extending the two-replica switching to two directed hops
  gives the connected four-point inequality
  ([`DirtyBH.four_point`](../Challenge.lean#L494), `Wire.quad_cut`) and the
  finite-graph two-edge cut error $4(\mathrm{cost}(k) + \mathrm{cost}(i))$
  ([`DirtyBH.two_edge_cut`](../Challenge.lean#L559), `Wire.four_leak`).

## 3. Thermal particle-number test and multiscale localization

### 3.1 Full-box susceptibility tail (`DirtyBH.HC`)

Because the total particle number $N = \sum_i n_i$ commutes with $H$, shifting
$\mu \mapsto \mu \pm \eta$ multiplies $E(\beta)$ by the fugacity factor
$\exp(\pm \beta \eta N)$ (`Number.lean`). In `Tilt.lean`, rounding the midpoint
of $\langle N \rangle_{\mu + \eta}$ and $\langle N \rangle_{\mu - \eta}$ to an
integer $k$ shows that whenever
$\langle N \rangle_{\mu + \eta} - \langle N \rangle_{\mu - \eta} \le 1/2$, the
Green function decays exponentially from both endpoints of $[0, \beta]$:
$G(x, y; u) \le 4(e^{-\eta u} + e^{-\eta(\beta - u)})$ for $\beta \eta \ge 1$,
integrating to $X(x, y) \le 8/\eta$ for all $x, y \in I$
([`DirtyBH.number_test`](../Challenge.lean#L372)). Averaging the monotone
change $\langle N \rangle_{\mu + \eta} - \langle N \rangle_{\mu - \eta}$ over
the uniform disorder cube $[-W, W]^I$ via a boundary-shell shift gives
expectation $\le \lvert I \rvert^2 (\eta / W)$, so Markov's inequality proves
the full-box tail bound
$\mathbb{P}(\exists x, y,\; X(x, y) > 8/\eta) \le 2 \lvert I \rvert^2 (\eta / W)$
for $0 < \eta \le W$ (`Mean`, `Law`, `Averaging`,
[`DirtyBH.susceptibility_tail`](../Challenge.lean#L388)).

### 3.2 Direct multiscale induction at $t/W \le 2^{-64}$ (`DirtyBH.Scale`)

Setting scales $L_n = 16^n$, failure probabilities $\mathrm{fail}(n) = 2^{-P(n)}$
with $P(n) = 40 + 16 n + 2^n$, decay rates $\mathrm{rate}(n) = 2^{-A(n)}$ with
$A(n) = 10 \cdot 4^n$, and energy widths $W / 2^{T(n)}$ with
$T(n) = 6 + 16 n + P(n)$ (`Constants.lean`), the susceptibility cut upgrades
two disjoint good $L_n$-balls plus a global susceptibility bound into an
$L_{n+1}$-ball bound (`Step.lean`, `Disjoint.lean`). At $t/W \le 2^{-64}$,
scale $n = 0$ closes immediately and induction produces `torus_decay` and
`lattice_decay` for all $n \ge 0$ (`Boxes.success`).

### 3.3 Scalar barrier contours up to $t/W \le 1/850$ (`DirtyBH.Barrier`)

To reach the concrete strong-disorder threshold $t/W \le 1/850$, the 34-module
`DirtyBH.Barrier` layer replaces the direct $n = 0$ start by a deterministic
scalar comparison plus fractional-moment contour analysis:

1. **Scalar Schur elimination** (`SchurSolve`, `SchurTrap`, `Clip`, `Sparse`,
   `ScalarCut`, `AxisTilt`, `SlopeBound`): Eliminating sites recursively while
   discarding nonpositive pivots produces a nonnegative scalar majorant for the
   susceptibility that requires no conditioning on the site being averaged.
2. **Fractional-moment local tests and chain counting** (`PivotMean`,
   `SolveMean`, `Drain`, `Risk`, `SideMean`, `Obstacle`, `LocalTest`,
   `RouteCount`): Using two test classes (radius $26$ and radius $3$) with
   weighted row contraction $\le 0.8834$ (`RouteCount.touch_row`), chains of
   length $303$ fail with probability at most $2^{-35}$ on any graph of at most
   $2^{33}$ sites. Outside any long chain, a separating contour attenuates
   susceptibilities by $2^{-140}$ across distance $\ge 32768$
   (`Basin`, `BarrierCut`, `Seed`).
3. **Warmup and bridge coarsening** (`Net`, `PatchStep`, `Shuttle`, `Warmup`,
   `Bridge`, `Launch`): Ten 32-fold warmup coarsenings
   ($\mathrm{unitA}(n) = 4096 \cdot 32^n$, $n = 0, \dots, 10$) followed by
   thirty-three 8-fold bridge coarsenings
   ($\mathrm{unitB}(n) = \mathrm{unitA}(10) \cdot 8^n$, $n = 0, \dots, 33$)
   land exactly on $L_{41} = 16^{41} = 8\,\mathrm{unitB}(33)$ with failure
   probability $\le \mathrm{fail}(41)$ and rate $\le \mathrm{rate}(41)$
   (`Launch.launch`). Standard 16-fold induction then continues for all
   $n \ge 41$ (`Boxes.success_wide`), proving
   [`DirtyBH.torus_decay`](../Challenge.lean#L404) and
   [`DirtyBH.lattice_decay`](../Challenge.lean#L420).

### 3.4 Absence of macroscopic one-body eigenvalues (`Samples`, `Rows`)

Choosing the deterministic scale $\ell(L) = \lfloor \log_{256} L \rfloor$ gives
$L_{\ell(L)}^2 \le L$, $\mathrm{rate}(\ell(L)) \le L^{-1}$, and
$\sum_L L^2\,\mathrm{fail}(\ell(L)) < \infty$. For any pre-specified sequence
$\beta_L \ge 0$, Borel–Cantelli (`Samples.typical`) gives an almost-sure event
on which every row sum of the one-body density matrix satisfies
$\sum_y \lvert \rho_L(x, y) \rvert \le 4 L + L^2 \cdot L^{-1} = 5 L$
eventually. By Gershgorin's bound (`Rows.row_limit`), every eigenvalue satisfies
$\lvert z \rvert \le 5 L$ ([`DirtyBH.body_spectrum`](../Challenge.lean#L434)),
hence $\lvert z \rvert \le \varepsilon L^2$ for every $\varepsilon > 0$
([`DirtyBH.absence_of_odlro`](../Challenge.lean#L446)).

## 4. Thermodynamic pressure, compressibility, and charged spectra

### 4.1 Quenched pressure and central compressibility (`DirtyBH.Pressure`)

Using two-point cut comparisons (`First`, `Trim`, `Series`, `WrapBox`, `Shell`,
`Mix`, `Average`), finite-box disorder-averaged occupations converge uniformly
in $\mu$ at each $\beta \ge 0$ to a continuous density $m_\beta(\mu) \in [0, 1]$,
and along the quenched infinite sample $n_L(\beta, \mu) \to m_\beta(\mu)$
simultaneously for all $\mu \in \mathbb{R}$ almost surely. Integrating
$\partial_\mu P_L = n_L$ from a low-chemical-potential anchor where $P_L$ is
uniformly bounded via kinetic-energy comparison (`Kinetic`, `Primitive`) yields
simultaneous almost-sure convergence $P_L(\beta, \mu) \to p_\beta(\mu)$ for all
$\mu \in \mathbb{R}$, cooling as $\beta \to \infty$ to $P(\mu)$ and continuous
$n(\mu) = P'(\mu)$ (`Pressure.temperature_order`).

Differentiating the disorder-averaged occupation of a finite box with respect
to $\mu$ converts $\partial_\mu \mathbb{E}[n_x]$ into a sum of face differences
at $v_i = \pm W$ (`Variation`, `Free`, `Face`, `Atom`, `Pinned`, `Resample`,
`Flux`, `Compare`, `Cold`, `Uniform`). At $t/W \le 2^{-64}$ and
$\lvert \mu \rvert < W/2$, finite-box derivatives converge locally uniformly in
$\beta \to \infty$ ([`DirtyBH.finite_cooling`](../Challenge.lean#L460)) and as
a geometric series in box scale around the single-site baseline
$\mathrm{boxD}(0) = 1/(2W)$, yielding
$\lvert \kappa(\mu) - 1/(2W) \rvert \le 1/(2048 W)$ and matching one-sided
point curvatures via L'Hôpital's rule (`Slope`, `Curvature`,
[`DirtyBH.central_compressibility`](../Challenge.lean#L477)).

### 4.2 Full-band compressibility (`DirtyBH.FacePin`, `DirtyBH.Jump`)

Extending $\kappa(\mu) > 0$ to $t/W \le 1/850$ and the entire open band
$-W - 4t < \mu < W + 4t$ requires two separate ingredients:

1. **Uniform face differentiation without central restriction**
   (`ThermalMoment`, `PinSite`, `PinTilt`, `PinForce`, `PinGuard`, `PinTight`,
   `PinRegular`, `PinPrice`, `PinLimit`, `PinSlope`): A finite-volume thermal
   double-commutator inequality (`ThermalMoment.double_comm`) enforces an
   inverse-polynomial occupation slack on every site adjacent to a bond of
   strength $t$, enabling one free-ball cut on each pair of distant sites even
   when one coordinate is pinned to a face $v_i = \pm W$. Consequently, the
   box-derivative sequence `boxD` converges uniformly on the entire open
   interval $\lvert \mu \rvert < 2 W$ to $\kappa(\mu) = n'(\mu)$, matching both
   one-sided point curvatures (`PinSlope.regular`, `PinSlope.curvature_both`).
2. **Strict positivity throughout the open band** (`JumpSlide`, `JumpWeight`,
   `JumpWell`, `TorusCells`, `JumpCost`, `JumpLimit`, `JumpLaw`): For
   $-W - 4t < \mu \le 0$, constructing an isolated finite-volume resonant well
   hosting a charge transition (sharing the `Chamber`/`WideCore`/`Sweep`
   machinery developed for the optical lower bound) forces a macroscopic sum of
   torus local derivatives exceeding the finite-volume approximation error
   $3 \varepsilon_n / W$, proving $\kappa(\mu) > 0$ (`JumpLimit.kappa_left`).
   Exact particle–hole evenness $\kappa(\mu) = \kappa(-\mu)$ extends strict
   positivity to $[0, W + 4t)$ (`JumpLaw.positive`), establishing
   [`DirtyBH.open_compressibility`](../Challenge.lean#L795).

### 4.3 Gapless particle and hole spectra (`DirtyBH.Charge`, `DirtyBH.Spectral`)

Complete monotonicity (positive-definiteness of finite-box Laplace kernels via
`Moment`, `FiniteMeasure`, `Laplace`, `Modes`) and volume-then-cooling
convergence (`Spatial`, `BulkSource`, `Charged`) construct finite nonnegative
spectral measures $A_\pm$ supported on $[0, \infty)$ representing the cooled
spatially averaged particle-addition and particle-removal correlations
([`DirtyBH.charged_spectra`](../Challenge.lean#L506)). If $A_\pm([0, d)) = 0$
for some $d > 0$, then the cooled correlator decays as $O(e^{-d u})$; comparing
occupation changes across $\mu \pm a$ ($2a \le d$) via thermal particle-number
concentration and four-point bounds (`Variance`, `Slice`, `Threshold`,
`Reweight`, `Purity`, `Crossing`, `CompareSource`, `Gap`) then forces
$n(\mu \pm a) = n(\mu)$, contradicting $\kappa(\mu) > 0$. Hence
$A_\pm([0, d)) > 0$ for all $d > 0$
([`DirtyBH.both_gaps_zero`](../Challenge.lean#L515)).

## 5. Static stiffness, current spectral measure, and optical upper bound

### 5.1 Peierls curvature and vanishing static stiffness (`DirtyBH.Optics`)

Differentiating the Peierls-perturbed real trace $\mathrm{Re}\,\mathrm{Tr}\,e^{-\beta H(\theta)}$
twice at $\theta = 0$ via Duhamel's formula (`CExp`, `Peierls`, `PhaseVar`,
`Kubo`) proves [`DirtyBH.phase_curvature`](../Challenge.lean#L526). Using the
gradient Ward identity on the torus (`Ward`, `Link`, `Axis`, `TorusResponse`)
and summing weighted two-point bounds (`Count`, `Frequencies`, `Weighted`,
`StaticBound`), the transverse probe obeys
$\lvert \mathrm{transverse}_L(p) \rvert \le C(t)\,\beta\,(\lvert p \rvert + 12/L)$
on the high-probability good event, proving almost-sure vanishing of both the
one-turn helicity modulus ($p = 0$) and every joint limit $L \to \infty$,
$p_L \to 0$ at fixed $\beta > 0$
([`DirtyBH.static_stiffness`](../Challenge.lean#L540)).

### 5.2 Current limits, Lehmann measure, Drude weight, and cubic upper bound

Two-edge cuts establish almost-sure volume convergence and cooling of the
per-area diamagnetic contact and total parallel current correlation
(`EmbedPair`, `Interior`, `PatchMean`, `ObsLimit`, `Readout`, `CurrentTail`,
`CurrentLimit`, [`DirtyBH.current_limits`](../Challenge.lean#L579)). Extracting
ultralimit cluster measures from the finite-volume orthogonal Lehmann
decompositions (`Ultralimit`, `Strip`, `StripLimit`, `Support`, `Lines`,
`ThermalJ`, `OpticalLaw`) and identifying them by uniqueness of bilateral
Laplace transforms on a holomorphic strip yields the unique transport pair
$(K, R)$ ([`DirtyBH.optical_measure`](../Challenge.lean#L594)).

Dynamic polarization Ward identities (`DensitySlope`, `MomentWard`, `Mixed`,
`DynamicWard`, `Ramp`, `Polarization`, `PolarBound`, `Arch`, `SumRule`,
`Inverse`) express the ramp integral in terms of the bounded cooled polarization
moment $P_{\mathrm{cold}}(u)$, proving $R(\lbrace 0 \rbrace) = 0$ (hence
$R$ is supported on $`(0, \infty)`$), the exact sum rule
$K = 2 \int E^{-1}\,\mathrm{d}R(E)$, finiteness of $\int E^{-2}\,\mathrm{d}R$,
vanishing Drude weight $D = \lim_{\nu \downarrow 0} F_\nu = 0$, and vanishing
linear slope $\lim_{\nu \downarrow 0} F_\nu / \nu = 0$
([`DirtyBH.zero_transport`](../Challenge.lean#L608)).

To go beyond $E^{-2}$, the 15-module `DirtyBH.Neutral` layer bounds neutral
canonical-sector excitations by combining site variations with uniform shifts
of the disorder vector (`ConvexTrace`, `Block`, `BlockPos`, `BlockDiff`,
`BlockAvg`, `Sectors`, `GrandBlock`, `Inactive`, `NeutralCost`, `Translate`,
`NeutralMean`, `NeutralPair`, `ColdTail`, `TimeCost`, `LogDecay`), proving
$\lvert P_{\mathrm{cold}}(u) \rvert \le C(W) (\log u)^{41} / u^2$ for large
$u$. Fubini's theorem on $\int_0^\infty P_{\mathrm{cold}}(u)\,\mathrm{d}u$
then proves $\int E^{-3}\,\mathrm{d}R < \infty$ and
$F_\nu / \nu^2 \to 2 \int E^{-3}\,\mathrm{d}R$ (`Cubic`,
[`DirtyBH.inverse_cube`](../Challenge.lean#L623)), while testing the positive-frequency
measure $\mathrm{d}\lambda(E) = (\pi/E)\,\mathrm{d}R(E)$ on $(0, B r]$ against
$e^{-E/r} / E^2$ gives $\lambda((0, \infty)) = \pi K / 2$ and
$\lambda((0, B r]) \le C_B r^3 (\log r^{-1})^{41}$ (`OpticalMass`, `Exponents`,
[`DirtyBH.optical_upper`](../Challenge.lean#L680)). In the central regime, a
ray-chaining hopping argument (`DirtyBH.Mobility`) separately establishes
$K > 0$, completing [`DirtyBH.central_bose_glass`](../Challenge.lean#L650).

## 6. Variational dipole transfer and resonant-doublet lower bound

### 6.1 Local density-dipole transfer (`DirtyBH.Band`)

For any open frequency band $(x W r, y W r)$ ($0 < x < y$), the filter
$f(E) = [4 e^{-s E / r}(1 - e^{-s E / r})]^{m+1}$ vanishes at $E = 0$, lies in
$[0, 1]$ on $[0, \infty)$, and decays geometrically ($\le \zeta^m$) outside the
band (`Bump`, `FilterBand`, `Packet`). Testing the positive-semidefinite,
zero-row-sum cooled density Gram matrix (`Gram`, `GramMean`, `GramCut`) against
sample-dependent periodic cosine and sine waves (`Harmonic`, `TestWave`,
`ScoreBound`, `ScoreCut`, `ScoreLocal`) and choosing the amplitude proportional
to the finite-box coordinate-weighted dipole (`Dipole`, `DipoleMean`,
`Transfer`) yields [`DirtyBH.dipole_lower`](../Challenge.lean#L703), bounding
the band mass $\lambda((x W r, y W r))$ from below by the disorder-averaged
squared local dipole minus controlled cutoff errors.

### 6.2 Neutral-inclusive gap tail, doublet contrast, and resonant doublets (`DirtyBH.Res`)

To supply the matching lower bound on the squared local dipole at all
sufficiently small scales $r = e^{-u}$, the 166-module `DirtyBH.Res` layer
constructs resonant two-level pairs inside the lower half $-W - 4t < \mu \le 0$
(with $\mu > 0$ recovered via particle–hole symmetry):

1. **Neutral-inclusive finite-volume gap tail** (`Word`, `MatrixUnit`,
   `Resolve`, `Rate`, `Exchange`, `DefectSwap`, `TraceCost`, `FullGap`,
   `Counts`, `Isolation`, `GapTail`): Extending the chemical-potential swing
   bound to neutral transitions within the same charge sector proves that on
   any finite graph $I$ with symmetric $J \ge 0$, the probability that the
   ground state lacks a spectral gap $G \in (0, W]$ above all other eigenstates
   is at most $\lvert I \rvert^2 (G / W)$
   ([`DirtyBH.finite_gap_tail`](../Challenge.lean#L735)).
2. **Isolated-doublet diagonal contrast** (`Ket`, `Rayleigh`, `Orientation`,
   `DiagonalPlane`, `PlaneBound`, `Contrast`): Using entrywise nonpositivity of
   off-diagonal Hamiltonian entries, projecting the componentwise absolute value
   of the excited doublet state onto the two-dimensional doublet plane yields
   $(N_{jk})^2 \lvert A_{kk} - A_{jj} \rvert \le 2 \lvert A_{jk} \rvert + 3 d C$
   for every bounded diagonal observable $A$
   ([`DirtyBH.doublet_contrast`](../Challenge.lean#L755)), preventing destructive
   cancellation of the dipole transition matrix element.
3. **Resonant doublet construction and open-band assembly** (`Chamber`,
   `BuildWell`, `WideCore`, `Quartet`, `Spacing`, `Relative`, `Tune`,
   `SquareBound`, `Sweep`, `SweepTail`, `Lane`, `ResonantSignal`, `Signal`):
   Deterministic background translations isolate a gapped reservoir around two
   separated hard-core wells (`Chamber`, `BuildWell`, `WideCore`, `Spacing`);
   relative derivative continuation tunes the doublet splitting into the target
   logarithmic frequency shell (`Relative`, `SplitPath`, `Tune`) while
   `doublet_contrast` guarantees a non-cancelling dipole amplitude. Integrating
   over the two tuning coordinates gives a lower bound $\ge e^{-(2+d) u}$ for
   every $d > 0$ (`ResonantSignal`), which combined with `dipole_lower` and
   `optical_upper` proves both $K > 0$ and the exact band exponents $3$ and $2$
   ([`DirtyBH.optical_laws`](../Challenge.lean#L777)). Combining
   `open_compressibility`, `both_gaps_zero`, `absence_of_odlro`,
   `static_stiffness`, `zero_transport`, `inverse_cube`, `optical_upper`, and
   `optical_laws` completes [`DirtyBH.bose_glass`](../Challenge.lean#L831).
