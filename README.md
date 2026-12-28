# Bose Glass and Quadratic Scaling of Band-Averaged Optical Conductivity in the Two-Dimensional Disordered Hard-Core Bose–Hubbard Model

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves the existence
of a compressible, gapless, non-condensed Bose glass phase and Mott-type
low-frequency band-averaged optical scaling in the two-dimensional hard-core
Bose–Hubbard model with independent uniform on-site disorder on the square
lattice. All observables are evaluated directly in the full grand-canonical
Gibbs trace over the $2^{\lvert I \rvert}$-dimensional occupation basis, with
zero magnetic flux and zero nearest-neighbor density interaction. Because the
model is genuinely two-dimensional and interacting, it cannot be reduced to free
fermions by a Jordan–Wigner transformation.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module inventory](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Model, order of limits, and main results

Set the lattice spacing, elementary charge, $\hbar$, and $k_{\mathrm{B}}$ to
one. On a finite set $I$ with occupation basis $\mathrm{Conf}(I) = I \to \lbrace 0, 1 \rbrace$,
hard-core lowering operators $b_i$, and occupation numbers $n_i = b_i^\dagger b_i$,
the Hamiltonian for site energies $v_i \in \mathbb{R}$, chemical potential
$\mu \in \mathbb{R}$, and nonnegative hopping amplitudes $J_{ij} \ge 0$ is

$$
H = \sum_{i \in I} (v_i - \mu) n_i - \sum_{i, j \in I} J_{ij} b_i^\dagger b_j.
$$

On the periodic $L \times L$ square torus $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$
(for $L \ge 3$, each ordered nearest-neighbor pair enters once with amplitude
$t > 0$), site energies are restricted from a single infinite sample
$\omega \in [-W, W]^{\mathbb{Z}^2}$ drawn from the product uniform law
$\mathbb{P}_W$ on $[-W, W]$ ($W > 0$). Auxiliary finite-volume estimates also
apply on arbitrary induced finite subgraphs $D \subset \mathbb{Z}^2$.

All thermodynamic and response observables follow a fixed physical order of
limits: **volume first ($L \to \infty$) at fixed inverse temperature $\beta > 0$,
then cooling ($\beta \to \infty$), and finally the low-frequency limit
($\nu \downarrow 0$ or $r \downarrow 0$)**. Throughout the strong-disorder open
band

$$
W > 0, \qquad 0 < \frac{t}{W} \le \frac{1}{850}, \qquad -W - 4t < \mu < W + 4t,
$$

the flagship theorem [`DirtyBH.bose_glass`](Challenge.lean#L831) and its 30
companion theorems establish the following properties in the same model and
grand-canonical thermal limit:

| Physical observable | Formalized result |
| --- | --- |
| Pressure, density, and compressibility | At each $\beta > 0$, almost surely simultaneously for all $\mu \in \mathbb{R}$, $`P_L(\beta, \mu) \to p_\beta(\mu)`$ and $`n_L(\beta, \mu) \to m_\beta(\mu) = p'_\beta(\mu)`$, cooling to $P(\mu)$ and continuous $`n(\mu) = P'(\mu)`$. On $(-W - 4t, W + 4t)$, $0 < n(\mu) < 1$ and $`0 < \kappa(\mu) = n'(\mu) < \infty`$ agrees with both one-sided point curvatures $`\lim_{h \downarrow 0} \frac{2}{h^2}[P(\mu + sh) - P(\mu) - s h n(\mu)]`$ ($s = \pm 1$). For $t/W \le 2^{-64}$ and $\lvert \mu \rvert < W/2$, $\lvert \kappa(\mu) - 1/(2W) \rvert \le 1/(2048 W)$. |
| Charged excitation spectra | Spatially averaged local particle-addition and particle-removal correlations yield finite nonnegative spectral measures $A_\pm$ supported on $[0, \infty)$ with $A_\pm([0, d)) > 0$ for every $d > 0$ (both charge gaps vanish). |
| One-body density matrix | For any pre-specified sequence $\beta_L \ge 0$, almost surely every eigenvalue $z$ of the one-body density matrix satisfies $\lvert z \rvert \le 5 L$ eventually (hence $\lvert z \rvert \le \varepsilon L^2$ for every $\varepsilon > 0$): no Bose–Einstein condensation / ODLRO. |
| Static stiffness on both axes | At each fixed $\beta > 0$, almost surely on both axes, both the one-turn Peierls helicity modulus and every joint long-wavelength transverse response ($L \to \infty$ with $p_L \to 0$) converge to $0$. |
| Imaginary-frequency optical response | On each axis, the per-area diamagnetic contact $K > 0$ and unique finite positive current measure $R$ on $(0, \infty)$ exist (invariant under $\mu \mapsto -\mu$), satisfy the exact sum rule $K = 2 \int E^{-1}\,\mathrm{d}R(E)$, vanishing Drude weight $D = \lim_{\nu \downarrow 0} F_\nu = 0$, vanishing linear slope $\lim_{\nu \downarrow 0} F_\nu / \nu = 0$ (excluding any positive linear metallic lower bound), and finite third inverse moment $\int E^{-3}\,\mathrm{d}R(E) < \infty$ with $F_\nu / \nu^2 \to 2 \int E^{-3}\,\mathrm{d}R(E) > 0$. |
| Positive-frequency optical scaling | The conductivity measure $\mathrm{d}\lambda(E) = (\pi / E)\,\mathrm{d}R(E)$ has total weight $\lambda((0, \infty)) = \pi K / 2$, obeys the cumulative upper bound $\lambda((0, B r]) \le C_B r^3 (\log r^{-1})^{41}$ for small $r > 0$, and on every fixed-ratio open band $(x W r, y W r)$ ($0 < x < y$) satisfies $\lambda((x W r, y W r)) > 0$ eventually, $\log \lambda((x W r, y W r)) / \log r \to 3$, and $\log[\lambda((x W r, y W r)) / ((y - x) W r)] / \log r \to 2$ as $r \downarrow 0$. |

### Scope and boundaries

All optical exponents concern open frequency bands $(x W r, y W r)$ divided by
their physical width $(y - x) W r$ in the zero-temperature limit taken after the
infinite-volume limit. No claim is made regarding absolute continuity of
$\lambda$, pointwise real-axis conductivity exponents, identification of exact
logarithmic prefactors, positive-temperature DC conductivity, finite on-site
repulsion $U < \infty$, the band endpoints $\mu = \pm(W + 4t)$, or weak disorder
$t/W > 1/850$.

## Verified theorems

[`comparator.json`](comparator.json) specifies 31 comparison targets in the
`DirtyBH` namespace. [`Challenge.lean`](Challenge.lean) (858 physical lines,
46,513 bytes) imports only `Mathlib`, shares its public definition preamble
verbatim with the 11 specification modules under `DirtyBH/`, and places one
`private axiom spec_*` of exact target type at each theorem slot.
[`Solution.lean`](Solution.lean) proves all 31 targets across 403 project
modules without importing `Challenge.lean`, contains zero `sorry` placeholders,
and uses only Lean's three standard axioms (`propext`, `Classical.choice`, and
`Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`DirtyBH.local_holes`](Challenge.lean#L303) | Exact single-site particle–hole transformation exchanging lowering/raising operators and shifting `diagE`. | [Conjugation.lean](DirtyBH/Conjugation.lean#L15) |
| [`DirtyBH.thermal_cut`](Challenge.lean#L318) | Two-replica thermal Green-function cut inequality on any finite graph, retaining exterior diagonal terms. | [Solution.lean](Solution.lean#L16) |
| [`DirtyBH.susceptibility_cut`](Challenge.lean#L336) | Integrated thermal susceptibility cut inequality, valid both inside and across the cut boundary. | [Solution.lean](Solution.lean#L27) |
| [`DirtyBH.subgraph_green`](Challenge.lean#L354) | Exact cancellation of disconnected exterior sites in both `green` and `susc`. | [Solution.lean](Solution.lean#L36) |
| [`DirtyBH.number_test`](Challenge.lean#L372) | Bounding every site-to-site susceptibility by $8/\eta$ whenever the total thermal particle number changes by at most $1/2$ across $\mu \pm \eta$. | [Solution.lean](Solution.lean#L47) |
| [`DirtyBH.susceptibility_tail`](Challenge.lean#L388) | Full-box exceptional probability $\le 2 \lvert I \rvert^2 (\eta / W)$ for independent uniform disorder at fixed $\beta \ge 0$. | [Solution.lean](Solution.lean#L56) |
| [`DirtyBH.torus_decay`](Challenge.lean#L404) | Multiscale Green-function decay uniform in $\tau$ on `Torus L` for $t/W \le 1/850$ ($n \ge 41$) and $t/W \le 2^{-64}$ ($n \ge 0$). | [Solution.lean](Solution.lean#L65) |
| [`DirtyBH.lattice_decay`](Challenge.lean#L420) | Same multiscale Green-function decay on arbitrary finite induced subgraphs $D \subset \mathbb{Z}^2$. | [Solution.lean](Solution.lean#L75) |
| [`DirtyBH.body_spectrum`](Challenge.lean#L434) | Almost-sure subextensive bound $\lvert z \rvert \le 5 L$ for every one-body density-matrix eigenvalue along any pre-specified sequence $\beta_L \ge 0$. | [Solution.lean](Solution.lean#L85) |
| [`DirtyBH.absence_of_odlro`](Challenge.lean#L446) | Almost-sure absence of macroscopic one-body eigenvalues ($\lvert z \rvert \le \varepsilon L^2$ eventually for all $\varepsilon > 0$). | [Solution.lean](Solution.lean#L92) |
| [`DirtyBH.finite_cooling`](Challenge.lean#L460) | Zero-temperature cooling and locally uniform convergence of $\mu$-derivatives of disorder-averaged finite-box occupations on $\lvert \mu \rvert < W/2$ ($t/W \le 2^{-64}$). | [Solution.lean](Solution.lean#L99) |
| [`DirtyBH.central_compressibility`](Challenge.lean#L477) | Thermodynamic pressure, cooling, and quantitative compressibility $\lvert \kappa(\mu) - 1/(2W) \rvert \le 1/(2048 W)$ with matching one-sided point curvatures on $\lvert \mu \rvert < W/2$ ($t/W \le 2^{-64}$). | [Solution.lean](Solution.lean#L121) |
| [`DirtyBH.four_point`](Challenge.lean#L494) | Connected directed four-point thermal correlation bound on arbitrary finite graphs, including coincident sites. | [Solution.lean](Solution.lean#L135) |
| [`DirtyBH.charged_spectra`](Challenge.lean#L506) | Existence of finite nonnegative particle-addition and particle-removal spectral measures $A_\pm$ via volume limit then cooling. | [Solution.lean](Solution.lean#L144) |
| [`DirtyBH.both_gaps_zero`](Challenge.lean#L515) | Vanishing of both physical charge gaps ($A_\pm([0, d)) > 0$ for all $d > 0$) throughout $-W - 4t < \mu < W + 4t$. | [Solution.lean](Solution.lean#L149) |
| [`DirtyBH.phase_curvature`](Challenge.lean#L526) | Exact second-derivative Peierls curvature identity yielding contact plus integrated thermal current response. | [Solution.lean](Solution.lean#L156) |
| [`DirtyBH.static_stiffness`](Challenge.lean#L540) | Almost-sure vanishing of both axial helicity moduli and every joint long-wavelength transverse response ($L \to \infty$, $p_L \to 0$) at fixed $\beta > 0$. | [Solution.lean](Solution.lean#L163) |
| [`DirtyBH.two_edge_cut`](Challenge.lean#L559) | Finite-graph comparison for two directed hops at distinct or coincident imaginary times across a cut boundary. | [Solution.lean](Solution.lean#L172) |
| [`DirtyBH.current_limits`](Challenge.lean#L579) | Volume limit followed by cooling for the per-area diamagnetic contact and total parallel current correlation. | [Solution.lean](Solution.lean#L184) |
| [`DirtyBH.optical_measure`](Challenge.lean#L594) | Existence and uniqueness of the limiting contact $K$ and current spectral measure $R$ governing all imaginary frequencies $\nu > 0$. | [Solution.lean](Solution.lean#L198) |
| [`DirtyBH.zero_transport`](Challenge.lean#L608) | Strict positivity $R((-\infty, 0]) = 0$, sum rule $K = 2 \int E^{-1}\,\mathrm{d}R$, $\int E^{-2}\,\mathrm{d}R < \infty$, $D = 0$, and $F_\nu / \nu \to 0$. | [Solution.lean](Solution.lean#L206) |
| [`DirtyBH.inverse_cube`](Challenge.lean#L623) | Finite third inverse moment $\int E^{-3}\,\mathrm{d}R < \infty$ and quadratic Matsubara asymptotics $F_\nu / \nu^2 \to 2 \int E^{-3}\,\mathrm{d}R$ (strictly positive when $K > 0$). | [Solution.lean](Solution.lean#L217) |
| [`DirtyBH.central_bose_glass`](Challenge.lean#L650) | Combined Bose-glass theorem in the central regime $t/W \le 2^{-64}$, $\lvert \mu \rvert < W/2$, including $K > 0$ and strictly positive quadratic coefficient. | [Solution.lean](Solution.lean#L226) |
| [`DirtyBH.optical_upper`](Challenge.lean#L680) | Total optical weight $\lambda((0, \infty)) = \pi K / 2$, Lorentzian kernel representation, cumulative upper bound $O(r^3 (\log r^{-1})^{41})$, and band upper bound $r^{3 - \delta}$. | [Solution.lean](Solution.lean#L263) |
| [`DirtyBH.dipole_lower`](Challenge.lean#L703) | Variational transfer bounding an open optical band from below by the mean square of a local finite-box density dipole. | [Solution.lean](Solution.lean#L279) |
| [`DirtyBH.optical_holes`](Challenge.lean#L722) | Particle–hole invariance $(K, R)(\mu) = (K, R)(-\mu)$ of the limiting contact and cold current spectrum. | [Solution.lean](Solution.lean#L293) |
| [`DirtyBH.finite_gap_tail`](Challenge.lean#L735) | Finite-volume ground-state gap tail $\le \lvert I \rvert^2 (G / W)$ on arbitrary finite graphs, including neutral excitations. | [Solution.lean](Solution.lean#L300) |
| [`DirtyBH.doublet_contrast`](Challenge.lean#L755) | Isolated-doublet diagonal contrast inequality preventing destructive cancellation of diagonal observables. | [Solution.lean](Solution.lean#L308) |
| [`DirtyBH.optical_laws`](Challenge.lean#L777) | Strictly positive $K$, eventual positivity of $\lambda((x W r, y W r))$, optical mass exponent $3$, and band-averaged conductivity exponent $2$ throughout the open band. | [Solution.lean](Solution.lean#L325) |
| [`DirtyBH.open_compressibility`](Challenge.lean#L795) | Strict finite positive compressibility $\kappa(\mu) = n'(\mu)$ matching both one-sided point curvatures across the entire open band $-W - 4t < \mu < W + 4t$. | [Solution.lean](Solution.lean#L339) |
| [`DirtyBH.bose_glass`](Challenge.lean#L831) | Unified flagship theorem combining compressibility, both vanishing charge gaps, absence of ODLRO, vanishing static stiffness, zero Drude weight, vanishing linear slope, strictly positive quadratic coefficient, and optical exponents $3$ and $2$ throughout the open band. | [Solution.lean](Solution.lean#L358) |

## Reading the specification

| Section of `Challenge.lean` | Key definitions |
| --- | --- |
| [Occupation basis and Hamiltonian](Challenge.lean#L11) | `Conf`, `Mat`, `lower`, `pop`, `diagE`, `holes`, `hop`, `ham`, `restrictJ`, `heat`, `part`, `rawG`, `green`, `susc`. |
| [Square lattice, torus, and disorder law](Challenge.lean#L55) | `Site`, `Torus`, `law`, `sample`, `circ`, `radius`, `bond`, `gridDist`, `gridBond`, `periodic`, `latticeBox`. |
| [Infinite sample and one-body density matrix](Challenge.lean#L88) | `quenched`, `place`, `window`, `oneBody`, `sampleBody`. |
| [Thermodynamic pressure and compressibility](Challenge.lean#L103) | `pressureL`, `occupationL`, `thermodynamic`, `curvature`. |
| [Charged local spectra](Challenge.lean#L125) | `chargedL`, `typical`, `chargedSpectrum`. |
| [Peierls phases and static curvature](Challenge.lean#L142) | `complexify`, `phased`, `freePhase`, `flow`, `contact`, `paired`, `static`. |
| [Helicity modulus and transverse probe](Challenge.lean#L171) | `axis`, `direction`, `twist`, `helicity`, `transverse`. |
| [Diamagnetic contact and total current](Challenge.lean#L200) | `dia`, `current`. |
| [Lehmann spectrum and Matsubara response](Challenge.lean#L216) | `currentLines`, `kernelJ`, `matsubara`, `transport`. |
| [Optical measure and frequency bands](Challenge.lean#L255) | `optical`, `band`, `conductivity`. |
| [Local density-dipole probe](Challenge.lean#L270) | `probeSquare`, `ProbeBox`, `inProbe`, `boxProbe`, `probeVolume`. |

## Proof overview

1. **Two-replica thermal cuts and particle-number test.** Duplicating the
   occupation space and tracking single-particle arcs yields normalized Green
   function, susceptibility, connected four-point, and two-edge comparison
   inequalities with exact cancellation of disconnected exterior sites
   (`DirtyBH.Wire`, `DirtyBH.Block`). A fugacity-shift estimate converts any
   small change $\le 1/2$ in the total thermal particle number across
   $\mu \pm \eta$ into the uniform susceptibility bound $8/\eta$ and a
   Markov tail bound $2 \lvert I \rvert^2 \eta / W$ (`DirtyBH.HC`).
2. **Scalar barrier contours and multiscale localization up to $t/W \le 1/850$.**
   At $t/W \le 2^{-64}$, 16-fold multiscale induction runs directly from scale
   $n = 0$. To reach $t/W \le 1/850$, scalar Schur elimination with nonpositive
   pivots zeroed out yields fractional-moment estimates on two local test
   classes (radii $26$ and $3$), excluding long bad chains (contraction factor
   $0.8834$ over length $303$) and launching through 10 warmup and 33 bridge
   coarsenings directly onto scale $16^{41}$ (`DirtyBH.Barrier`,
   `DirtyBH.Scale`). Borel–Cantelli and Gershgorin row sums immediately yield
   $\lvert z \rvert \le 5 L$ for all one-body eigenvalues.
3. **Thermodynamics, full-band compressibility, and vanishing charge gaps.**
   Integrating the almost-sure occupation limit over $\mu$ fixes the quenched
   pressure and cooling limit for all $\mu \in \mathbb{R}$ (`DirtyBH.Pressure`).
   In the central band ($t/W \le 2^{-64}$, $\lvert \mu \rvert < W/2$), face
   differentiation around the single-site baseline $1/(2W)$ gives
   $\lvert \kappa(\mu) - 1/(2W) \rvert \le 1/(2048 W)$. Across the full open
   band at $t/W \le 1/850$, a thermal double-commutator identity supplies
   inverse-polynomial occupation slack on fixed disorder faces so box
   derivatives converge uniformly on $\lvert \mu \rvert < 2W$
   (`DirtyBH.FacePin`), while finite-volume charge-transition wells plus
   particle–hole symmetry $\kappa(\mu) = \kappa(-\mu)$ force $\kappa(\mu) > 0$
   everywhere on $(-W - 4t, W + 4t)$ (`DirtyBH.Jump`). Reweighting chemical
   potential against any putative exponential decay then proves
   $A_\pm([0, d)) > 0$ for all $d > 0$ (`DirtyBH.Charge`).
4. **Static stiffness, current measure, sum rules, and cubic upper bound.**
   Gradient Ward identities and spatial second-moment bounds eliminate both the
   one-turn helicity modulus and joint long-wavelength transverse response at
   every fixed $\beta > 0$ (`DirtyBH.Optics`). Holomorphic strip uniqueness
   recovers the unique cold current measure $R$ and contact $K$ from the
   finite-temperature Lehmann lines (`DirtyBH.Spectral`, `DirtyBH.Optics`).
   Dynamic polarization bounds prove $R((-\infty, 0]) = 0$, the sum rule
   $K = 2 \int E^{-1}\,\mathrm{d}R$, $D = 0$, and $F_\nu / \nu \to 0$. A
   canonical-sector neutral-excitation estimate yields the polarization tail
   $O(u^{-2} (\log u)^{41})$, establishing both $\int E^{-3}\,\mathrm{d}R < \infty$
   (hence $F_\nu / \nu^2 \to 2 \int E^{-3}\,\mathrm{d}R$) and the cumulative
   optical bound $\lambda((0, B r]) \le C_B r^3 (\log r^{-1})^{41}$
   (`DirtyBH.Neutral`, `DirtyBH.Optics`).
5. **Variational dipole transfer and resonant-doublet optical lower bound.**
   Testing the positive-semidefinite, zero-row-sum cooled density Gram matrix
   against sample-dependent periodic waves transfers the mean square of a
   finite-box local dipole to any open optical band $(x W r, y W r)$
   (`DirtyBH.Band`). Constructing isolated resonant doublets in the lower half
   of the open band via neutral-inclusive finite-volume gap tails, deterministic
   background translations, relative crossing continuation, and the
   isolated-doublet diagonal contrast bound (`DirtyBH.Res`)—extended to
   $\mu > 0$ by particle–hole symmetry (`DirtyBH.Hole`)—supplies the matching
   $r^{3 + \delta}$ lower bound, pinning the band exponents to $3$ and $2$ and
   simultaneously proving $K > 0$.

See [`docs/Proof.md`](docs/Proof.md) for the complete mathematical guide and
[`docs/Modules.md`](docs/Modules.md) for the 405-file module inventory.

## Verification

Offline integrity, metadata, source-rule, and manifest checks (no Lean
installation required):

```sh
python3 -B scripts/check.py --manifest
```

The complete clean single-pass Linux `x86_64` verification (Lean 4.36.0, Mathlib
v4.36.0, Lean default kernel, and `con-ron --jobs=2 --verified` on all 31
targets, accepting 68,366 exported declarations in 1,029 seconds with 0 errors
and 0 warnings) and `PalomarSubmission` static audit are documented in
[`docs/Verification.md`](docs/Verification.md).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
