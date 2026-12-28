# Module Inventory

[Overview](../README.md) · [Independent specification](../Challenge.lean) · [Proofs](../Solution.lean) · [Proof guide](Proof.md) · [Verification](Verification.md)

This repository contains **405 Lean 4 `module` files** totaling **36,664 physical lines** (maximum 858 lines in [`Challenge.lean`](../Challenge.lean)). Every file under [`DirtyBH/`](../DirtyBH/) lies in the import closure of [`Solution.lean`](../Solution.lean) (403 project modules, with zero unused modules and zero dependency on `Challenge.lean`).

## Summary by namespace

| Group | Modules | Physical lines | Role |
| --- | ---: | ---: | --- |
| `Top-level` | 3 | 1,324 | Standalone specification (`Challenge.lean`), assembled proofs (`Solution.lean`), and axiom audit (`Axioms.lean`). |
| `DirtyBH` | 13 | 506 | Public specification preamble (11 modules verbatim matching `Challenge.lean`), exact particle–hole conjugation (`Conjugation.lean`), and `Grid.lean` aggregator. |
| `DirtyBH.Wire` | 28 | 3,081 | Two-replica occupation space, Duhamel heat expansions, Green-function and susceptibility cuts, connected four-point bounds, and two-edge cuts. |
| `DirtyBH.Block` | 3 | 281 | Exterior site factorization and exact subgraph embedding cancellation (`Split`, `Factor`, `EmbedPair`). |
| `DirtyBH.HC` | 8 | 761 | Total particle-number operator, fugacity tilting, thermal number test, and full-box susceptibility tail bounds. |
| `DirtyBH.Barrier` | 34 | 2,707 | Scalar Schur elimination, fractional-moment local tests, chain-length counting, separating contours, and warmup/bridge coarsening for $t/W \le 1/850$. |
| `DirtyBH.Scale` | 9 | 1,015 | Multiscale 16-fold Green-function induction on tori and induced subgraphs, Borel–Cantelli quenched sampling, and Gershgorin one-body spectral bounds. |
| `DirtyBH.Pressure` | 23 | 2,858 | Finite-volume and quenched thermodynamic pressure, occupation cooling, central-band face differentiation, and L'Hôpital point curvature. |
| `DirtyBH.FacePin` | 12 | 1,308 | Thermal double-commutator occupation slack and uniform box-derivative convergence across $\lvert \mu \rvert < 2W$ at $t/W \le 1/850$. |
| `DirtyBH.Jump` | 7 | 612 | Finite-volume charge-transition wells and particle–hole evenness proving strict compressibility $\kappa(\mu) > 0$ on $(-W - 4t, W + 4t)$. |
| `DirtyBH.Spectral` | 7 | 655 | Positive-definite Laplace measure reconstruction, ultralimit cluster measures, and holomorphic-strip uniqueness. |
| `DirtyBH.Charge` | 12 | 1,426 | Spatially averaged local particle/hole spectral measures and chemical-potential reweighting proving both charge gaps vanish. |
| `DirtyBH.Optics` | 38 | 4,093 | Peierls curvature, gradient Ward identities, vanishing static stiffness, current spectral measure, sum rules, Drude weight, $E^{-3}$ moment, and optical upper bounds. |
| `DirtyBH.Neutral` | 15 | 1,543 | Canonical-sector neutral-excitation bounds yielding the $O(u^{-2}(\log u)^{41})$ polarization tail. |
| `DirtyBH.Mobility` | 8 | 796 | Ray-chaining hopping bounds establishing strictly positive diamagnetic contact $K > 0$ in the central regime. |
| `DirtyBH.Hole` | 2 | 169 | Particle–hole invariance of disorder-averaged occupations, local dipole mean squares, and cold optical transport measures. |
| `DirtyBH.Band` | 17 | 1,592 | Exponential bump filters, periodic variational dipole transfer, and extraction of optical mass exponent $3$ and conductivity exponent $2$. |
| `DirtyBH.Res` | 166 | 11,937 | Neutral-inclusive finite-volume gap tails, isolated-doublet diagonal contrast, deterministic background shifts, resonant two-level wells, and full-band dipole lower bounds. |
| **Total** | **405** | **36,664** | Complete standalone specification, proof closure, and axiom check. |

## Complete file listing

### `Top-level` (3 files, 1,324 lines)

Standalone specification (`Challenge.lean`), assembled proofs (`Solution.lean`), and axiom audit (`Axioms.lean`).

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`Axioms.lean`](../Axioms.lean) | 66 | [`Challenge.lean`](../Challenge.lean) | 858 | [`Solution.lean`](../Solution.lean) | 400 |

### `DirtyBH` (13 files, 506 lines)

Public specification preamble (11 modules verbatim matching `Challenge.lean`), exact particle–hole conjugation (`Conjugation.lean`), and `Grid.lean` aggregator.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`Conjugation.lean`](../DirtyBH/Conjugation.lean) | 129 | [`Current.lean`](../DirtyBH/Current.lean) | 24 | [`Grid.lean`](../DirtyBH/Grid.lean) | 4 |
| [`Lehmann.lean`](../DirtyBH/Lehmann.lean) | 48 | [`Model.lean`](../DirtyBH/Model.lean) | 41 | [`Peierls.lean`](../DirtyBH/Peierls.lean) | 37 |
| [`Probe.lean`](../DirtyBH/Probe.lean) | 32 | [`Spectra.lean`](../DirtyBH/Spectra.lean) | 25 | [`Statement.lean`](../DirtyBH/Statement.lean) | 53 |
| [`States.lean`](../DirtyBH/States.lean) | 23 | [`Thermodynamics.lean`](../DirtyBH/Thermodynamics.lean) | 30 | [`Twist.lean`](../DirtyBH/Twist.lean) | 37 |
| [`Window.lean`](../DirtyBH/Window.lean) | 23 |  |  |  |  |

### `DirtyBH.Wire` (28 files, 3,081 lines)

Two-replica occupation space, Duhamel heat expansions, Green-function and susceptibility cuts, connected four-point bounds, and two-edge cuts.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`Action.lean`](../DirtyBH/Action.lean) | 100 | [`Arcs.lean`](../DirtyBH/Arcs.lean) | 57 | [`ArcsHeat.lean`](../DirtyBH/ArcsHeat.lean) | 123 |
| [`BothMarks.lean`](../DirtyBH/BothMarks.lean) | 72 | [`BothThermal.lean`](../DirtyBH/BothThermal.lean) | 72 | [`Bound.lean`](../DirtyBH/Bound.lean) | 78 |
| [`Cell.lean`](../DirtyBH/Cell.lean) | 160 | [`CrossFour.lean`](../DirtyBH/CrossFour.lean) | 107 | [`Cut.lean`](../DirtyBH/Cut.lean) | 69 |
| [`Duhamel.lean`](../DirtyBH/Duhamel.lean) | 80 | [`Exponential.lean`](../DirtyBH/Exponential.lean) | 114 | [`FullSusc.lean`](../DirtyBH/FullSusc.lean) | 71 |
| [`Generator.lean`](../DirtyBH/Generator.lean) | 114 | [`Leak.lean`](../DirtyBH/Leak.lean) | 100 | [`MarkEdges.lean`](../DirtyBH/MarkEdges.lean) | 190 |
| [`PairHeat.lean`](../DirtyBH/PairHeat.lean) | 87 | [`Positive.lean`](../DirtyBH/Positive.lean) | 114 | [`Quad.lean`](../DirtyBH/Quad.lean) | 125 |
| [`Sew.lean`](../DirtyBH/Sew.lean) | 80 | [`Shift.lean`](../DirtyBH/Shift.lean) | 51 | [`Sites.lean`](../DirtyBH/Sites.lean) | 103 |
| [`Stable.lean`](../DirtyBH/Stable.lean) | 84 | [`Stitch.lean`](../DirtyBH/Stitch.lean) | 61 | [`Switch.lean`](../DirtyBH/Switch.lean) | 225 |
| [`Tensor.lean`](../DirtyBH/Tensor.lean) | 160 | [`Wick.lean`](../DirtyBH/Wick.lean) | 177 | [`Wire.lean`](../DirtyBH/Wire.lean) | 145 |
| [`Wrap.lean`](../DirtyBH/Wrap.lean) | 162 |  |  |  |  |

### `DirtyBH.Block` (3 files, 281 lines)

Exterior site factorization and exact subgraph embedding cancellation (`Split`, `Factor`, `Block`).

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`EmbedPair.lean`](../DirtyBH/EmbedPair.lean) | 55 | [`Factor.lean`](../DirtyBH/Factor.lean) | 95 | [`Split.lean`](../DirtyBH/Split.lean) | 131 |

### `DirtyBH.HC` (8 files, 761 lines)

Total particle-number operator, fugacity tilting, thermal number test, and full-box susceptibility tail bounds.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`Averaging.lean`](../DirtyBH/Averaging.lean) | 53 | [`Edge.lean`](../DirtyBH/Edge.lean) | 67 | [`HardCore.lean`](../DirtyBH/HardCore.lean) | 84 |
| [`Law.lean`](../DirtyBH/Law.lean) | 108 | [`Mean.lean`](../DirtyBH/Mean.lean) | 91 | [`Number.lean`](../DirtyBH/Number.lean) | 129 |
| [`Schwarz.lean`](../DirtyBH/Schwarz.lean) | 88 | [`Tilt.lean`](../DirtyBH/Tilt.lean) | 141 |  |  |

### `DirtyBH.Barrier` (34 files, 2,707 lines)

Scalar Schur elimination, fractional-moment local tests, chain-length counting, separating contours, and warmup/bridge coarsening for $t/W \le 1/850$.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`AxisTilt.lean`](../DirtyBH/AxisTilt.lean) | 68 | [`BarrierCut.lean`](../DirtyBH/BarrierCut.lean) | 103 | [`Basin.lean`](../DirtyBH/Basin.lean) | 79 |
| [`Bin.lean`](../DirtyBH/Bin.lean) | 75 | [`Bridge.lean`](../DirtyBH/Bridge.lean) | 92 | [`ByRow.lean`](../DirtyBH/ByRow.lean) | 49 |
| [`Clip.lean`](../DirtyBH/Clip.lean) | 88 | [`Drain.lean`](../DirtyBH/Drain.lean) | 54 | [`Envelope.lean`](../DirtyBH/Envelope.lean) | 66 |
| [`GuardAt.lean`](../DirtyBH/GuardAt.lean) | 75 | [`Launch.lean`](../DirtyBH/Launch.lean) | 65 | [`Links.lean`](../DirtyBH/Links.lean) | 84 |
| [`LocalTest.lean`](../DirtyBH/LocalTest.lean) | 86 | [`Net.lean`](../DirtyBH/Net.lean) | 57 | [`Obstacle.lean`](../DirtyBH/Obstacle.lean) | 95 |
| [`PatchStep.lean`](../DirtyBH/PatchStep.lean) | 86 | [`PivotMean.lean`](../DirtyBH/PivotMean.lean) | 75 | [`Radial.lean`](../DirtyBH/Radial.lean) | 59 |
| [`Risk.lean`](../DirtyBH/Risk.lean) | 72 | [`RouteCount.lean`](../DirtyBH/RouteCount.lean) | 73 | [`ScalarCut.lean`](../DirtyBH/ScalarCut.lean) | 89 |
| [`SchurSolve.lean`](../DirtyBH/SchurSolve.lean) | 93 | [`SchurTrap.lean`](../DirtyBH/SchurTrap.lean) | 92 | [`Seed.lean`](../DirtyBH/Seed.lean) | 59 |
| [`SelectTests.lean`](../DirtyBH/SelectTests.lean) | 81 | [`Shuttle.lean`](../DirtyBH/Shuttle.lean) | 108 | [`SideMean.lean`](../DirtyBH/SideMean.lean) | 68 |
| [`SlopeBound.lean`](../DirtyBH/SlopeBound.lean) | 96 | [`SolveMean.lean`](../DirtyBH/SolveMean.lean) | 61 | [`SolveRow.lean`](../DirtyBH/SolveRow.lean) | 79 |
| [`Sparse.lean`](../DirtyBH/Sparse.lean) | 98 | [`Stage.lean`](../DirtyBH/Stage.lean) | 82 | [`Track.lean`](../DirtyBH/Track.lean) | 124 |
| [`Warmup.lean`](../DirtyBH/Warmup.lean) | 76 |  |  |  |  |

### `DirtyBH.Scale` (9 files, 1,015 lines)

Multiscale 16-fold Green-function induction on tori and induced subgraphs, Borel–Cantelli quenched sampling, and Gershgorin one-body spectral bounds.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`Anneal.lean`](../DirtyBH/Anneal.lean) | 56 | [`Boxes.lean`](../DirtyBH/Boxes.lean) | 134 | [`Constants.lean`](../DirtyBH/Constants.lean) | 92 |
| [`Disjoint.lean`](../DirtyBH/Disjoint.lean) | 87 | [`Geometry.lean`](../DirtyBH/Geometry.lean) | 152 | [`GridBase.lean`](../DirtyBH/GridBase.lean) | 181 |
| [`Rows.lean`](../DirtyBH/Rows.lean) | 87 | [`Samples.lean`](../DirtyBH/Samples.lean) | 125 | [`Step.lean`](../DirtyBH/Step.lean) | 101 |

### `DirtyBH.Pressure` (23 files, 2,858 lines)

Finite-volume and quenched thermodynamic pressure, occupation cooling, central-band face differentiation, and L'Hôpital point curvature.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`Atom.lean`](../DirtyBH/Atom.lean) | 113 | [`AtomBase.lean`](../DirtyBH/AtomBase.lean) | 101 | [`Average.lean`](../DirtyBH/Average.lean) | 145 |
| [`Cold.lean`](../DirtyBH/Cold.lean) | 128 | [`Compare.lean`](../DirtyBH/Compare.lean) | 175 | [`Curvature.lean`](../DirtyBH/Curvature.lean) | 63 |
| [`Face.lean`](../DirtyBH/Face.lean) | 121 | [`First.lean`](../DirtyBH/First.lean) | 201 | [`Flux.lean`](../DirtyBH/Flux.lean) | 111 |
| [`Free.lean`](../DirtyBH/Free.lean) | 128 | [`Kinetic.lean`](../DirtyBH/Kinetic.lean) | 163 | [`Mix.lean`](../DirtyBH/Mix.lean) | 175 |
| [`Pinned.lean`](../DirtyBH/Pinned.lean) | 131 | [`Primitive.lean`](../DirtyBH/Primitive.lean) | 173 | [`Refresh.lean`](../DirtyBH/Refresh.lean) | 49 |
| [`Resample.lean`](../DirtyBH/Resample.lean) | 70 | [`Series.lean`](../DirtyBH/Series.lean) | 141 | [`Shell.lean`](../DirtyBH/Shell.lean) | 85 |
| [`Slope.lean`](../DirtyBH/Slope.lean) | 185 | [`Trim.lean`](../DirtyBH/Trim.lean) | 127 | [`Uniform.lean`](../DirtyBH/Uniform.lean) | 106 |
| [`Variation.lean`](../DirtyBH/Variation.lean) | 80 | [`WrapBox.lean`](../DirtyBH/WrapBox.lean) | 87 |  |  |

### `DirtyBH.FacePin` (12 files, 1,308 lines)

Thermal double-commutator occupation slack and uniform box-derivative convergence across $\lvert \mu \rvert < 2W$ at $t/W \le 1/850$.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`PinForce.lean`](../DirtyBH/PinForce.lean) | 141 | [`PinGuard.lean`](../DirtyBH/PinGuard.lean) | 121 | [`PinLimit.lean`](../DirtyBH/PinLimit.lean) | 81 |
| [`PinLink.lean`](../DirtyBH/PinLink.lean) | 55 | [`PinMean.lean`](../DirtyBH/PinMean.lean) | 80 | [`PinPrice.lean`](../DirtyBH/PinPrice.lean) | 105 |
| [`PinRegular.lean`](../DirtyBH/PinRegular.lean) | 106 | [`PinSite.lean`](../DirtyBH/PinSite.lean) | 146 | [`PinSlope.lean`](../DirtyBH/PinSlope.lean) | 90 |
| [`PinTight.lean`](../DirtyBH/PinTight.lean) | 132 | [`PinTilt.lean`](../DirtyBH/PinTilt.lean) | 105 | [`ThermalMoment.lean`](../DirtyBH/ThermalMoment.lean) | 146 |

### `DirtyBH.Jump` (7 files, 612 lines)

Finite-volume charge-transition wells and particle–hole evenness proving strict compressibility $\kappa(\mu) > 0$ on $(-W - 4t, W + 4t)$.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`JumpCost.lean`](../DirtyBH/JumpCost.lean) | 92 | [`JumpLaw.lean`](../DirtyBH/JumpLaw.lean) | 75 | [`JumpLimit.lean`](../DirtyBH/JumpLimit.lean) | 68 |
| [`JumpSlide.lean`](../DirtyBH/JumpSlide.lean) | 100 | [`JumpWeight.lean`](../DirtyBH/JumpWeight.lean) | 118 | [`JumpWell.lean`](../DirtyBH/JumpWell.lean) | 77 |
| [`TorusCells.lean`](../DirtyBH/TorusCells.lean) | 82 |  |  |  |  |

### `DirtyBH.Spectral` (7 files, 655 lines)

Positive-definite Laplace measure reconstruction, ultralimit cluster measures, and holomorphic-strip uniqueness.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`FiniteMeasure.lean`](../DirtyBH/FiniteMeasure.lean) | 78 | [`Laplace.lean`](../DirtyBH/Laplace.lean) | 82 | [`Moment.lean`](../DirtyBH/Moment.lean) | 83 |
| [`Strip.lean`](../DirtyBH/Strip.lean) | 125 | [`StripLimit.lean`](../DirtyBH/StripLimit.lean) | 75 | [`Support.lean`](../DirtyBH/Support.lean) | 44 |
| [`Ultralimit.lean`](../DirtyBH/Ultralimit.lean) | 168 |  |  |  |  |

### `DirtyBH.Charge` (12 files, 1,426 lines)

Spatially averaged local particle/hole spectral measures and chemical-potential reweighting proving both charge gaps vanish.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`BulkSource.lean`](../DirtyBH/BulkSource.lean) | 97 | [`Charged.lean`](../DirtyBH/Charged.lean) | 97 | [`CompareSource.lean`](../DirtyBH/CompareSource.lean) | 133 |
| [`Crossing.lean`](../DirtyBH/Crossing.lean) | 97 | [`Gap.lean`](../DirtyBH/Gap.lean) | 152 | [`Modes.lean`](../DirtyBH/Modes.lean) | 98 |
| [`Purity.lean`](../DirtyBH/Purity.lean) | 110 | [`Reweight.lean`](../DirtyBH/Reweight.lean) | 125 | [`Slice.lean`](../DirtyBH/Slice.lean) | 151 |
| [`Spatial.lean`](../DirtyBH/Spatial.lean) | 98 | [`Threshold.lean`](../DirtyBH/Threshold.lean) | 108 | [`Variance.lean`](../DirtyBH/Variance.lean) | 160 |

### `DirtyBH.Optics` (38 files, 4,093 lines)

Peierls curvature, gradient Ward identities, vanishing static stiffness, current spectral measure, sum rules, Drude weight, $E^{-3}$ moment, and optical upper bounds.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`Approx.lean`](../DirtyBH/Approx.lean) | 69 | [`Arch.lean`](../DirtyBH/Arch.lean) | 79 | [`Axis.lean`](../DirtyBH/Axis.lean) | 112 |
| [`CExp.lean`](../DirtyBH/CExp.lean) | 85 | [`Count.lean`](../DirtyBH/Count.lean) | 130 | [`Cubic.lean`](../DirtyBH/Cubic.lean) | 138 |
| [`CurrentLimit.lean`](../DirtyBH/CurrentLimit.lean) | 84 | [`CurrentTail.lean`](../DirtyBH/CurrentTail.lean) | 95 | [`DensitySlope.lean`](../DirtyBH/DensitySlope.lean) | 88 |
| [`DynamicWard.lean`](../DirtyBH/DynamicWard.lean) | 104 | [`Exponents.lean`](../DirtyBH/Exponents.lean) | 70 | [`Frequencies.lean`](../DirtyBH/Frequencies.lean) | 127 |
| [`Interior.lean`](../DirtyBH/Interior.lean) | 144 | [`Inverse.lean`](../DirtyBH/Inverse.lean) | 126 | [`Kubo.lean`](../DirtyBH/Kubo.lean) | 115 |
| [`Lines.lean`](../DirtyBH/Lines.lean) | 118 | [`Link.lean`](../DirtyBH/Link.lean) | 99 | [`Mixed.lean`](../DirtyBH/Mixed.lean) | 128 |
| [`MomentWard.lean`](../DirtyBH/MomentWard.lean) | 80 | [`ObsCut.lean`](../DirtyBH/ObsCut.lean) | 93 | [`ObsLimit.lean`](../DirtyBH/ObsLimit.lean) | 97 |
| [`Offsets.lean`](../DirtyBH/Offsets.lean) | 98 | [`OpticalLaw.lean`](../DirtyBH/OpticalLaw.lean) | 112 | [`OpticalMass.lean`](../DirtyBH/OpticalMass.lean) | 140 |
| [`PatchMean.lean`](../DirtyBH/PatchMean.lean) | 155 | [`PhaseVar.lean`](../DirtyBH/PhaseVar.lean) | 88 | [`PolarBound.lean`](../DirtyBH/PolarBound.lean) | 94 |
| [`Polarization.lean`](../DirtyBH/Polarization.lean) | 107 | [`Ramp.lean`](../DirtyBH/Ramp.lean) | 93 | [`Readout.lean`](../DirtyBH/Readout.lean) | 139 |
| [`Sensor.lean`](../DirtyBH/Sensor.lean) | 89 | [`StaticBound.lean`](../DirtyBH/StaticBound.lean) | 148 | [`SumRule.lean`](../DirtyBH/SumRule.lean) | 124 |
| [`ThermalJ.lean`](../DirtyBH/ThermalJ.lean) | 95 | [`TorusResponse.lean`](../DirtyBH/TorusResponse.lean) | 95 | [`Truncate.lean`](../DirtyBH/Truncate.lean) | 104 |
| [`Ward.lean`](../DirtyBH/Ward.lean) | 98 | [`Weighted.lean`](../DirtyBH/Weighted.lean) | 133 |  |  |

### `DirtyBH.Neutral` (15 files, 1,543 lines)

Canonical-sector neutral-excitation bounds yielding the $O(u^{-2}(\log u)^{41})$ polarization tail.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`Block.lean`](../DirtyBH/Block.lean) | 114 | [`BlockAvg.lean`](../DirtyBH/BlockAvg.lean) | 81 | [`BlockDiff.lean`](../DirtyBH/BlockDiff.lean) | 134 |
| [`BlockPos.lean`](../DirtyBH/BlockPos.lean) | 79 | [`ColdTail.lean`](../DirtyBH/ColdTail.lean) | 129 | [`ConvexTrace.lean`](../DirtyBH/ConvexTrace.lean) | 66 |
| [`GrandBlock.lean`](../DirtyBH/GrandBlock.lean) | 123 | [`Inactive.lean`](../DirtyBH/Inactive.lean) | 118 | [`LogDecay.lean`](../DirtyBH/LogDecay.lean) | 131 |
| [`NeutralCost.lean`](../DirtyBH/NeutralCost.lean) | 61 | [`NeutralMean.lean`](../DirtyBH/NeutralMean.lean) | 77 | [`NeutralPair.lean`](../DirtyBH/NeutralPair.lean) | 111 |
| [`Sectors.lean`](../DirtyBH/Sectors.lean) | 89 | [`TimeCost.lean`](../DirtyBH/TimeCost.lean) | 76 | [`Translate.lean`](../DirtyBH/Translate.lean) | 154 |

### `DirtyBH.Mobility` (8 files, 796 lines)

Ray-chaining hopping bounds establishing strictly positive diamagnetic contact $K > 0$ in the central regime.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`Bits.lean`](../DirtyBH/Bits.lean) | 70 | [`BondMean.lean`](../DirtyBH/BondMean.lean) | 69 | [`ConductiveWeight.lean`](../DirtyBH/ConductiveWeight.lean) | 112 |
| [`Contraction.lean`](../DirtyBH/Contraction.lean) | 90 | [`Defect.lean`](../DirtyBH/Defect.lean) | 142 | [`HopSlope.lean`](../DirtyBH/HopSlope.lean) | 128 |
| [`Movement.lean`](../DirtyBH/Movement.lean) | 95 | [`Ray.lean`](../DirtyBH/Ray.lean) | 90 |  |  |

### `DirtyBH.Hole` (2 files, 169 lines)

Particle–hole invariance of disorder-averaged occupations, local dipole mean squares, and cold optical transport measures.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`HoleMean.lean`](../DirtyBH/HoleMean.lean) | 86 | [`HoleOptics.lean`](../DirtyBH/HoleOptics.lean) | 83 |  |  |

### `DirtyBH.Band` (17 files, 1,592 lines)

Exponential bump filters, periodic variational dipole transfer, and extraction of optical mass exponent $3$ and conductivity exponent $2$.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`Bump.lean`](../DirtyBH/Bump.lean) | 92 | [`Dipole.lean`](../DirtyBH/Dipole.lean) | 87 | [`DipoleMean.lean`](../DirtyBH/DipoleMean.lean) | 106 |
| [`Dyadic.lean`](../DirtyBH/Dyadic.lean) | 106 | [`FilterBand.lean`](../DirtyBH/FilterBand.lean) | 104 | [`Gram.lean`](../DirtyBH/Gram.lean) | 132 |
| [`GramCut.lean`](../DirtyBH/GramCut.lean) | 78 | [`GramMean.lean`](../DirtyBH/GramMean.lean) | 113 | [`Harmonic.lean`](../DirtyBH/Harmonic.lean) | 74 |
| [`Packet.lean`](../DirtyBH/Packet.lean) | 90 | [`Scaled.lean`](../DirtyBH/Scaled.lean) | 81 | [`ScoreBound.lean`](../DirtyBH/ScoreBound.lean) | 101 |
| [`ScoreCut.lean`](../DirtyBH/ScoreCut.lean) | 109 | [`ScoreLocal.lean`](../DirtyBH/ScoreLocal.lean) | 97 | [`Signal.lean`](../DirtyBH/Signal.lean) | 72 |
| [`TestWave.lean`](../DirtyBH/TestWave.lean) | 85 | [`Transfer.lean`](../DirtyBH/Transfer.lean) | 65 |  |  |

### `DirtyBH.Res` (166 files, 11,937 lines)

Neutral-inclusive finite-volume gap tails, isolated-doublet diagonal contrast, deterministic background shifts, resonant two-level wells, and full-band dipole lower bounds.

| File | Lines | File | Lines | File | Lines |
| --- | ---: | --- | ---: | --- | ---: |
| [`AdjustCell.lean`](../DirtyBH/AdjustCell.lean) | 58 | [`AimCell.lean`](../DirtyBH/AimCell.lean) | 80 | [`AlignedModes.lean`](../DirtyBH/AlignedModes.lean) | 59 |
| [`Alignment.lean`](../DirtyBH/Alignment.lean) | 54 | [`AlmostEigen.lean`](../DirtyBH/AlmostEigen.lean) | 76 | [`Anchor.lean`](../DirtyBH/Anchor.lean) | 45 |
| [`Anchored.lean`](../DirtyBH/Anchored.lean) | 68 | [`AxisPoint.lean`](../DirtyBH/AxisPoint.lean) | 67 | [`Barrier.lean`](../DirtyBH/Barrier.lean) | 55 |
| [`BiasRamp.lean`](../DirtyBH/BiasRamp.lean) | 38 | [`BlockedRow.lean`](../DirtyBH/BlockedRow.lean) | 55 | [`Branch.lean`](../DirtyBH/Branch.lean) | 111 |
| [`BuildWell.lean`](../DirtyBH/BuildWell.lean) | 57 | [`Calibration.lean`](../DirtyBH/Calibration.lean) | 70 | [`Canonical.lean`](../DirtyBH/Canonical.lean) | 74 |
| [`CellAddress.lean`](../DirtyBH/CellAddress.lean) | 48 | [`CellChart.lean`](../DirtyBH/CellChart.lean) | 78 | [`CellHalo.lean`](../DirtyBH/CellHalo.lean) | 81 |
| [`CellMap.lean`](../DirtyBH/CellMap.lean) | 58 | [`CellRoute.lean`](../DirtyBH/CellRoute.lean) | 69 | [`CentralLevel.lean`](../DirtyBH/CentralLevel.lean) | 83 |
| [`CentralZone.lean`](../DirtyBH/CentralZone.lean) | 44 | [`Chamber.lean`](../DirtyBH/Chamber.lean) | 75 | [`CloseLow.lean`](../DirtyBH/CloseLow.lean) | 66 |
| [`ColdWire.lean`](../DirtyBH/ColdWire.lean) | 90 | [`Collar.lean`](../DirtyBH/Collar.lean) | 79 | [`ContinueTo.lean`](../DirtyBH/ContinueTo.lean) | 61 |
| [`Contrast.lean`](../DirtyBH/Contrast.lean) | 66 | [`Coordinate.lean`](../DirtyBH/Coordinate.lean) | 75 | [`CoreMap.lean`](../DirtyBH/CoreMap.lean) | 68 |
| [`Cost.lean`](../DirtyBH/Cost.lean) | 89 | [`Counts.lean`](../DirtyBH/Counts.lean) | 107 | [`CrossBasis.lean`](../DirtyBH/CrossBasis.lean) | 75 |
| [`CrossPT.lean`](../DirtyBH/CrossPT.lean) | 96 | [`CutResidual.lean`](../DirtyBH/CutResidual.lean) | 67 | [`DefectSwap.lean`](../DirtyBH/DefectSwap.lean) | 63 |
| [`DiagonalPlane.lean`](../DirtyBH/DiagonalPlane.lean) | 67 | [`DipoleLine.lean`](../DirtyBH/DipoleLine.lean) | 65 | [`DrawCells.lean`](../DirtyBH/DrawCells.lean) | 65 |
| [`Eighth.lean`](../DirtyBH/Eighth.lean) | 73 | [`EmptyEnergy.lean`](../DirtyBH/EmptyEnergy.lean) | 58 | [`EmptySector.lean`](../DirtyBH/EmptySector.lean) | 70 |
| [`EquipCells.lean`](../DirtyBH/EquipCells.lean) | 45 | [`Equipped.lean`](../DirtyBH/Equipped.lean) | 76 | [`Exchange.lean`](../DirtyBH/Exchange.lean) | 82 |
| [`Family.lean`](../DirtyBH/Family.lean) | 66 | [`FarModes.lean`](../DirtyBH/FarModes.lean) | 67 | [`FarSource.lean`](../DirtyBH/FarSource.lean) | 74 |
| [`Fenced.lean`](../DirtyBH/Fenced.lean) | 88 | [`FirstHit.lean`](../DirtyBH/FirstHit.lean) | 71 | [`FirstLine.lean`](../DirtyBH/FirstLine.lean) | 74 |
| [`FitRoute.lean`](../DirtyBH/FitRoute.lean) | 72 | [`FlatTrial.lean`](../DirtyBH/FlatTrial.lean) | 58 | [`Frozen.lean`](../DirtyBH/Frozen.lean) | 86 |
| [`FullGap.lean`](../DirtyBH/FullGap.lean) | 69 | [`GapTail.lean`](../DirtyBH/GapTail.lean) | 69 | [`GreenJump.lean`](../DirtyBH/GreenJump.lean) | 75 |
| [`Grounds.lean`](../DirtyBH/Grounds.lean) | 77 | [`GrowZones.lean`](../DirtyBH/GrowZones.lean) | 60 | [`HopRoom.lean`](../DirtyBH/HopRoom.lean) | 66 |
| [`InitialModes.lean`](../DirtyBH/InitialModes.lean) | 67 | [`IsolatedMode.lean`](../DirtyBH/IsolatedMode.lean) | 93 | [`Isolation.lean`](../DirtyBH/Isolation.lean) | 69 |
| [`JoinBasis.lean`](../DirtyBH/JoinBasis.lean) | 69 | [`Ket.lean`](../DirtyBH/Ket.lean) | 101 | [`Land.lean`](../DirtyBH/Land.lean) | 64 |
| [`Lane.lean`](../DirtyBH/Lane.lean) | 82 | [`LaneShell.lean`](../DirtyBH/LaneShell.lean) | 61 | [`Lever.lean`](../DirtyBH/Lever.lean) | 45 |
| [`LineFit.lean`](../DirtyBH/LineFit.lean) | 70 | [`Lit.lean`](../DirtyBH/Lit.lean) | 63 | [`LogSource.lean`](../DirtyBH/LogSource.lean) | 88 |
| [`LowCount.lean`](../DirtyBH/LowCount.lean) | 68 | [`LowPositions.lean`](../DirtyBH/LowPositions.lean) | 72 | [`LowerChange.lean`](../DirtyBH/LowerChange.lean) | 66 |
| [`Marked.lean`](../DirtyBH/Marked.lean) | 91 | [`MatrixUnit.lean`](../DirtyBH/MatrixUnit.lean) | 85 | [`Measured.lean`](../DirtyBH/Measured.lean) | 57 |
| [`Mesh.lean`](../DirtyBH/Mesh.lean) | 63 | [`Midpoint.lean`](../DirtyBH/Midpoint.lean) | 86 | [`MinMax.lean`](../DirtyBH/MinMax.lean) | 79 |
| [`Mixing.lean`](../DirtyBH/Mixing.lean) | 84 | [`MobileInterval.lean`](../DirtyBH/MobileInterval.lean) | 67 | [`Motion.lean`](../DirtyBH/Motion.lean) | 67 |
| [`NearModes.lean`](../DirtyBH/NearModes.lean) | 75 | [`Neighbours.lean`](../DirtyBH/Neighbours.lean) | 55 | [`Observe.lean`](../DirtyBH/Observe.lean) | 77 |
| [`OneGap.lean`](../DirtyBH/OneGap.lean) | 71 | [`OneSector.lean`](../DirtyBH/OneSector.lean) | 84 | [`Ordinary.lean`](../DirtyBH/Ordinary.lean) | 67 |
| [`Orientation.lean`](../DirtyBH/Orientation.lean) | 48 | [`OutsideSectors.lean`](../DirtyBH/OutsideSectors.lean) | 63 | [`Overlap.lean`](../DirtyBH/Overlap.lean) | 98 |
| [`Packing.lean`](../DirtyBH/Packing.lean) | 59 | [`PairLevels.lean`](../DirtyBH/PairLevels.lean) | 76 | [`PairMeasure.lean`](../DirtyBH/PairMeasure.lean) | 67 |
| [`PairUnit.lean`](../DirtyBH/PairUnit.lean) | 67 | [`PathCost.lean`](../DirtyBH/PathCost.lean) | 77 | [`PathRamp.lean`](../DirtyBH/PathRamp.lean) | 50 |
| [`Pencil.lean`](../DirtyBH/Pencil.lean) | 86 | [`Picture.lean`](../DirtyBH/Picture.lean) | 69 | [`PlaneBound.lean`](../DirtyBH/PlaneBound.lean) | 45 |
| [`Position.lean`](../DirtyBH/Position.lean) | 71 | [`PrepareCells.lean`](../DirtyBH/PrepareCells.lean) | 59 | [`Prepared.lean`](../DirtyBH/Prepared.lean) | 58 |
| [`Propagation.lean`](../DirtyBH/Propagation.lean) | 94 | [`Quartet.lean`](../DirtyBH/Quartet.lean) | 96 | [`Rate.lean`](../DirtyBH/Rate.lean) | 125 |
| [`Rayleigh.lean`](../DirtyBH/Rayleigh.lean) | 84 | [`Reach.lean`](../DirtyBH/Reach.lean) | 57 | [`Reached.lean`](../DirtyBH/Reached.lean) | 53 |
| [`Ready.lean`](../DirtyBH/Ready.lean) | 55 | [`Relative.lean`](../DirtyBH/Relative.lean) | 70 | [`Removal.lean`](../DirtyBH/Removal.lean) | 64 |
| [`Reserve.lean`](../DirtyBH/Reserve.lean) | 58 | [`Resolve.lean`](../DirtyBH/Resolve.lean) | 108 | [`ResonantSignal.lean`](../DirtyBH/ResonantSignal.lean) | 58 |
| [`RightFactor.lean`](../DirtyBH/RightFactor.lean) | 68 | [`Rings.lean`](../DirtyBH/Rings.lean) | 49 | [`RingsGap.lean`](../DirtyBH/RingsGap.lean) | 72 |
| [`Room.lean`](../DirtyBH/Room.lean) | 67 | [`RouteBound.lean`](../DirtyBH/RouteBound.lean) | 49 | [`Sampling.lean`](../DirtyBH/Sampling.lean) | 73 |
| [`SelectedDip.lean`](../DirtyBH/SelectedDip.lean) | 82 | [`SeparatedHam.lean`](../DirtyBH/SeparatedHam.lean) | 57 | [`SeriesPoint.lean`](../DirtyBH/SeriesPoint.lean) | 80 |
| [`Shield.lean`](../DirtyBH/Shield.lean) | 84 | [`SinglePosition.lean`](../DirtyBH/SinglePosition.lean) | 45 | [`SiteBump.lean`](../DirtyBH/SiteBump.lean) | 67 |
| [`SiteEnergy.lean`](../DirtyBH/SiteEnergy.lean) | 55 | [`SiteFloor.lean`](../DirtyBH/SiteFloor.lean) | 59 | [`SiteRows.lean`](../DirtyBH/SiteRows.lean) | 77 |
| [`SlideWell.lean`](../DirtyBH/SlideWell.lean) | 61 | [`SourceSum.lean`](../DirtyBH/SourceSum.lean) | 95 | [`SourceWeights.lean`](../DirtyBH/SourceWeights.lean) | 71 |
| [`Spacing.lean`](../DirtyBH/Spacing.lean) | 47 | [`SplitPath.lean`](../DirtyBH/SplitPath.lean) | 88 | [`SquareBound.lean`](../DirtyBH/SquareBound.lean) | 44 |
| [`Stocked.lean`](../DirtyBH/Stocked.lean) | 57 | [`StopInterval.lean`](../DirtyBH/StopInterval.lean) | 77 | [`Strand.lean`](../DirtyBH/Strand.lean) | 99 |
| [`Supply.lean`](../DirtyBH/Supply.lean) | 67 | [`Sweep.lean`](../DirtyBH/Sweep.lean) | 105 | [`SweepFilter.lean`](../DirtyBH/SweepFilter.lean) | 83 |
| [`SweepGrids.lean`](../DirtyBH/SweepGrids.lean) | 63 | [`SweepPrice.lean`](../DirtyBH/SweepPrice.lean) | 65 | [`SweepReach.lean`](../DirtyBH/SweepReach.lean) | 80 |
| [`SweepResolution.lean`](../DirtyBH/SweepResolution.lean) | 86 | [`SweepSampling.lean`](../DirtyBH/SweepSampling.lean) | 60 | [`SweepTail.lean`](../DirtyBH/SweepTail.lean) | 121 |
| [`SweepVisible.lean`](../DirtyBH/SweepVisible.lean) | 93 | [`SweepWell.lean`](../DirtyBH/SweepWell.lean) | 94 | [`ThreeSectors.lean`](../DirtyBH/ThreeSectors.lean) | 82 |
| [`TileShift.lean`](../DirtyBH/TileShift.lean) | 81 | [`TimeBudget.lean`](../DirtyBH/TimeBudget.lean) | 54 | [`TimeSum.lean`](../DirtyBH/TimeSum.lean) | 84 |
| [`Tolerances.lean`](../DirtyBH/Tolerances.lean) | 113 | [`TraceCost.lean`](../DirtyBH/TraceCost.lean) | 58 | [`TrackPoint.lean`](../DirtyBH/TrackPoint.lean) | 59 |
| [`Transport.lean`](../DirtyBH/Transport.lean) | 104 | [`Tune.lean`](../DirtyBH/Tune.lean) | 87 | [`TwoModes.lean`](../DirtyBH/TwoModes.lean) | 70 |
| [`UniformAt.lean`](../DirtyBH/UniformAt.lean) | 69 | [`WideCore.lean`](../DirtyBH/WideCore.lean) | 61 | [`Word.lean`](../DirtyBH/Word.lean) | 123 |
| [`Zones.lean`](../DirtyBH/Zones.lean) | 73 |  |  |  |  |
