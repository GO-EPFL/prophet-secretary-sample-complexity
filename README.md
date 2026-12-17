# Sharp Sample Complexity and Polynomial-Time Learning for Prophet Secretary

[![Lean 4.32.2](https://img.shields.io/badge/Lean-4.32.2-4F46E5?style=for-the-badge&labelColor=172554)](lean-toolchain)
[![Build and axiom audit](https://github.com/GO-EPFL/prophet-secretary-sample-complexity/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/GO-EPFL/prophet-secretary-sample-complexity/actions/workflows/lean.yml)

This repository contains the Lean formalization of [**Sharp Sample Complexity and Polynomial-Time Learning for Prophet Secretary**](Sharp%20Sample%20Complexity%20and%20Polynomial-Time%20Learning%20for%20Prophet%20Secretary.pdf).

It proves matching $\Theta(1/\varepsilon)$ sample bounds per distribution for achieving competitive ratio $C_{\mathrm{PS}}-\varepsilon$, including the lower bound against adaptive learners. The shared-pilot learner has the paper's $3m$ hard sample budget per distribution. Its implementations have polynomial resource bounds in the real-arithmetic model and, for rational inputs, the bit model.

For Theorem 1.2, [the matching bounds](ProphetSecretary/FixedHorizon/LinearAlgorithm.lean) include zero error and the full-information ratio gap. The [program theorem](ProphetSecretary/FixedHorizon/SharpProgram.lean) verifies the sample budget and polynomial work in the sampling and real-arithmetic model. The [guide](docs/Formalization.md#fixed-horizon-results) explains how the program chooses between the two budgets.

## Main theorem

For the paper's Theorem 1.1 (`thm:theta-main`), start with the [sample complexity bounds](ProphetSecretary/Statistics/MatchingSampleComplexity.lean#L30). These bound the finite least hard sample budget above and below, uniformly over all finite instance sizes. The [asymptotic rate](ProphetSecretary/Statistics/MatchingSampleComplexity.lean#L37) gives the corresponding $\Theta(1/\varepsilon)$ formulation.

The concrete learner's [reward guarantee](ProphetSecretary/Statistics/RealSharedPilotGuarantee.lean#L122) and [polynomial resource bounds](ProphetSecretary/Statistics/Implementation/RealSharedPilotRuntime.lean#L219) supply the computational clauses. The [main-theorem map](docs/Formalization.md#main-theorem) identifies these declarations and their connection to the implemented learner.

Install [elan](https://github.com/leanprover/elan) and Git. If needed, fetch the mathlib cache with `lake exe cache get`. Run the build and audit from the repository root.

```sh
lake build
lake env lean --run scripts/CheckAxioms.lean
```

The toolchain is pinned in `lean-toolchain`. The mathlib and transitive dependencies are pinned in `lakefile.toml` and `lake-manifest.json`.

Import the complete development as follows.

```lean
import ProphetSecretary
```

| Modules | Contents |
| --- | --- |
| `Model`, `Reach` | Independent values, observable policies, training, scalar values, reach and clipping |
| `Statistics` | Empirical optimization, scalar planning, learning guarantees and matching sample bounds |
| `Statistics.Implementation` | Algorithm execution, sampling decoders and polynomial resource bounds |
| `FixedHorizon` | Sharp bounds at a fixed horizon and the verified learning program |
| `LowerBound` | Finite critical instances and the statistical lower bound against adaptive learners |
| `Stability`, `Probability`, `Analysis` | Outcome stability, likelihoods, couplings and supporting estimates |

The [formalization guide](docs/Formalization.md) maps paper labels to declarations and explains the representations and proofs. The [standalone workflow](.github/workflows/lean.yml) runs the build and the [axiom checker](scripts/CheckAxioms.lean). The checker requires the public import to reach every source module under `ProphetSecretary/` and audits all declarations originating in project modules, including private and generated declarations. It follows transitive dependencies and permits only `propext`, `Classical.choice` and `Quot.sound`.
