# Formal verification and written proof scope

Exact 25-page manuscript: `Non-Gaussian-Negativity-Recovery.pdf`, SHA-256 `ee94be8506e29919709869646770d5bea9450c524289a6be3b853099161f3a25`.

Exact reproduction archive: `Non-Gaussian-Negativity-Reproducibility.zip`, SHA-256 `8723b2423ecbbbda7e54f2a4de8ef9b0c92ecd2ba0c64655f5aa79687d693be6`. Its 60 members, CRCs, internal SHA-256 manifest and nested Lean manifests were verified. The PDF and standalone TeX are byte-identical to those in the archive. Earlier written derivations can give weaker intermediate bounds; the manuscript is authoritative.

## Mechanically checked finite components

Lean 4.34.1 (compiler commit `5045d0056413266e57c625dcd7c365b10e377c52`); pinned Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. Nine unique selected modules passed strict elaboration (`-DwarningAsError=true`) and native kernel replay (`leanchecker -v`) on source copies:

- `lean/fresh-replay/`: seven modules covering finite dyadic row sums and exponent balance, finite Schur row/column norm bounds, central-binomial amplitude inequalities, and exact actual one-variable Lagrange interpolation denominators, coefficient mass, nodal reproduction and perturbation.
- `lean/tensor-fresh-replay/`: one additive tensor-product Lagrange module covering exact finite tensor interpolation and the coefficient-norm perturbation bound. The replay uses the first directory's compiled source closure.
- `lean/detector-fresh-replay/`: one standalone module covering exact combinatorial attenuation binomial coefficient identities, square-root coefficient algebra and actual differential identities of finite multivariate exponential-polynomial Gaussian-kernel truncations. The identities are checked with their truncation degrees, not asserted as an infinite analytic PDE formalization.

Thirty-three printed principal declaration axiom inventories list only ordinary mathematical axioms (propositional extensionality, classical choice, quotient soundness). The included source-only replay scripts use the pinned Lean/Mathlib build; `LEAN_BIN` and `MATHLIB_ROOT` are configurable, with `PRIOR_REPLAY` for the tensor interpolation addendum. No compiled objects or dependency binaries are redistributed.

## Written analytical proofs and external inputs

The energy-moment partial-transpose modulus and threshold, infinite-dimensional Schatten convergence, coherent-shell and hidden-flag lower bounds, physical Bargmann kernels and calibrated detector models, analytic interpolation and continuation through the Gaussian-kernel PDE, finite positive-matrix fitting and resulting statistical minimax theorems are written mathematical arguments. They are not claimed to be end-to-end machine checked. The manuscript explicitly identifies the external finite-dimensional fidelity and trace-distance estimation preprints, finite-dimensional tomography and homodyne pattern-function results used for collective or additional optical bounds. The central matching bounded optical results do not depend on the recent finite-dimensional spectral lower-bound preprints. No claim is made that the exact general mixed-state polynomial collective rate has been resolved, or that the finite fits have a proven numerical-runtime bound. The manuscript is an unrefereed, AI-assisted preprint.
