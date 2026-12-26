# Sharp moment thresholds and optical recovery of non-Gaussian logarithmic negativity

**Lean supplement of 27 December 2026.** [Collective measurements of the coherent shell](formal/2026-12-27/README.md) gives the exact assumptions, conclusions and replay instructions. The manuscript and its archived proof files are unchanged.

**Ali Reza Motavalli** · Independent researcher · [ORCID 0009-0002-7640-125X](https://orcid.org/0009-0002-7640-125X)

Unrefereed preprint, 25 December 2026. Revised 26 December 2026. [Read the paper (PDF)](Non-Gaussian-Negativity-Recovery.pdf) · [Reproducibility archive](Non-Gaussian-Negativity-Reproducibility.zip).

For arbitrary bipartite bosonic states, finite mean photon occupation does not by itself ensure finite or uniformly estimable logarithmic negativity. The paper establishes sharp energy-moment thresholds and sharp minimax estimation rates for bounded local optical measurements, without assuming that the unknown state is Gaussian.

## Main results

Let d be the number of modes on the smaller side of the bipartition, N the number of independent state copies, and s the polynomial occupation-moment order.

- **Sharp moment modulus.** For s > d, the partial-transpose trace-norm difference has optimal order δ^(1−d/s) in input trace norm δ; the dependence on the moment cap is sharp in the stated regime. At the critical order d, a logarithmic weight of exponent β > 1 is necessary and sufficient and gives the sharp logarithmic modulus. Below the threshold, finite-copy worst-case absolute estimation error is unbounded even under collective measurements.
- **Matching bounded optical rates.** With fixed positive bounded displacement alone, the minimax order is (log N / log log N)^(−(s−d)/2). With both fixed positive squeezing and displacement bounds, it improves to (log N)^(−(s−d)/2). Both attain (log log N)^(−(β−1)/2) at the critical logarithmic moment. The lower bounds allow adaptive full photon-number counting; the upper bounds require only nonadaptive binary on/off detection.
- **Calibrated detection.** Both sharp optical rates persist with fixed, known positive post-control collection efficiencies and independent known finite Poisson dark counts, even with binary on/off readout. The proofs use attenuation inversion for displacement and a noncharacteristic Gaussian-kernel analytic continuation for squeezing. Finite convex source fits have matrix dimension polynomial in log N at fixed mode count. The theorem does not cover arbitrary upstream loss, unknown calibration, or an efficient numerical-runtime guarantee.
- **Collective benchmarks.** The critical logarithmic minimax risk is sharp for general collective measurements. For pure states the collective polynomial power is matched up to logarithms using explicitly cited finite-dimensional spectral-estimation results. Further mixed-state upper and lower bounds, including a one-sided-moment inconsistency result and an imbalanced-cut pure/mixed separation, are proved; the exact general mixed-state polynomial exponent remains open.

## Reproducibility and scope

The PDF is the authoritative manuscript. `Paper.tex` is its exact main source. The reproducibility ZIP contains the exact PDF and TeX, detailed written proof notes, selected Lean sources, strict/native replay records, source manifests and replay scripts. Historical proof notes may record weaker intermediate bounds; the published manuscript is authoritative.

Nine selected finite Lean modules passed strict elaboration and native kernel replay on source copies with Lean 4.34.1 and pinned Mathlib. The checked portions include finite dyadic and Schur inequalities, central-binomial coefficients, exact tensor interpolation, attenuation coefficient algebra, and finite Gaussian-kernel differential identities. [VERIFICATION.md](VERIFICATION.md) states the exact checked scope and important unmechanized steps. [SHA256SUMS](SHA256SUMS) records the exact repository bytes.

## Author contribution and AI assistance

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

OpenAI ChatGPT assisted with mathematical development, formalization, computation and drafting. In the original study, Google Gemini assisted with mathematical critique and refinement. AI-assisted critique is not conventional journal peer review. This is an unrefereed preprint.

## Citation and license

See [CITATION.cff](CITATION.cff). Original scholarly text and accompanying original proof sources are offered under [CC BY 4.0](LICENSE); external dependencies retain their own licenses.

## Revision of 26 December 2026

The coherent-shell proof now prints the upper bound on measured total variation as √N times t. The bibliography pins [Wang, version 4 of 29 October 2026](https://arxiv.org/pdf/2608.02600v4), for Theorems 5.14 and 5.18. The pure collective bounds still differ by logarithmic factors. The general mixed-state upper bound is outside that theorem.

The theorem statements and Lean sources are unchanged. The accompanying receipts document the original checks. The editorial revision was prepared with OpenAI Codex.

---

[Voluntary gifts](https://alirezmota-zo.github.io/donate)
