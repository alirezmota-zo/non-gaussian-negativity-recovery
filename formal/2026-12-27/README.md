# Collective measurements of the coherent shell

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

For the finite matched support, the module calculates the trace norm, the partial-transpose norm and the support energy bound. It derives a total variation bound for finite collective measurements on repeated states and a two-point absolute-risk inequality.

## Divergent inverse weights

Let the vacuum have weight one and the other matched labels have weights wᵢ ≥ 1. Suppose the sum of 1/wᵢ diverges. For every fixed finite copy count N, cap M > 1 and requested error R ≥ 0, there is a finite set of labels and a normalized pure state on the matched support such that both this state and vacuum satisfy the cap. The larger of their two expected absolute errors for estimating logarithmic negativity is at least R.

* `WeightedTail` uses amplitudes c/(√S wᵢ) on the finite set with inverse sum S. The weighted contribution is c², the added probability is at most c², and the logarithmic negativity is at least 2 log(c√S). For each fixed N the proof selects c > 0 small enough that √N c ≤ 1/2, then takes S large. This also works without a lower cutoff on the selected weights beyond one.
* `WeightRisk` proves the lower bound for real-valued estimators with arbitrary probability laws under the explicit `Thresholds` condition. For each threshold the difference in the two tail probabilities must come from the same binary effect on the finite N-copy support. The loss uses a nonnegative integral, which permits infinite expectation.
* `FiniteRisk` proves the bound directly for every finite-outcome collective measurement on that support and every real-valued estimate of its outcome. The pair is chosen before the measurement and estimator. No event representation is assumed in this version.

## Scope

The supports here are finite and matched. The compression of a general physical measurement to such a support, the convergent-weight direction for mixed states, the full Fock-space theory, detector models and the other asymptotic minimax results remain separate.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build including `Mathlib.MeasureTheory.Integral.Lebesgue.Basic` and `Mathlib.MeasureTheory.Measure.Typeclasses.Probability` and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 48 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in ShellMeasurement WeightedTail WeightRisk FiniteRisk
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v FiniteRisk
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
