# Assumptions and scope

All modules use Lean 4 and Mathlib. The standard dependencies in the reports are `propext`, `Classical.choice` and `Quot.sound`. The report lists dependencies for each named declaration selected by `#print axioms`. Explicit hypotheses must be read in its type.

## KleinSwap

The selected KleinSwap results have only the standard Lean dependencies listed above. The Schur product step is proved in [SchurProof](Proofs/SchurProof.lean). The iterated logarithm corollary uses `finiteSupportProof` in [FiniteSupport](Proofs/FiniteSupport.lean).
