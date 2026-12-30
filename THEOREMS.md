# Manuscript correspondence

Line numbers refer to the supplied arXiv source files. Use the declaration names when viewing a reformatted manuscript.

## KleinSwap

Weighted Distance Preservers via Four-Path Tail Swaps

SHA-256 of `main.tex` is `bccebc28fd26b23a39648362dcc80a02d1f8e6cec9d10485f2618919bb1c118d`.

| Result | TeX line | Lean declaration | What to inspect |
|---|---:|---|---|
| 1 | 55 | [`KleinSwap.theoremOneDAG`](Proofs/KleinWindows.lean#L993) | Acyclic case. |
| 1 | 55 | [`KleinSwap.theoremOneUndirected`](Proofs/Undirected.lean#L261) | Undirected case. |
| 1 | 55 | [`KleinSwap.directedPreserver`](Proofs/DirectedScale.lean#L187) | General directed case. |
| 1 | 55 | [`KleinSwap.theoremOneIterated`](Proofs/FiniteSupport.lean#L81) | Iterated logarithm bound in the near-linear demand regime. |
| 7 | 522 | [`KleinSwap.Affine.theoremSeven`](Proofs/AffineThreshold.lean#L114) | All translates, including the sharp integer threshold. |
| 8 | 554 | [`KleinSwap.Subfamily.theoremEight`](Proofs/SubfamilyFull.lean#L30) | Arbitrary affine subfamilies. |
| 8 | 554 | [`KleinSwap.Subfamily.proportional`](Proofs/SubfamilyFull.lean#L51) | Proportional number of layers. |
| 12 | 875 | [`KleinSwap.Entropy.orderedAndUnordered`](Proofs/EntropyFinal.lean#L76) | Main count with the additive error divided by the number of pairs tending to zero. |
| 12 | 875 | [`KleinSwap.Entropy.strictCount`](Proofs/EntropyStrict.lean#L181) | Upper bound for uniquely realizable systems. |
| 12 | 875 | [`KleinSwap.Entropy.strictForEverySize`](Proofs/EntropyConclusion.lean#L4) | Matching order of growth for every n at least six. |
| 12 | 875 | [`KleinSwap.Entropy.typicalSystems`](Proofs/EntropyJoint.lean#L40) | Fixed-tolerance formulation for both conventions and both classes. |
| 12 | 875 | [`KleinSwap.Entropy.theorem12Structure`](Proofs/EntropyConclusion.lean#L54) | Simultaneous high-probability structure with a deterministic tolerance tending to zero. |
| 13 | 1114 | [`KleinSwap.Grid.theorem13`](Proofs/GridAsymptotic.lean#L61) | Square grids with side length at least 256. |

### Reading Theorem 12

`r = true` selects the reversible convention. `t = true` restricts sampling to systems realizable with ties allowed. The direct mask counts orientations. In the reversible convention each unordered pair contributes twice, as does the denominator. The labelled vertex type has cardinality n for all sufficiently large n by `labelSize`.

The count uses natural logarithms. The two strict bounds are stated as finite cardinality inequalities. `EntropyTruncBoth` controls truncated records, `EntropyFiber` obtains a hub set for large families with common masks, and `EntropyTail` bounds the exceptional probability. The final statement in `EntropyConclusion` gives one sequence of tolerances tending to zero, in-degree and out-degree bounds, an uncovered-edge bound, and a deletion budget. Outside the deleted set every retained route uses one interior hub and is optimal for the same weights. The pricing is symmetric in the reversible model.

The grid argument uses a two-comb construction. The archive makes no claim to cover the interface-dimension appendix or all alternative proofs.
