# Verification

The project was rebuilt in a fresh output directory from the released Lean source. Build: Lean 4.29.0, mathlib commit `8a178386ffc0f5fef0b77738bb5449d50efeea95`, warnings treated as errors. The main module compiled successfully and `leanchecker Problem53` replayed it successfully. The final axiom audit was:

```text
'FixedPrior.problem53' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The released source checksums are in [lean/SOURCE_SHA256SUMS](lean/SOURCE_SHA256SUMS). The three listed principles are standard Lean axioms; no added axiom, unproved lemma, or external solver is used. The formal check concerns the mathematical statement, not the status of prior literature.
