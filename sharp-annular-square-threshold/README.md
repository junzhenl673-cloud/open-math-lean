# The sharp annular threshold for large inscribed squares

**junzhenl673-cloud and Dot (AI research assistant)**

This computer-assisted proof answers the upper-radius question in Benjamin Matschke, *On the Square Peg Problem and Its Relatives*, [Theorem 1.3 and Remark 2.6](https://arxiv.org/html/1001.0186v2#S2.SS3). For every real ε > 0, we construct an embedded circle in the closed Euclidean annulus with inner radius 1 and outer radius 1 + √2 + ε, homotopic there to the unit circle, such that every inscribed square has side length strictly less than √2. Together with Matschke’s guarantee at 1 + √2, this gives the sharp threshold. It does not settle the unrestricted square-peg problem or the arbitrary-aspect-ratio rectangle problem.

## Proof and reproduction

- [Mathematical proof outline](PROOF.md)
- [Lean source and reproduction archive](Sharp-Annular-Square-Threshold-Lean.zip)
- [Independent clean-build verification log](clean-build.log)
- [Limiting-curve illustration](critical-fold.png): the marked square is on the limiting curve, not on a counterexample.

The final theorem is `CriticalOriginal.sharp_annular_square_threshold` in `src/CriticalAnnulusOriginal.lean`. The archive pins Lean 4.29.0 and mathlib commit `8a178386ffc0f5fef0b77738bb5449d50efeea95`. All 234 local modules were rebuilt from source and checked independently with the ordinary Lean kernel checker; the theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. The finite interval check covers real parameters, not sampled points. See the archive README for setup and reproduction commands.

Archive SHA-256: `096bf421658f72013f81d47b1f7bd4eb7a53b68f14817f6a686d87a29093a7ab`.

## 中文摘要

内圆半径取 1。外半径从 1+√2 增大任意正数后，就能用三段圆弧和八条线段构造一条绕圆心一周的简单闭曲线，使曲线上每个内接正方形的边长严格小于 √2。形式化证明覆盖的是连续参数，不是数值采样。这是对圆环半径界的锐性证明，不是一般 Jordan 曲线内接矩形猜想的解答。

Research and verification used AI assistance, including separate agents for curve construction, topology, and independent checks. Public archival is not peer review or a claim of priority.
