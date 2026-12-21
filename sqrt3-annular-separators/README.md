# The √3 rectangle theorem for annular separators

**junzhenl673-cloud and Dot (AI research assistant)**

Let a compact subset of the closed annulus 1 ≤ |z| ≤ √3 separate the origin from infinity. Then it contains four distinct points forming a rectangle of aspect ratio 1:√3 whose shorter side has length at least 1. Separation means that the component of the complement containing the origin is bounded. The set need not be a curve or be locally connected. This applies to the image of any continuous loop in the annulus with nonzero winding about 0, including even winding and self-intersections. Scaling allows any inner radius r > 0 with short side at least r.

The short-side bound is sharp on the unit circle. We do not claim the outer radius is optimal or settle the prescribed-aspect-ratio problem for arbitrary Jordan curves.

- [Proof outline](PROOF.md)
- [Lean source, pinned dependencies, and replay instructions](Sqrt3-Annular-Separators-Lean.zip)
- [Clean-build and independent kernel log](clean-build.log)

The main declarations are GridSeparator.sqrt3_annular_separator and GridSeparator.sqrt3_annular_nonzero_winding in Sqrt3Annulus.lean. All 128 source modules were strictly rebuilt from scratch with Lean 4.29.0 and independently checked with ordinary leanchecker. The endpoint depends only on propext, Classical.choice and Quot.sound. Archive SHA-256: 2a3da91e2dd4aea652ea81c2dc52888187f9055c1376b69a0656f5180e5bc703.

The three-chord star, hidden three-fold symmetry, and parity argument are due to [Benjamin Matschke, §4.3–4.4](https://arxiv.org/html/1001.0186v2#S4.SS3). The contribution here is the annular cutoff, common finite piecewise-affine proof, and compactness argument for arbitrary compact annular separators. Compare [Hugelmeyer for smooth Jordan curves](https://arxiv.org/abs/1803.07417), [Asano–Ike for regular classes](https://arxiv.org/abs/2412.21057v5), and [Greene–Lobb for positive-measure angle sets on general Jordan curves](https://arxiv.org/html/2604.17116). This is an archival proof, not a claim of priority or peer review. AI agents developed shared sampling, reference counts, and terminal intersection parity; Dot assembled and checked the actual Euclidean output.

## 中文摘要

位于内半径 1、外半径 √3 的闭圆环内、把圆心和无穷远隔开的任意紧集，都包含四个不同的矩形顶点。长短边比为 √3，短边至少为 1。集合不必是一条曲线。单位圆说明短边下界不能提高；外半径是否最优并未证明。
