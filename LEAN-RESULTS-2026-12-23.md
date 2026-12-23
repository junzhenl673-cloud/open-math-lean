# Lean-verified mathematical results — December 2026

Contributors: **junzhenl673-cloud and Dot (AI research assistant)**.
The research, formalization, and cross-checking used AI assistance. No priority
claim is made. See each archive for hypotheses, proof entry points, provenance,
the pinned toolchain, and verification evidence.

| Proof package | Scope |
|---|---|
| [Covering number C(14,6,3) = 25](covering-number-14-6-3-verified-lean429-source.zip) | Exact minimum for 6-subsets covering all triples of 14 points. Verifies the known 25-block witness and rules out every 24-block cover. |
| [Ganz bounded mean coheight](ganz-bounded-mean-terminal-lean429.zip) | A logarithmic conditional entropy lower bound for every fixed mean coheight bound, as in the scale question in §8.4. Not unrestricted Frankl. |
| [An explicit Jordan curve and equation (16)](fermat-jordan-question16-lean429.zip) | Exact single-arc spectral restriction and failure of the stated approximation for this specific curve. The same curve contains rectangles of every aspect ratio. |
| [Fixed-window and patchwork supplement](fermat-jordan-patchwork-supplement-lean429.zip) | Adds fixed-window rigidity and a different, disjoint ordered-window model. Depends on the Jordan-curve proof package above. Does not resolve every interpretation of §17. |
| [Frankl with seven maximal occurrence columns](frankl-seven-maximal-occurrence-columns-lean429.zip) | The at-least-half conclusion for finite union-closed families with at most seven distinct inclusion-maximal occurrence columns; no height bound. |
| [Eight-terminal reduced counterexample size](frankl-eight-reduced-height-2pow37-lean429.zip) | Fewer than 2^37 rows under the exact Cap 7 and deletion-Twins hypotheses. The rank-three heavy-cluster argument is included. A size obstruction, not an exhaustive proof. |
| [Three 13-point ownership patterns](frankl-eight-low-rank-11122-lean429.zip) | Excludes the specified low-rank patterns (1,1,2,2), (1,1,1,2,3), and (1,1,1,2,2) under the stated assumptions. No claim about all 13-point models. |
| [Frankl: finite ground bound in the exactly-eight-terminal height-eight model](frankl-height8-exact-eight-finite-bound-lean429-source.zip) | With Cap 7 and true deletion Twins, at most 2,048,000,000 ground points and fewer than 8,192,000,000 rows that meet exactly five terminals. That row bound is not on total rows. No exclusion of all models or other terminal counts. |
| [Frankl: the same eight-terminal bound with twins only at the terminals](frankl-height8-terminal-twins-finite-bound-lean429-source.zip) | Retains the 2,048,000,000-point bound with Cap 7 and exactly 8 terminals, without requiring a twin pair at any nonterminal coordinate. No claim without the terminal twin pairs or about other terminal counts. |
| [Frankl: lossless reduction to a structured nine-or-more-terminal model](frankl-height8-lossless-nine-promotion-lean429-source.zip) | Without any Twins assumption, a large exact-eight-terminal Cap 7 model restricts injectively to fewer original coordinates with at least nine terminals and a genuine rank-at-most-three row contained in at least half its rows, with exactly seven terminals outside it. A structural reduction, not an exclusion. |
| [Frankl: finite bounds and a cross-layer deficit for a half-frequency closed row](frankl-half-row-seven-exterior-finite-bound-lean429-source.zip) | A genuine half-frequency closed row with at least two inner and exactly seven outer terminals forces total rows <2^47 and ground size <2^45, with no Cap, Twins, or rank assumption. Some outer terminal has a strict deficit within the filter repaid in its complement. Not a general exclusion. |
| [Frankl: no rank-two half-frequency row with all seven auxiliary points](frankl-rank-two-full-aux-exclusion-lean429-source.zip) | Excludes a true half-frequency row of rank at most two with at least two terminals and exactly seven nonterminals inside, and exactly seven terminals outside. No Cap or Twins required. Does not exclude smaller auxiliary counts or all nine-terminal models. |
| [Frankl: thirteen-point, eight-terminal, low-pair-rank Twins subclass](https://github.com/junzhenl673-cloud/open-math-lean/blob/32f05bd037dfe2f3985b3557cc4f36e9581f8231/Frankl-Height8-Thirteen-LowPairs-source.zip) | Excludes this entire restricted subclass, including the seven normalized cases. Not the general thirteen-point or height-eight conjecture. |
| [Frankl: fourteen-point, eight-terminal, low-pair-rank Twins subclass](frankl-fourteen-low-pair-lean429-source.zip) | Excludes this entire restricted fourteen-point subclass, with actual ownership classified inside Lean. Not the general fourteen-point case, height-eight case, or unrestricted conjecture. |
| [Frankl: a nonsingleton pencil block is necessary at fifteen points](frankl-fifteen-actual-merged-pencil-lean429-source.zip) | In a genuine fifteen-point model with exactly eight terminals, Twins, and pair-closure ranks at most four, at least one actual one-tip pencil block has size ≥2. Excludes the all-singleton case, not all models containing a merged block. |
| [Frankl: only middle coverage remains in the fifteen-point unique-owner model](frankl-fifteen-solo-two-extremes-lean429-source.zip) | With exactly eight terminals, Twins, pair-closure ranks at most four and unique genuine owners, actual merged blocks are allowed. Coverage s ≤ 27 and s ≥ 39 and block mass b ≥ 35 are excluded. The remaining range is 28 ≤ s ≤ 38 and 21 ≤ b ≤ 34. Not a full fifteen-point exclusion. |
| [Exact dynamic cutoff for elliptic 3+1 rectangles](ellipse-dynamic-cutoff-lean429-source.zip) | On one explicit family of curves with a fixed time schedule, true macroscopic √3:1 rectangles with three vertices on the preceding plateau and one on the ramp persist exactly up to the sharp ellipse parameter, including equality. Not a result about arbitrary Jordan curves or unrestricted timings. |
| [Sharp elliptic 3+1 cutoff for every fixed ratio k ≥ √2](ellipse-k-sharp-dynamic-cutoff-lean429-source.zip) | Extends the preceding √3:1 classification to every fixed k ≥ √2 on that same spiral and marked itinerary, including the true critical case. The late-stage index and short-side fraction can depend on the parameters. |
| [Exact finite-ramp cutoff for every fixed ratio k ≥ 1](ellipse-all-ratios-dynamic-cutoff-lean429-source.zip) | Completes the classification on the same fixed spiral and marked 3+1 itinerary, including equality; the eligible static corner is on the segment [1/100,1]. For a square the threshold is about 0.33320007, not 1/3. No claim about arbitrary curves or other itineraries. |
| [An explicit folded-drop Jordan curve: all ratios and an action obstruction](folded-drop-jordan-all-ratios-action-lean429-source.zip) | True Jordan embedding; each prescribed sufficiently late three-turn window on its original arm has rectangles of every positive aspect ratio. Real action on late blocks precludes a finite endpoint primitive. The inference using Asano–Ike is a separate written argument, not part of the Lean formalization. |
| [All ratios in one explicit folded normal-copy window](normal-copy-folded-window-lean429-source.zip) | A simple non-centrally symmetric arc has every positive short-to-long ratio in the same true three-turn window, with actual angular backtracking and non-Lipschitz radial data on one specified opposite passage. Not a closed-Jordan or every-tail claim. |
| [Exact local 1/2-Hölder threshold on the three-passage normal copy](normal-copy-exact-half-holder-lean429-source.zip) | On each of the same explicit arc's three left-axis passages there is a true pairwise 1/2-Hölder radial selection on a small cap. No true selection can satisfy an anchored exponent larger than 1/2 there, even with closed-window points allowed. Not a statement about other arcs or every tail. |
| [Frankl: quantitative layer imbalance with seven exterior terminals](frankl-seven-exterior-quantitative-strata-lean429-source.zip) | For the genuine half-frequency closed-row class, with at least 5,000 rows in the filter, one exterior terminal has frequency below 49.5% in the filter and above 50.5% in the complement. The filter contains less than 100/101 of all rows. No Cap, Twins, or rank premise; no general exclusion. |
| [Thin rectangles on two guarded crossings with genuine folds](guarded-folded-crossings-lean429-source.zip) | Prescribed guard conditions give a positive uniform size for all sufficiently thin positive ratios in one true window. Includes folded positive and V-shaped negative specimens; all ratios on a cubic window require the stated additional hypotheses. Not arbitrary Jordan. |
| [Frankl: full fifteen-point double-owner branch](frankl-fifteen-actual-double-owner-full-lean429-source.zip) | Excludes the entire true six-single-owner and one-double-owner branch of the fifteen-point, eight-terminal, Twins model with pair-closure ranks at most four. Allows every genuine pencil merge; leaves the separate unique-owner branch and general conjecture open. |
| [Frankl: seven deep exterior sections at rank three](frankl-rank-three-exterior-shadow-collision-lean429-source.zip) | For a genuine half-frequency row of rank at most three with at least two inner and seven exterior terminals, if all seven exterior closure sections have rank at least two, two coincide as actual rows. No Cap or Twins premise; shallow or repeated sections remain possible. |
| [Frankl: true fifteen-point middle residual](frankl-fifteen-middle-residual-lean429-source.zip) | In the fifteen-point, eight-terminal, Twins model with pair-closure ranks at most four, only the unique-owner case with genuine directed coverage 32–37, owned block mass 21–34, exactly one free terminal, and a genuine merged block can remain. No extra ownership assumption enters; the middle remains open. |
| [Frankl: seven-exterior weighted incidence budget](frankl-seven-exterior-extra-incidence-budget-lean429-source.zip) | For a genuine half-frequency row with at least two inner and exactly seven exterior terminals, m + 4 B ≤ 72 J + 140, where B is the actual complementary layer size and J counts each complementary row's exterior terminals beyond its first. No rank, Cap, or Twins premise for this bound. |
| [Frankl: a heavy terminal-free rank-two slice](frankl-rank-three-heavy-rank-two-slice-lean429-source.zip) | Under the seven-exterior rank-at-most-three assumptions, if all seven true sections have rank at least two, one common genuine rank-two row L with no original terminal captures g actual complementary rows meeting L in R and seeing at least two exterior terminals; m ≤ 356 g + 140. The formal g condition is W ∩ R = L. No general exclusion. |
| [Frankl: finite obstruction for seven deep exterior sections](frankl-seven-exterior-all-deep-finite-obstruction-lean429-source.zip) | If all seven exterior singleton closures have rank at most three and their actual sections in the half-frequency row have rank at least two, the model has at most 198 rows and 49 ground coordinates. The rank-three singleton premise holds under Cap 7. No rank bound on the half-frequency row and no Twins premise. Shallow branches remain open. |
| [Thin rectangles from genuine shoulder extrema and soft endpoint supports](peg-soft-folded-shoulder-crossings-lean429-source.zip) | True folded shoulders let the proof select tilted support endpoints and find rectangles of every stated thin ratio with a uniform size in one actual window. An explicit continuous window realizes 0 < β ≤ 1/62 with half-diagonal >14. Receiver injectivity is verified, not injectivity of the joined window. |
| [Thin rectangles from receiver endpoint supports](peg-folded-endpoint-cap-crossings-lean429-source.zip) | True folded passages under donor secant and receiver endpoint bounds give all 0 < β ≤ 1/62 in one explicit continuous injective window with half-diagonal >14. The new and older guards are incomparable. Dropping either support can leave two separate arcs with no nondegenerate parallelogram; not a closed Jordan counterexample. |
| [Strict square transition for a variable-drop spiral clock](variable-drop-square-strict-transition-lean429-source.zip) | At the specified square-critical ellipse, with a positive limiting drop-to-width ratio, there are macroscopic 3+1 squares below 1/(3√3) and none above in the stated true windows. Equality is not classified. |
| [Nonresonant convex-shell distorted spirals](nonresonant-convex-spiral-lean429-source.zip) | Specified rectangles in arbitrarily late true three-turn windows under a fixed convex-shell approximation. No differentiability assumption. |
| [Actual spiral plateau and phase transport](actual-spiral-phase-plateau-lean429.zip) | A separate theorem for true phase windows on paths satisfying the long-plateau radii conditions, including phase backtracking. |

The **general Frankl conjecture**, the full height-eight case, and the
**general rectangular peg problem** are not claimed solved. Where an archive
includes a separate paper-level discussion, the Lean declarations and checks
identify exactly the formalized claim.

## Release checksums (SHA-256)

```text
fea2cef0744e178628f3bda06dab6b506d7a6795bb9e3bc3190a1cc245c9e296  actual-spiral-phase-plateau-lean429.zip
a65d19f294fa6468c43a2382938ec5cc875f69a16499a505641940fcdb4891ac  fermat-jordan-patchwork-supplement-lean429.zip
cbdbb5a693b71e8b984324698ac3335c7182d658fd8a12642f6780cb67dfd49a  fermat-jordan-question16-lean429.zip
d0eb1105f5ec091b65d2501e8d8d6491ac5a9b681ba003ffe9c1fef35c1cdae9  frankl-eight-low-rank-11122-lean429.zip
ff6242c65c6376c5569cd67ebf09219eff7c08fa835c94cc173807d6e979d28f  frankl-eight-reduced-height-2pow37-lean429.zip
97697891d63a67ab11ea204b3fee49255e4d18daf33e80fd0c28cecfe3498ffe  frankl-seven-maximal-occurrence-columns-lean429.zip
1d05a068f26bec7287dd315fb9be933ae57454a0740bb7c7ffc3fd3955f0c3e6  ganz-bounded-mean-terminal-lean429.zip
a4dcf2f48d77d821ff13dcd29061c5bc5149fbacaa33dbe99862cb3b1256fa9a  nonresonant-convex-spiral-lean429-source.zip
c025747969c55620b86bc726b6f95763fa11dd0ef463c8496b3aa35f1440016c  covering-number-14-6-3-verified-lean429-source.zip
784dfc12491222815d57c72cd3e49320a5be0e8955549029185e8a11f69b0e0d  Frankl-Height8-Thirteen-LowPairs-source.zip
9f9ad0553de42bf577e3c49eef2c88ba2e66e60550d35f2f6361129acdf3f04d  folded-drop-jordan-all-ratios-action-lean429-source.zip
9be9acd8dedd892645653e8bd9b9b802ee8ff998d26d5cfbcad1bf520ca9499b  ellipse-dynamic-cutoff-lean429-source.zip
3f5dc4e295dd9f122748fa24ca1770884212a69df147878dbc231efc8dde92f4  frankl-fourteen-low-pair-lean429-source.zip
6a49b8ba773299a73c3625d1c7fb2cd93b7af5fd5fdfa528a9346e127ebfb2bb  ellipse-k-sharp-dynamic-cutoff-lean429-source.zip
19d179a0e7f83269a819b447d4e9d5c329cc1f6458c3ef0519b45c239a842030  normal-copy-folded-window-lean429-source.zip
88956e42f5fca1706e4b7abda3bac2ac320370199b347c4b8f6e355f5b87a8d3  frankl-height8-exact-eight-finite-bound-lean429-source.zip
e3b7609eb970935c1412a7611a8f44230fe6dfaf110b2ca6bf3cb3bc79c3b934  ellipse-all-ratios-dynamic-cutoff-lean429-source.zip
7f1965fb92407e0acc2033c25f5a8dd21aef0ea674aa5ebf0612acbb6dbec05f  frankl-height8-terminal-twins-finite-bound-lean429-source.zip
73e81381d03c79437f4411f0d9b7843b5e4796af170c647c75eacdc698dd6f45  frankl-fifteen-actual-merged-pencil-lean429-source.zip
b952e5b4835f500671de104dba2a5a48ba30da086c100e152834271b2871f4f0  normal-copy-exact-half-holder-lean429-source.zip
7508c9708a2d65727caba2a111849c1d1d6e61931b841e52ee3e8dea58cc9405  frankl-height8-lossless-nine-promotion-lean429-source.zip
52bc636d914137bf9985fd6620874279463e0dd16437f34ce7fd6d9ba3b99785  frankl-half-row-seven-exterior-finite-bound-lean429-source.zip
058599069a291d64b7ad22bc74f10b2a0129df270fb824fabb53e09dc91bb5b2  frankl-fifteen-solo-two-extremes-lean429-source.zip
119483343e8ca64122c8e69ce036009b4d0d78ac4ad5440310cd2ed72ef8b2bc  frankl-seven-exterior-quantitative-strata-lean429-source.zip
b4c13fec71ecd1e87dcbba261ca7ecf8d4637144112057eb21271eb30cc2455d  guarded-folded-crossings-lean429-source.zip
4b26bbcf15c45b679cc3b21243b72e100011059c5c6aecd759cf6ccabbc7a859  variable-drop-square-strict-transition-lean429-source.zip
0e47b57036698dee0015379c2a6c50aaffd41561ca696f0b119e24ac5a2405c4  frankl-rank-two-full-aux-exclusion-lean429-source.zip
e15d739e690dec8783e5c8bb4492f168701a68a60101a64eaa9451150f557e53  peg-folded-endpoint-cap-crossings-lean429-source.zip
7c3cab07bc22fb3e470ae6132408b512ae5f16540e65cb8427eb204eded020a3  frankl-fifteen-actual-double-owner-full-lean429-source.zip
71a2fc69eddbf50a15f96924169794e58a3c9773a9b42f013846ee5d7eca4dc8  frankl-rank-three-exterior-shadow-collision-lean429-source.zip
6ea6d989b42cd52c334080cb893c95cd91710f58108aa1dd46ae6316c2d9078a  frankl-fifteen-middle-residual-lean429-source.zip
b9c119bb0993b4147e8293b58d0b49b413ccbbff2efec72b7e3b380a2a91a567  frankl-seven-exterior-extra-incidence-budget-lean429-source.zip
394a1d513396520967533cafdd3fc353562c2ebfec9b7209adca678362f504c7  frankl-rank-three-heavy-rank-two-slice-lean429-source.zip
410ac385953f487620979aab3a0b33fc3a923f217c9c6822965d86cd1cd45afd  frankl-seven-exterior-all-deep-finite-obstruction-lean429-source.zip
c73e9252df4e2bee7932429766be710ae02c327c467b4caef861020c9d00464d  peg-soft-folded-shoulder-crossings-lean429-source.zip
```
