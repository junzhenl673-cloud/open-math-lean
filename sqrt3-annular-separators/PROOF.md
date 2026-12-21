# Proof overview

Write the annulus as (1\le |z|\le R). The proof first handles (R<\sqrt3) and odd winding; then a compactness and winding argument gives the closed endpoint, arbitrary compact separators, and every nonzero winding.

## A cutoff keeps the chords large

The parameter space of an unordered pair of points of a circle is a Möbius band. A point in it supplies a geometric chord with midpoint (m) and, off the zero-length locus, a direction modulo a half-turn. Work with pairs of chords having common midpoint and directions differing by (60^\circ), and retain only pairs whose midpoint lies in the disk of radius (c=(1+R^2)/4).

If the midpoint has norm (x<1), for one of the two half-chord vectors (v) of length (d) we have (|m\cdot v|\ge xd/2), by resolving the two chord directions in their bisector frame. The inner radial bound gives (x^2+d^2-xd\ge1), hence (d\ge1). Comparing the inner and outer endpoint norms gives (R^2\ge1+2xd\ge1+2x). There can be no such pair at (x=c) when (R<\sqrt3). If the lengths are equal, the four endpoints form a rectangle with sides (d,\sqrt3d), and therefore short side at least 1. Compactness supplies strict margins for the cutoff and for avoiding zero-length chords when passing to nearby tests.

## Count at the reference loop and transport the parity

An odd-winding loop is joined inside the annulus to a unit-circle reference with the same winding (k). Use one finite signed grid on the chord band and the time parameter. The midpoint and phase data are shared across all tests, including common faces and the Möbius seam; the same finite perturbation is used in both time directions and in all three-chord tests. Real local phase lifts differ by integers on overlap. Finite affine genericity, using independently moving source vertices where the test requires them, gives regular time graphs and transverse terminal matches. No differentiability of the original loop or its homotopy is required.

At the unit-circle reference, fixing either chord's projection coordinate gives exactly (|k|^3) roots; the two phase conventions differ by a sign. Local invertible affine models, explicit separation from the other grid points, and small slope error give one true perturbed root per reference root and no others. The time graph preserves the endpoint parity. On the terminal closed components, the two projection winding sums are thus both 1 modulo 2. The proof counts intersections on the actual grid, including nodes on grid faces and the twisted seam.

## The star contradiction

This is the star mechanism of [Matschke, §4.3–4.4](https://arxiv.org/html/1001.0186v2#S4.SS3), applied with the common annular cutoff. Suppose there is no rectangle of the required size. Each component of the terminal pair graph has a constant color: the first true chord is shorter (S) or longer (L) than the second. Denote the total winding parities in the two projections by (s_x,l_x,s_y,l_y). We have (s_x+l_x=s_y+l_y=1).

Consecutive pairs match at the middle chord, producing an ordered star of three chords. Their phase differences add to one half-turn, so cycling the star partitions match points into orbits of size three. Every orbit has exactly one switch each way, because strict length comparisons around a cycle cannot all have the same sign. The mod-two intersection rule on the Möbius band gives switch parities (s_y l_x) and (l_y s_x). Their equality implies (s_y=s_x), so the switch parity, and hence the orbit parity, is zero. On the other hand the total match parity is ((s_y+l_y)(s_x+l_x)=1); each orbit contributes three. This contradiction proves the strict odd-winding statement.

## Closed annulus and compact separators

For a compact separator in a strict annulus, take a fine square grid inside the bounded complementary component at the origin. Cancel oppositely oriented interior edges. The resulting balanced graph has closed walks near the separator, with total winding 1, so one walk has odd winding. Normalize its radial band, apply the strict theorem, and pass to a limit of the four vertices. At the closed radius (sqrt3), first truncate the radial coordinate slightly from above while leaving it at least 1, then use compactness again. The walks or their parametrizations need not converge. The image of a continuous loop with nonzero winding is a separator because the index is locally constant away from the image and vanishes far away.

The final Euclidean output in the source proves all four points distinct, opposite corners with common midpoint, orthogonal adjacent edges, exact Euclidean aspect ratio, and the lower bound on the actual shorter edge. Equality in the universal short-edge bound is possible on the unit circle. Nothing here states that the outer radius is optimal.
