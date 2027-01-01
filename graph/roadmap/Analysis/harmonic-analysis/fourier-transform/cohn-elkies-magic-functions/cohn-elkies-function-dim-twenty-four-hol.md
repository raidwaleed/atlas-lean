# The magic function in dimension 24

This settles [A Cohn–Elkies function in dimension 24](cohn-elkies-function-dim-twenty-four.md) in the affirmative: its statement holds.

There is a radial real Schwartz function $f$ on $\mathbb{R}^{24}$ with $f(0) = \hat f(0) = 1$, $f(x) \le 0$ for every $x$
with $|x| \ge 2$, and $\hat f(\xi)$ real and nonnegative for every $\xi$, where
$\hat f(\xi) = \int f(x) e^{-2\pi i\langle x, \xi\rangle}\,dx$. Cohn, Kumar, Miller, Radchenko and Viazovska constructed
such a function, the auxiliary function that the Cohn–Elkies linear programming bound needs in dimension 24 for the
radius $2$. The result is only that such a function exists: neither that bound, nor the density of the Leech lattice
packing, nor its optimality is part of it.

## Remarks

The source's claims beyond the statement above. With this function Cohn, Kumar, Miller, Radchenko and Viazovska prove that
the Leech lattice gives the densest sphere packing in dimension 24 (*The sphere packing problem in dimension 24*,
Theorem 1.1). See
[Sphere packing in dimensions 8 and 24: optimal densities hold](../../../../Geometry/discrete-geometry/packings-and-coverings/euclidean-sphere-packings/sphere-packing-in-dimensions-8-and-24/sphere-packing-density-eight-twenty-four-2.md).

## Sources

- A. Kumar (with H. Cohn), in Gitter und Anwendungen, Oberwolfach Reports 2 (2005), Report 1/2005, p. 36, DOI 10.4171/OWR/2005/01; resolution: H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, The sphere packing problem in dimension 24, Ann. of Math. (2) 185 (2017), arXiv:1603.06518, Section 4 (proof of Theorem 1.1): the radial Schwartz function f on ℝ²⁴ constructed there has f(0) = f̂(0) = 1 and satisfies the hypotheses of the linear programming bound, Theorem 1.2, with r = 2 (f(x) ≤ 0 for |x| ≥ 2, f̂ ≥ 0), where f̂(y) = ∫ f(x) e^\{-2πi⟨x, y⟩\} dx, https://arxiv.org/abs/1603.06518.
