# A continuous surface density on a sphere is determined by its test integrals

Let $U\subseteq\mathbb R^3$ be open and $S=\{x:|x|=h\}\subseteq U$ a sphere of radius $h>0$, with normalized two-dimensional Hausdorff measure $dS$. If $f:S\to\mathbb R$ is continuous and $\int_S f\varphi\,dS=0$ for every [test function](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md) $\varphi\in C_c^\infty(U)$, then $f=0$ everywhere on $S$.

## Depends on

- [Test function on an open set](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [A smooth compactly supported cutoff](../../../Analysis/calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md): for $x_0\in S$ and a ball $B(x_0,r)$ with closure in $U$, a smooth $\varphi$ with values in $[0,1]$, support in $B(x_0,r)$ and $\varphi(x_0)=1$; by continuity $\varphi>1/2$ on a smaller ball $B(x_0,r')$.
- A cap $S\cap B(x_0,r')$ with $r'>0$ has positive surface measure: the sphere has positive total area $4\pi h^2$; rotations about the origin are isometries mapping $S$ to itself and caps to caps of the same radius, and the Hausdorff measure is invariant under isometries (Mathlib, `IsometryEquiv.hausdorffMeasure_image`); by compactness finitely many rotated copies of the cap cover $S$, so by finite subadditivity (Mathlib, `MeasureTheory.measure_biUnion_finset_le`) the cap cannot have measure zero (plain text otherwise).
- A continuous function on a compact set attains its minimum, so $f$ positive on the compact cap $S\cap\overline{B(x_0,r)}$ has a positive lower bound $m$ there (Mathlib, `IsCompact.exists_isMinOn`); $f\varphi$ is continuous on the compact sphere, which has finite surface measure, hence integrable (Mathlib, `ContinuousOn.integrableOn_compact`), and $f\varphi\ge\frac m2\mathbf 1_{S\cap B(x_0,r')}\ge0$ on $S$, so by monotonicity of the integral $\int_Sf\varphi\,dS\ge\frac m2\,|S\cap B(x_0,r')|>0$ (Mathlib, `MeasureTheory.integral_mono_of_nonneg`).

## Related results

- [Vanishing after every compactly supported smooth test](../../../Analysis/distributions/smooth-tests-detect-almost-everywhere-vanishing/vanishing-after-every-compactly-supported-smooth.md): the almost-everywhere version for an arbitrary measure on $\mathbb R^3$; with continuity it gives the same conclusion, but it uses tests on all of $\mathbb R^3$.

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
