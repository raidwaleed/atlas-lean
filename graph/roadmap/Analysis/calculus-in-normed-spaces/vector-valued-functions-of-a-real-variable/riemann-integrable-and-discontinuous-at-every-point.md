# A Hilbert-space-valued function on $[0,1]$ that is Riemann integrable and discontinuous at every point

Let $H = \ell^2([0,1])$ be the real Hilbert space of the functions $x : [0,1] \to \mathbb{R}$ with $\sum_{s \in [0,1]} x(s)^2 < \infty$, with the inner product $\langle x, y \rangle = \sum_{s \in [0,1]} x(s)\,y(s)$. For $t \in [0,1]$ let $e_t \in H$ be the function with $e_t(t) = 1$ and $e_t(s) = 0$ for $s \ne t$. Define

$$
f : [0,1] \to H , \qquad f(t) = e_t .
$$

Then $f$ is discontinuous at every point of $[0,1]$, and $f$ is Riemann integrable on $[0,1]$ with integral $0$: for every $\varepsilon > 0$ there is $\delta > 0$ such that

$$
\Big\| \sum_{k=1}^{n} (x_k - x_{k-1})\, f(\xi_k) \Big\| < \varepsilon
$$

for every [tagged partition](../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/tagged-partition.md) $0 = x_0 < x_1 < \dots < x_n = 1$ with tags $\xi_k \in [x_{k-1}, x_k]$ and [mesh](../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/mesh.md) less than $\delta$.

## Expansion

The family $(e_t)_{t \in [0,1]}$ is orthonormal. So $\|f(s) - f(t)\|^2 = \|e_s\|^2 + \|e_t\|^2 = 2$ for all $s \ne t$ in $[0,1]$. Every point $t$ of $[0,1]$ is a limit of points $s \ne t$ of $[0,1]$, so $f$ is not continuous at $t$.

Let a tagged partition of $[0,1]$ with mesh $\eta$ be given. For $s \in [0,1]$ let $w(s)$ be the sum of the lengths $x_k - x_{k-1}$ over the indices $k$ with $\xi_k = s$, and $w(s) = 0$ if there is no such $k$. A point $s$ lies in at most two of the intervals $[x_{k-1}, x_k]$, so $w(s) \le 2\eta$. The function $w$ is nonzero at finitely many points, and the sum of its values is $\sum_{k=1}^n (x_k - x_{k-1}) = 1$. Since the vectors $e_s$ are orthonormal,

$$
\Big\| \sum_{k=1}^{n} (x_k - x_{k-1})\, f(\xi_k) \Big\|^2 = \Big\| \sum_{s} w(s)\, e_s \Big\|^2 = \sum_{s} w(s)^2 \le 2\eta \sum_{s} w(s) = 2\eta .
$$

So $\delta = \varepsilon^2/2$ has the required property. This is the proof, and it is not part of the statement.

- Source-check: look in Gordon's article for an example of a Riemann integrable function that is discontinuous at every point, compare the statement with it and give the place.

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [The three exponent cases for a family of vectors](../../banach-spaces/sequence-spaces/membership-in-an-space/the-three-exponent-cases-for-a-family-of-vectors.md): the case $p = 2$ of real families indexed by $[0,1]$.
- [Tagged partition](../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/tagged-partition.md)
- [Mesh of a partition](../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/mesh.md)

## Proof depends on

- [Orthonormal family](../../hilbert-spaces/separable-hilbert-spaces/orthonormal-family.md)
- [Subinterval lengths are at most the mesh](../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/le-mesh.md)
- [Subinterval lengths of a partition telescope](../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/sum-sub-eq.md)

## Sources

- R. Gordon, "Riemann integration in Banach spaces", *Rocky Mountain Journal of Mathematics* 21 (1991) (not read; unverified).
