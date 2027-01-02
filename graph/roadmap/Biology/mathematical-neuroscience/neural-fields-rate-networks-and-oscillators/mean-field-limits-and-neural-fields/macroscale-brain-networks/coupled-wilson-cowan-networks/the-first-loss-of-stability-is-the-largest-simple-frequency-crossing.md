# The first loss of stability is the largest simple frequency crossing

Let $T,D,d,\beta$ be real numbers with $\beta\ne 0$, $T+\beta<0$ and $D+\beta d>0$. For
$z\in\mathbb C$, $\tau\ge 0$ and $y\in\mathbb R$, set

$$
\begin{aligned}
f_\tau(z)&=z^2-Tz+D-\beta(z-d)e^{-\tau z},\\
F(y)&=y^2+(T^2-2D-\beta^2)y+D^2-\beta^2d^2.
\end{aligned}
$$

For a real eigenvalue $\mu$ of the Wilson–Cowan coupling matrix, taking $T=a+d$,
$D=ad-bc$ and $\beta=g\mu$ makes $f_\tau$ the characteristic factor of that mode for a common
conduction delay. Stability here means that every root of $f_\tau$ has negative real part.

If $F$ has no positive root, the mode is stable for every $\tau\ge 0$.

Suppose instead that $F$ has a positive root and its largest positive root $\omega^2$, with
$\omega>0$, is simple. There is a least nonnegative delay $\tau_*$ with
$f_{\tau_*}(i\omega)=0$. It is strictly positive, and the following hold:

- The mode is stable for $0\le \tau<\tau_*$.
- At $\tau_*$ the only roots with nonnegative real part are $i\omega$ and $-i\omega$.
  Both are simple.
- There is an $\varepsilon>0$ such that for every $\tau_*<\tau<\tau_*+\varepsilon$,
  $f_\tau$ has two nonreal conjugate roots with positive real part.

## Depends on

- [Linearization and characteristic determinant at a uniform delayed equilibrium](linearization-and-characteristic-determinant-at-a-uniform-delayed-equilibrium.md): the coefficients $a,b,c,d,g$.
- [Characteristic factors for a common conduction delay](characteristic-factors-for-a-common-conduction-delay.md): the mode associated with $\mu$.
- [Complex exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential.md)
- [Derivative at a point](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): a simple root has nonzero derivative.

## Proof depends on

- [A uniform root bound and the complete imaginary-frequency test](a-uniform-root-bound-and-the-complete-imaginary-frequency-test.md)
- [Heine–Borel theorem](../../../../../../Topology/metric-spaces/heine-borel.md): compactness of the delay and root pairs on a bounded delay interval in the closed right half-plane.
- [A continuous function attains its minimum on a nonempty compact set](../../../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the first delay and the minimum modulus on a circle.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Identity theorem for analytic functions](../../../../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md): isolation of the zeros.
- [Uniform continuity on a compact space](../../../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md): control of the perturbation on the circle.
- [Rouché's theorem on a disc](../../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md): persistence of a root in the open right half-plane.
- [Fréchet derivative of a composition](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): differentiation along a root branch.

## Sources

The first loss of stability is derived here from $f_\tau$. With coefficients $(-T,D,-\beta,\beta d)$,
`QuadraticDelay.characteristic_conj` gives conjugate symmetry. At a root $i\nu$ with $\nu>0$ and
$F'(\nu^2)\ne 0$, `QuadraticDelay.exists_crossingBranch` gives a local root branch whose real
part has derivative of the same sign as $F'(\nu^2)$ with respect to the delay.
