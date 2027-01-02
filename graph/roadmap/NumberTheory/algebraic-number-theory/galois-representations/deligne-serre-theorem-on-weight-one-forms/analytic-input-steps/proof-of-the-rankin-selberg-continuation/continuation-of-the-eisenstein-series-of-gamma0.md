# Continuation of the Eisenstein series of Γ₀(N) at the cusp ∞

Let $N \ge 1$, let $E_N(z, s)$ be the Eisenstein series of $\Gamma_0(N)$ at the cusp $\infty$ and $\zeta_N(s) = \sum_{(n, N) = 1} n^{-s}$,
as on the page [through Epstein zeta functions](eisenstein-series-of-gamma0-via-epstein-zeta.md), and let
$\Lambda(w, s) = \pi^{-s} \Gamma(s) Z(w, s)$ be the completed [Epstein zeta function](../../../../../modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-binary-functional-equation.md) of the form $Q_w$,
for $w$ in the upper half-plane.
Then for each $z$ in the upper half-plane, $\zeta_N(2s) E_N(z, s)$ extends to a meromorphic function $F(s)$ of $s \in \mathbb{C}$ whose
only pole is a simple pole at $s = 1$, with residue $\pi \varphi(N)/(2N^2)$, where $\varphi$ is
[Euler's function](../../../../../arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md); and, with $\mu$ the
[Möbius function](../../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md),

$$2\, \pi^{-s}\, \Gamma(s)\, F(s) = N^{-s} \sum_{d \mid N} \mu(d)\, d^{-s}\, \Lambda(Nz/d, s).$$

Moreover $\Lambda(w, s) = \Lambda(w, 1 - s)$ as meromorphic functions, and pointwise for $s \ne 0, 1$.

For $\operatorname{Re}(s) > 1$, $F(s) = \zeta_N(2s) E_N(z, s)$ with the series of the linked page. The completed
identity is an identity of meromorphic functions, read pointwise away from $s = 1$ and $s = 0, -1, -2, \dots$; at these
exceptional points use meromorphic continuation, not pointwise multiplication.

## Proof sketch

For $\operatorname{Re}(s) > 1$ the Eisenstein series
[converges absolutely](absolute-convergence-of-the-eisenstein-series-of-gamma0.md). The statement follows from the
identity $2 \zeta_N(2s) E_N(z, s) = N^{-s} \sum_{d \mid N} \mu(d) d^{-s} Z(Nz/d, s)$ for $\operatorname{Re}(s) > 1$,
from the continuation of $Z(w, s)$, whose only pole is a simple pole at $s = 1$ with residue $\pi$ for every $w$, from
$\sum_{d \mid N} \mu(d)/d = \varphi(N)/N$, and from the functional equation of $\Lambda$.

## Sources

- A. P. Ogg, *On a convolution of L-series*, Invent. Math. 7 (1969), 297–312: §2, p. 303 and p. 304 (the function
  $I(\tau, s) = (y/\pi)^s \Gamma(s) G(\tau, s)$, which is $\Lambda(\tau, s)$).
- W.-C. W. Li, *Newforms and functional equations*, Math. Ann. 212 (1975), 285–315: §4, pp. 312–313.
