# Torus symmetrization of continuous plurisubharmonic exhaustions

Let $n\ge 1$ and let $U\subseteq\mathbb C^n$ be a Reinhardt domain, not necessarily complete. Write $T=\{\lambda\in\mathbb C^n:|\lambda_j|=1\text{ for all }j\}$ and $\lambda z=(\lambda_j z_j)_{j=1}^n$.

For every continuous plurisubharmonic function $u:U\to\mathbb R$, the orbit maximum

$$
M(z)=\max_{\lambda\in T}u(\lambda z)
$$

is continuous and plurisubharmonic on $U$, and $M(\mu z)=M(z)$ for all $z\in U$ and $\mu\in T$. Here a continuous function $f:U\to\mathbb R$ is plurisubharmonic if $f(a)\le\frac1{2\pi}\int_0^{2\pi}f(a+re^{i\theta}w)\,d\theta$ for all $a,w\in\mathbb C^n$ and $r>0$ such that $a+tw\in U$ for every complex $t$ with $|t|\le r$.

If $u$ is an exhaustion, so is $M$: for every real $c$, the closure of $\{z\in U:M(z) < c\}$ in $\mathbb C^n$ is compact and contained in $U$.

See [Complete Reinhardt domain](complete-reinhardt-domain.md) for Reinhardt domains, [Torus maxima of continuous functions on Reinhardt domains](torus-maxima-of-continuous-functions-on-reinhardt-domains.md) for the maximum over the torus and [Hartogs pseudoconvexity by a continuous exhaustion](hartogs-pseudoconvexity.md) for exhaustions.

## Proof sketch

One proof uses:

- [Torus maxima of continuous functions on Reinhardt domains](torus-maxima-of-continuous-functions-on-reinhardt-domains.md)
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): comparison of angular means.

## Sources

- The orbit maximum theorem is derived here. For the Reinhardt, complex-line and exhaustion conventions only: [Jiří Lebl, *Tasty Bits of Several Complex Variables*, version 4.5 (2026, §1.2, p. 25; §2.4, Definition 2.4.8, pp. 83–84; §2.5, Definition 2.5.3, p. 92)][lebl2026scv] (not read; unverified).

[lebl2026scv]: https://www.jirka.org/scv/scv.pdf
