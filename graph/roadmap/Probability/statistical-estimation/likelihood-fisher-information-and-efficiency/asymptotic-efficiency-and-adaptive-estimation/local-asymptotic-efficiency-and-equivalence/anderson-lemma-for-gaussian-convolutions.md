# Anderson's lemma for Gaussian convolutions

Let $d \ge 1$ be an integer and let $G = N_d(0,S)$ be the centred Gaussian law on
$\mathbb R^d$ with real symmetric positive definite covariance matrix $S$.
The ATLAS roadmap presents the following two claims together, crediting the works below.

1. For every closed convex set $C \subseteq \mathbb R^d$ with $-C=C$ and every
   $y \in \mathbb R^d$, the translate $C+y=\{x+y:x\in C\}$ satisfies $G(C+y) \le G(C)$.
   This includes $C=\varnothing$ and $y=0$.
2. Let $\ell : \mathbb R^d \to [0,\infty)$ satisfy $\ell(-x)=\ell(x)$ for all $x$.
   Suppose $\{x : \ell(x) \le c\}$ is closed and convex for each $c \ge 0$.
   For every Borel probability measure $M$ on $\mathbb R^d$, additive convolution with $M$
   satisfies

    $$
    \int_{\mathbb R^d} \ell\,dG \le \int_{\mathbb R^d} \ell\,d(G*M).
    $$

    The loss is finite at each point, but either integral may be infinite.

## Informally uses

- [The multivariate Gaussian density](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)
- [Prékopa–Leindler inequality](../../../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/prekopa-leindler.md)
- [Brunn–Minkowski inequality](../../../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/brunn-minkowski.md)

## Proof sketch

Write $\Sigma=S$. For (1), fix a closed convex symmetric set $C \subseteq \mathbb{R}^d$ and any $y \in \mathbb{R}^d$. Because $C = -C$ is convex, the midpoint set $\frac{1}{2}((C + y) + (C - y))$ is contained in $C$. The Lebesgue density $\varphi_\Sigma(x) = (2\pi)^{-d/2}(\det \Sigma)^{-1/2}\exp(-\frac{1}{2}x^\top \Sigma^{-1} x)$ is even and log-concave: for all $u, v \in \mathbb{R}^d$, $\varphi_\Sigma(\frac{u+v}{2}) \ge \sqrt{\varphi_\Sigma(u)\varphi_\Sigma(v)}$. Applying the Prékopa–Leindler inequality (or Brunn–Minkowski to superlevel sets of $\varphi_\Sigma$ intersected with $C \pm y$) yields

$$
N_d(0, \Sigma)(C) \ge \sqrt{N_d(0, \Sigma)(C + y)\,N_d(0, \Sigma)(C - y)} = N_d(0, \Sigma)(C + y),
$$

where the equality uses symmetry of $C$ and $\varphi_\Sigma$.

For (2), put $C_c=\{x:\ell(x)\le c\}$. Applying Fubini–Tonelli to the layer-cake identity $\ell(x) = \int_0^\infty \mathbf{1}_{\{\ell(x) > c\}}\,dc = \int_0^\infty (1 - \mathbf{1}_{C_c}(x))\,dc$ gives

$$
\int_{\mathbb{R}^d} \ell(x)\,\bigl(N_d(0, \Sigma) * M\bigr)(dx) = \int_{\mathbb{R}^d} \int_0^\infty \bigl(1 - N_d(0, \Sigma)(C_c - y)\bigr)\,dc\,M(dy) \ge \int_0^\infty \bigl(1 - N_d(0, \Sigma)(C_c)\bigr)\,dc = \int_{\mathbb{R}^d} \ell(x)\,N_d(0, \Sigma)(dx),
$$

using (1) on every centrally symmetric closed convex sublevel set $C_c$.

## Sources

- [ATLAS roadmap, *Anderson's lemma for Gaussian convolutions*, hypotheses and items 1 and 2 before the proof sketch](https://github.com/facebookresearch/atlas-lean/blob/915ba62653a12309ed6a4b62da3b0e8269398673/graph/roadmap/Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/anderson-lemma-for-gaussian-convolutions.md#L5-L24).
- T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set and some probability inequalities*, Proceedings of the American Mathematical Society 6(2) (1955), 170–176, Theorem 1 (not read; unverified).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 8.5 (not read; unverified).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Lemma 38.4 (not read; unverified).
