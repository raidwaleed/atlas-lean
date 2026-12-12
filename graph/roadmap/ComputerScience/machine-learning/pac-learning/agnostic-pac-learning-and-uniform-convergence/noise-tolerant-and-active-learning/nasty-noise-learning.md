# Learning under nasty noise

When an adversary inspects the whole sample and replaces a binomially distributed fraction $\eta$ of it, accuracy below $2\eta$ is impossible, while classes of finite VC dimension are learnable to accuracy $\varepsilon > 2\eta$ from polynomially many examples.

In the nasty noise model with rate $\eta \in [0, 1/2)$, the learner requests $m$ examples; $m$ points are drawn i.i.d. from $D$ and labeled by the target $c^\star \in C$, a number $K \sim \operatorname{Bin}(m, \eta)$ is drawn, and an adversary that sees the sample, $D$, $c^\star$ and the learner replaces $K$ examples of its choice by arbitrary labeled examples. A learner achieves accuracy $\varepsilon$ with confidence $1 - \delta$ if for every $c^\star \in C$ and $D$ its output $h$ satisfies $D(h \ne c^\star) \le \varepsilon$ with probability at least $1 - \delta$.

**Theorem (Bshouty-Eiron-Kushilevitz).** (i) For every nontrivial class $C$ (containing two concepts that disagree at some point and agree at another) and every $\varepsilon < 2\eta$, no algorithm achieves accuracy $\varepsilon$ with confidence $1 - \delta$ for all targets and distributions, for confidence parameters $\delta$ below an absolute constant (as specified in the source), whatever the sample size. (ii) If $C$ has VC dimension $d < \infty$ and $\varepsilon > 2\eta$, then for every $\delta \in (0,1)$ there is a learner achieving accuracy $\varepsilon$ with confidence $1 - \delta$ from a number of examples polynomial in $d$, $1/(\varepsilon - 2\eta)$ and $\log(1/\delta)$; this learner need not be computationally efficient.

## Expansion

For (i), place a mass strictly between $\varepsilon$ and $2\eta$ on a point where two concepts disagree; in each of the two worlds the adversary uses its $K$ replacements to relabel examples at that point. Since $K$ is independent of the number of examples there, it exceeds half of that number with probability tending to one as $m \to \infty$, and a coupling makes both worlds produce nearly the same sample law and the average over the two worlds of the probability that the output errs there is $1/2+o(1)$, so in at least one of them it is at least $1/2-o(1)$. For the claim at every $m$, couple the two samples whenever $2K$ covers the number of examples at that point. This has probability bounded below uniformly: for $m\eta<1/4$ that number is zero with probability more than $1/2$; otherwise dominate it by a variable $B\sim\operatorname{Bin}(m,2\eta)$ independent of $K$. Then $Z=2K-B$ has mean zero, variance $V\ge1/2$ and fourth moment at most $3V^2+4V\le11V^2$, hence $P(Z>0)\ge1/44$ by interpolation and the Cauchy–Schwarz inequality. For (ii), output a hypothesis of $C$ minimizing disagreements: the adversary replaces $K$ examples, about $\eta m$, each of which can move the difference between the numbers of disagreements of a candidate and of the target by at most two, so that the clean empirical error of the output is at most $2K/m$, and uniform convergence over the VC class controls the clean empirical errors. A good expansion adds pages for the nasty noise model, the two-world construction and the disagreement-minimization analysis.

## Depends on

- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)
- [Learners and proper outputs for a general loss](../learners-and-proper-outputs.md)

## Proof depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)
- [Uniform convergence implies ERM is an agnostic PAC learner](../uniform-convergence-implies-erm-is-an-agnostic-pac-learner.md)

## Sources

- Nader H. Bshouty, Nadav Eiron, Eyal Kushilevitz, *PAC learning with nasty noise*, Theoretical Computer Science 288(2) (2002), Sections 3-4 (the impossibility of accuracy below 2 eta and the polynomial sample bound for finite VC dimension). <https://doi.org/10.1016/s0304-3975(01)00403-0>
