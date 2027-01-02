# Otter's asymptotic enumeration theorem for unlabeled trees

Let $r_n$ and $t_n$ be the numbers of isomorphism classes of rooted and of unrooted unlabeled trees with $n$ vertices, so that $r_0=t_0=0$, and $r(x)=\sum_{n\ge1}r_nx^n$, $t(x)=\sum_{n\ge1}t_nx^n$.

**Theorem.**

1. As formal power series over $\mathbb Q$, $t(x)=r(x)-\tfrac12\big(r(x)^2-r(x^2)\big)$.
2. There are real numbers $\alpha=2.95576528565\ldots$ and $b=0.43992401257\ldots$, that is, $2.95576528565\le\alpha<2.95576528566$ and $0.43992401257\le b<0.43992401258$, such that the series $r$ has radius of convergence $\rho=1/\alpha$, converges at $\rho$ with sum $r(\rho)=1$, has a square-root singularity at $\rho$, that is, $r(x)=g(x)-h(x)\sqrt{1-x/\rho}$ for some $\delta>0$, all real $x$ with $\rho-\delta<x<\rho$ and real functions $g$ and $h$ analytic at $\rho$ with $h(\rho)\ne0$, satisfies $r(x)=x\exp\big(\sum_{k\ge1}r(x^k)/k\big)$ for every real $x$ with $|x|<\rho$, and, as $n\to\infty$,

$$r_n\sim b\,\alpha^nn^{-3/2},\qquad t_n\sim2\pi b^3\,\alpha^nn^{-5/2}.$$

Hence $r(x)=x\exp\big(\sum_{k\ge1}r(x^k)/k\big)$ also as formal power series over $\mathbb Q$, since both sides are power series that agree near $0$. Hence also the unrooted count is smaller than the rooted count by a factor of order $n$.

## Proof sketch

(1) A rooted tree is a root with a multiset of rooted subtrees, counted by the [multiset generating function](../symbolic-methods-and-marked-parameters/ordinary-symbolic-method/multiset-class-ogf.md); the unrooted equation is Otter's dissimilarity theorem, rooting at a vertex or at an edge, with an unordered pair of rooted trees for edge-rooting. (2) Write $r=x\,e^{r}\,E(x)$ with $E(x)=\exp(\sum_{k\ge2}r(x^k)/k)$ analytic on a disk of radius $\rho^{1/2}>\rho$; so $r$ is a branch of $F(x,y)=0$ for $F(x,y)=y-xE(x)e^y$. Along $F(x,y)=0$ we have $F_y=1-y$. The positive radius $\rho<1$ is singular by Pringsheim's theorem; the increasing branch stays below $1$ for $0<x<\rho$ and must tend to $1$ as $x\to\rho^-$, since otherwise the implicit function theorem continues it. So $r(\rho)=1$. At $(\rho,1)$, $F_x$ and $F_{yy}$ are nonzero, giving a square-root branch by [the branches of an implicit equation at a quadratic point](../singularity-analysis/recursive-schemas/quadratic-implicit-branches.md). On $|x|=\rho$ away from $\rho$, $|r(x)|<1$ by the positivity of all coefficients $r_n$ with $n\ge1$, so the branch extends there; the local expansion in a slit neighbourhood of $\rho$ now permits transfer, and [the transfer theorem](../singularity-analysis/transfer-theorems/transfer-in-delta-domains/single-singularity-transfer.md) gives $r_n\sim b\alpha^nn^{-3/2}$. In $t$ the singular terms of order $(1-x/\rho)^{1/2}$ cancel between $r$ and $\tfrac12r^2$, leaving a $(1-x/\rho)^{3/2}$ term, which gives the $n^{-5/2}$ law with constant $2\pi b^3$.

The sketch uses [Ordinary generating function of a multiset class](../symbolic-methods-and-marked-parameters/ordinary-symbolic-method/multiset-class-ogf.md), [Branches of an implicit equation at a quadratic point](../singularity-analysis/recursive-schemas/quadratic-implicit-branches.md) and [Transfer of an expansion at one singularity](../singularity-analysis/transfer-theorems/transfer-in-delta-domains/single-singularity-transfer.md).

## Remarks

Otter introduced the dissimilarity characteristic of a tree, which turns rooted counts into unrooted ones, and determined the constant $\alpha$; Pólya had already obtained the exponential growth of rooted trees and of chemical trees. The numerical constants are computed from the functional equation, not given in closed form. The same mechanism gives the growth of alkane counts in [Otter's asymptotic enumeration theorem for alkanes](../../../../Chemistry/chemical-informatics-and-molecular-design/chemical-enumeration-and-molecular-topology/otter-asymptotic-alkane-enumeration.md).

Otter's dissimilarity theorem is equivalent to the dissymmetry theorem: vertex-rooted plus edge-rooted minus arc-rooted trees count each tree once.

These remarks are not part of the formal statement.

## Sources

- Richard Otter, *The Number of Trees*, Annals of Mathematics 49 (1948), no. 3, 583–599. <https://doi.org/10.2307/1969046>
- G. Pólya and R. C. Read, *Combinatorial Enumeration of Groups, Graphs, and Chemical Compounds*, Springer, 1987, chapter *Asymptotic Evaluation of the Number of Combinations*, pp. 75–95. <https://doi.org/10.1007/978-1-4612-4664-0>
