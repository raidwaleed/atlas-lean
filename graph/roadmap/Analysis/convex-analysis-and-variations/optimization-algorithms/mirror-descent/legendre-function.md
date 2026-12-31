# Legendre function

Let $D \subseteq \mathbb R^d$ be a nonempty open [convex set](../../../../Geometry/convex-geometry/convex-set.md) with closure
$\bar D$, and let $F : \mathbb R^d \to \mathbb R$ be a function. $F$ is called a Legendre function on $\bar D$ when

1. $F$ is continuous and strictly convex on $\bar D$, and continuously differentiable on $D$;
2. for every point $z \in \bar D \setminus D$, $\|\nabla F(x)\| \to \infty$ as $x \in D$ tends to $z$, where $\nabla F$ is the
   [gradient](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md) and
   $\|v\| = \max_i |v_i|$ is the maximum norm on $\mathbb R^d$, which is $0$ when $d = 0$.

See [Bregman divergence in gradient form](bregman-divergence-in-gradient-form.md) for the divergence $D_F$ of $F$, and
[Dual space of a Legendre function](dual-space-of-a-legendre-function.md) for the set $\nabla F(D)$.

## Remarks

Only the values of $F$ on $\bar D$ matter: a function that agrees with $F$ on $\bar D$ is Legendre on $\bar D$ whenever $F$
is. So the notion makes sense for a function $F : \bar D \to \mathbb R$, through any extension of $F$ to $\mathbb R^d$. Any
norm on $\mathbb R^d$ gives the same condition 2, because all norms on $\mathbb R^d$ are equivalent. When $D = \mathbb R^d$,
the set $\bar D \setminus D$ is empty and condition 2 is void. This is not part of the definition.

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 5.2, Definition 5.3, p. 70, and its footnote saying that any norm may be used. The source writes that $F$ is strictly convex without naming the set; the definition takes strict convexity on $\bar D$, the domain of $F$.
