# Fourth moments decay along expander walks

Let $G$ be a regular undirected multigraph with finite vertex set $V$ and finite edge-label set $L$.
Its rotation map is an involution of $V \times L$: the image $(w,j)$ of $(v,i)$ means that
label $i$ at $v$ leads to $w$ with reverse label $j$.
The [normalized walk](../../../graph-families-and-operations/expansion-and-mixing/expander-graph-operations/walk-operator.md)
$W$ averages the values at the neighbours of a vertex, counting one per label.
Write $\mathbb{E}_v$ for the uniform average over $V$. An empty average is zero, so $W=0$ in degree zero.

The [absolute spectral expansion](../../../graph-families-and-operations/expansion-and-mixing/expander-graph-operations/spectral-expansion.md)
$\lambda$ is the infimum of the numbers $c \ge 0$ such that
$\mathbb{E}_v (Wh)(v)^2 \le c^2 \mathbb{E}_v h(v)^2$ for every mean-zero $h : V \to \mathbb{R}$.

For every $f : V \to \mathbb{R}$, one step cannot increase the fourth moment:

$$\mathbb{E}_v (Wf)(v)^4 \le \mathbb{E}_v f(v)^4.$$

If $\mathbb{E}_v f(v) = 0$, then for all nonnegative integers $s,t$,
with $W^0$ the identity and $\lambda^0=1$ even when $\lambda=0$,

$$\mathbb{E}_v (W^{s+t} f)(v)^4 \le (\lambda^{4s} + \lambda^{2t})\, \mathbb{E}_v f(v)^4.$$

In particular,

$$\mathbb{E}_v (W^{2t} f)(v)^4 \le 2\lambda^{2t}\, \mathbb{E}_v f(v)^4.$$

## Proof sketch

Jensen's inequality gives $(Wf)^2 \le W(f^2)$ pointwise. For mean-zero $f$, put $g = W^s f$; then $(W^t g)^4 \le (W^t g^2)^2$, and $g^2$ is its mean $m = \mathbb{E} g^2 \le \lambda^{2s}\mathbb{E} f^2$ plus a mean-zero part whose second moment $W^t$ reduces to at most $\lambda^{2t}$ times its original value, which is at most $\mathbb E g^4\le\mathbb E f^4$ by the one-step bound. Combining with $(\mathbb{E} f^2)^2 \le \mathbb{E} f^4$ gives the bound.

## Remarks

For positive degree and nonempty $V$, the one-step bound is the $L^4$ contraction of a reversible Markov operator, requiring no spectral gap, obtained without interpolation.

## Sources

- S. Hoory, N. Linial, A. Wigderson, "Expander Graphs and Their Applications", Bulletin of the American Mathematical Society, 2006 (not read; unverified).
- S. P. Vadhan, "Pseudorandomness", Foundations and Trends in Theoretical Computer Science, 2012.
