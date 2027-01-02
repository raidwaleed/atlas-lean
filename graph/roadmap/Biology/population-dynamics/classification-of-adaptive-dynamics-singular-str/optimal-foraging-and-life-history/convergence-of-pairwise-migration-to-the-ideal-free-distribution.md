# Convergence of pairwise migration to the ideal free distribution

Let $H\ge 1$ be an integer and $M>0$ the total density. A population state is a vector
$p\in\Delta_H$ of nonnegative patch shares with $\sum_{i=1}^H p_i=1$.
Let $V_i:[0,\infty)\to\mathbb R$ be continuous and strictly decreasing, and let
$u_i(p)=V_i(Mp_i)$ be the payoff in patch $i$. Label the patches in nonincreasing
order of $r_i=V_i(0)$, in any order within ties.

For each destination $j$ let $\varphi_j:[0,\infty)\to[0,\infty)$ be continuous,
with $\varphi_j(0)=0$ and $\varphi_j(s)>0$ for every $s>0$.
An individual in patch $i$ moves to patch $j$ at rate

$$
T_{ij}(p)=\varphi_j\bigl(\max\{u_j(p)-u_i(p),0\}\bigr).
$$

An empty patch is eligible as a destination, but equal payoffs induce no movement
between the two patches. For every $p^0\in\Delta_H$, there exists a continuously
differentiable path $p:[0,\infty)\to\Delta_H$ satisfying $p(0)=p^0$ and

$$
\dot p_i(t)=\sum_{j=1}^H\bigl(p_j(t)T_{ji}(p(t))-p_i(t)T_{ij}(p(t))\bigr)
\qquad(1\le i\le H,\ t\ge 0),
$$

with the right derivative at zero. Every such path converges as $t\to\infty$ to the
unique ideal free distribution $p^*$, whether it occupies all patches or only some.

## Depends on

- [Standard simplex](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)
- [Ideal free distribution](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/ideal-free-distribution/is-ifd.md)
- [Cumulative payoff maximization characterizes ideal free states](cumulative-payoff-maximization-characterizes-ideal-free-states.md): existence and uniqueness of $p^*$.
- [The exact occupied prefix at an ideal free distribution](the-exact-occupied-prefix-at-an-ideal-free-distribution.md): the support of $p^*$ excludes patches tied at the cutoff.
- [Impartial pairwise comparison protocol](../../../../GameTheory/noncooperative-games/evolutionary-dynamics-and-revision-protocols/ipc-protocol.md)
- [Mean dynamic of a revision protocol](../../../../GameTheory/noncooperative-games/evolutionary-dynamics-and-revision-protocols/mean-dynamic.md)
- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md)
- [Derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md): the closed $1$-neighbourhood $K_1$ of $\Delta_H$ in $\mathbb R^H$ is compact, so the extended field below is bounded on it; fix a common bound $K>0$.
- [Peano existence theorem on a cylinder](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/euler-polygons-and-the-peano-theorem/peano-existence-theorem-on-a-cylinder.md): on $[a,a+1]\times\{y:\lVert y-z\rVert\le1\}$ with $z\in\Delta_H$ the maximum of the field is at most $K$, so the solution it gives is defined on at least $[a,a+b]$ with $b=\min\{1,1/K\}$; it is restricted to $[a,a+b]$, the same length for every $z$, before the pieces are joined.
- [The mean dynamic preserves the total mass](../../../../GameTheory/noncooperative-games/evolutionary-dynamics-and-revision-protocols/sum-mean-dynamic.md): on nonnegative vectors the extended field is the mean dynamic of the protocol, so its coordinates sum to $0$ (the terms with $j=i$ cancel).
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): a coordinate whose derivative is nonnegative while it is negative cannot decrease there, and $t\mapsto\Phi(p(t))$ is nondecreasing with increments at least $\varepsilon\delta/2$ on the intervals below.
- [Intermediate values on a preconnected domain](../../../../Topology/ordered-topological-spaces/intermediate-value-theorem/intermediate-values-on-a-preconnected-domain.md): if $p_i(t_1)<0$ with $p_i\ge0$ at the start, the set of earlier times with $p_i\ge0$ is closed by continuity, and its largest element $t_0$ has $p_i(t_0)=0$ by the intermediate value theorem, with $p_i<0$ on $(t_0,t_1]$.
- [Bounding displacement by elapsed time](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/mean-value-bound-on-a-segment/bounding-displacement-by-elapsed-time.md): $\lVert\dot p\rVert\le K$ gives $\lVert p(t)-p(s)\rVert\le K|t-s|$.
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md) and [Chain rule in one variable](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): with the integrand extended to $s\mapsto V_i(M\max\{s,0\})$, continuous on $\mathbb R$, the two-sided derivative of $u\mapsto\int_0^uV_i(M\max\{s,0\})\,ds$ at $u=p_i(t)\ge0$, an empty patch included, is $V_i(Mp_i(t))$, so $\frac{d}{dt}\int_0^{p_i(t)}V_i(Ms)\,ds=V_i(Mp_i(t))\,\dot p_i(t)$; the derivative of the finite sum $\Phi(p(t))$ is the sum of these derivatives, and the double sum is rearranged by exchanging the finite sums over $i$ and $j$ (plain text for the finite sums).
- [Compactness of the standard simplex](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/is-compact-simplex.md) and [Attainment of a maximum](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): $\Phi$ is bounded above on $\Delta_H$.
- [Monotone families converge to their bounded suprema](../../../../Topology/ordered-topological-spaces/bounded-monotone-families-converge-to-their-supr/monotone-families-converge-to-their-bounded-supr.md): the nondecreasing bounded function $t\mapsto\Phi(p(t))$ converges as $t\to\infty$.
- [Compact if and only if sequentially compact](../../../../Topology/topological-spaces/compact-iff-sequentially-compact.md): every sequence in the compact simplex has a convergent subsequence.
- A finite sum of nonnegative terms is zero only if every term is zero (plain text): applied to $G(q)=\sum_{i,j}q_iT_{ij}(q)(u_j(q)-u_i(q))$.
- [The Heine–Cantor theorem](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md): $G(p)=\sum_{i,j}p_iT_{ij}(p)(u_j(p)-u_i(p))$ is uniformly continuous on the compact simplex.
- [Cumulative payoff maximization characterizes ideal free states](cumulative-payoff-maximization-characterizes-ideal-free-states.md): the ideal free distribution is unique, so every limit point of a path equals $p^*$; and its cumulative payoff $\Phi$ is the function used below.

## Sources

- Global existence and convergence for the continuous destination rates specified above are derived here.
- Definitions: [pairwise comparison protocol](../../../../GameTheory/noncooperative-games/evolutionary-dynamics-and-revision-protocols/ipc-protocol.md), [mean dynamic](../../../../GameTheory/noncooperative-games/evolutionary-dynamics-and-revision-protocols/mean-dynamic.md) and [ideal free distribution](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/ideal-free-distribution/is-ifd.md).
