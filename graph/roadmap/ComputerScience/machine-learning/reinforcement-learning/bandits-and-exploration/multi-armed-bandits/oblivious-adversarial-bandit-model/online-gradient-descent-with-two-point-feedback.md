# Online gradient descent with two-point bandit feedback

Let $d\ge 1$ be an integer and $K\subseteq\mathbb R^d$ a closed
[convex set](../../../../../../Geometry/convex-geometry/convex-set.md). Suppose
$r\mathbb B\subseteq K\subseteq R\mathbb B$, where $\mathbb B$ is the closed Euclidean unit ball
and $0 < r\le R$. Fix a query radius $0 < \delta\le r$, a learning rate $\eta>0$ and a sequence
of loss functions $\ell_t:\mathbb R^d\to\mathbb R$ indexed by $t=0,1,\ldots$.
Write $K_\delta=(1-\delta/r)K$ and let $P$ be the
[nearest-point projection](../../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md)
onto $K_\delta$.

Use the product measure $\mathbb P$ under which all directions $S_t$ and coins $B_t$ are
independent. Each $S_t$ has the [uniform law on the unit sphere](../../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md),
and each coin gives heads or tails with probability $1/2$ each. Starting at $x_0=0$, evaluate
$\ell_t$ at $X_t^\pm=x_t\pm\delta S_t$. Play $Y_t=X_t^+$ on heads and $Y_t=X_t^-$ on tails.
Use both observations in the update

$$
\widetilde g_t=\frac{d}{2\delta}\big(\ell_t(X_t^+)-\ell_t(X_t^-)\big)S_t,
\qquad x_{t+1}=P(x_t-\eta\widetilde g_t).
$$

Let $Y$ map the sequence of direction–coin pairs to the sequence $(Y_t)_{t\ge 0}$.
The procedure assigns a measure $M$ to the sequence space $(\mathbb R^d)^{\mathbb N}$ with its
product Borel $\sigma$-algebra. Let $y_*$ denote an unspecified fixed sequence in this space.
For each measurable set $A$, use the convention

$$
M(A)=\begin{cases}
\mathbb P(Y^{-1}(A)) & \text{if }Y\text{ is }\mathbb P\text{-almost everywhere measurable},\\
\mathbf 1_{\{y_*\in A\}} & \text{otherwise}.
\end{cases}
$$

The first case means that $Y$ agrees with a measurable map outside a $\mathbb P$-null set;
then $M$ is the [law of the played sequence](../../../../../../Probability/foundations/probability-measures/probability-measure-map.md).
The second case assigns a point mass by convention, not as a claim about the plays.

See [Gradient of a ball average as a sphere average](gradient-of-a-ball-average-as-a-sphere-average.md)
for the related gradient formula for continuously differentiable losses.

## Remarks

In one-based notation, round $t$ here is round $t+1$.
Here $K_\delta$ is nonempty, closed and convex and lies in $K$; when $\delta=r$ it is $\{0\}$.
If every loss is Borel measurable, the play map is measurable. The vector $\widetilde g_t$ serves
as a gradient estimate; the update does not require the loss to have a gradient. These observations
are not part of the definition.

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; arXiv:1204.5721v2, Section 6.1, OSGD and the two-point estimate (6.1), p. 90, and Theorem 6.1, p. 93 (shrunken set). The conventions here are to start at round zero, select the played point by a fair coin and take $\delta\le r$.
