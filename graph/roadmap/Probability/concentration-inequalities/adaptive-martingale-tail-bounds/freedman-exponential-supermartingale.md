# The exponential supermartingale for Freedman's inequality

Let $(\mathcal F_k)_{k\ge0}$ be a filtration on a probability space and let
$(X_k)_{k\ge0}$ be a real supermartingale for it. Let $b>0$, and suppose that for
every $k\ge1$ the increment $X_k-X_{k-1}$ is square-integrable and satisfies
$X_k-X_{k-1}\le b$ almost surely. Write

$$
W_k=\sum_{i=1}^k\mathbb E[(X_i-X_{i-1})^2\mid\mathcal F_{i-1}]
\qquad (k\ge0)
$$

for the predictable quadratic variation, so that $W_0=0$. For each real $s\ge 0$ put
$c_b(s)=(e^{sb}-1-sb)/b^2$. Then

$$
M_k=\exp\!\bigl(s(X_k-X_0)-c_b(s)W_k\bigr),\qquad k\ge0,
$$

is a nonnegative supermartingale for this filtration, and $M_0=1$. Explicitly, each
$M_k$ is integrable and $\mathcal F_k$-measurable, and
$\mathbb E[M_k\mid\mathcal F_j]\le M_j$ almost surely for $0\le j\le k$.

See [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
for filtrations,
[Supermartingales](../../martingales/martingales-submartingales-and-supermartingales/martingale.md)
for supermartingales,
[Square integrability and the squared norm](../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/square-integrability-and-the-squared-norm.md)
for square integrability,
[Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
for conditional expectations and
[Predictable quadratic variation](../../martingales/doob-s-maximal-inequalities/predictable-quadratic-variation.md)
for $W_k$.

## Remarks

The source's claims beyond the statement above. They are the special case of a martingale with a finite horizon. Let $n\ge 0$ be an integer and $\mathcal F_0\subseteq\cdots\subseteq
\mathcal F_n$ a filtration on a probability space. Let $b>0$. For each $1\le i\le n$, let
$D_i$ be a square-integrable real $\mathcal F_i$-measurable random variable satisfying
$D_i\le b$ and $\mathbb E[D_i\mid\mathcal F_{i-1}]=0$ almost surely. Put

$$
X_k=\sum_{i=1}^k D_i,\qquad
W_k=\sum_{i=1}^k\mathbb E[D_i^2\mid\mathcal F_{i-1}]
\qquad (0\le k\le n).
$$

Then for each real $s\ge0$ the process

$$
M_k=\exp\!\bigl(sX_k-c_b(s)W_k\bigr),\qquad 0\le k\le n,
$$

is a positive supermartingale for this filtration: each $M_k$ is integrable and
$\mathcal F_k$-measurable, and $\mathbb E[M_k\mid\mathcal F_j]\le M_j$ almost surely for
$0\le j\le k\le n$. This is the statement above for $\mathcal F_k=\mathcal F_n$ and $X_k=X_n$
at all $k>n$: the extended sequence is a martingale, and its increments after time $n$ are
zero. The empty sums give $X_0=W_0=0$ and $M_0=1$, including when $n=0$. At $s=0$ the process
is constant at one. These remarks are not part of the formal statement.

## Proof sketch

For $k\ge1$ put $D_k=X_k-X_{k-1}$, $V_k=\mathbb E[D_k^2\mid\mathcal F_{k-1}]$ and
$c=c_b(s)$. Since $e^u\ge1+u$ for all real $u$, one has $c\ge0$, and

$$
M_k=M_{k-1}\,e^{-cV_k}\,e^{sD_k}.
$$

Each $M_k$ is $\mathcal F_k$-measurable, because
$X_0,\dots,X_k$ are and because [conditional expectations are measurable for the conditioning σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/strongly-measurable-cond-exp.md).
The second moment $V_k$ can be unbounded, but it is nonnegative almost surely, so
$e^{-cV_k}\le1$ and $e^{sD_k}\le e^{sb}$ almost surely. By induction $0\le M_k\le e^{ksb}$
almost surely, and $M_k$ is integrable.

The increments of a supermartingale satisfy $\mathbb E[D_k\mid\mathcal F_{k-1}]\le0$ almost
surely. [Bennett's conditional exponential moment bound](conditional-bennett-bound.md) gives

$$
\mathbb E[e^{sD_k}\mid\mathcal F_{k-1}]\le1+cV_k\le e^{cV_k}
$$

almost surely. [Taking out what is known](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md),
namely $M_{k-1}e^{-cV_k}$, gives $\mathbb E[M_k\mid\mathcal F_{k-1}]\le M_{k-1}$ almost surely.
The [tower property](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
extends this inequality to all pairs $0\le j\le k$.

## Sources

The supermartingale property is derived here.
