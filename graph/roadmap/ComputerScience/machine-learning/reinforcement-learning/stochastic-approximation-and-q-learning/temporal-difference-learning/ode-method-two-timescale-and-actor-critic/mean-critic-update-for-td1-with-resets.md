# Mean critic update of TD(1) with resets for average costs

Fix a policy $\mu$ in the setting of the page on the [gradient of the average cost](average-cost-policy-gradient.md), with $\bar\alpha$, $\eta$, $Q$ and $\psi$ for this policy, and let $Y_k=(X_k,U_k)$, $k\in\mathbb Z$, be the stationary chain of states and actions. Fix a state $x^\ast$ and features $\phi(x,u)\in\mathbb R^m$. Let $T_k$ be the last time $l\le k$ with $X_l=x^\ast$, and put

$$
Z_k=\sum_{l=T_k}^k\phi(Y_l),\qquad
d_k(r)=c(Y_k)-\bar\alpha+r^{\mathsf T}\phi(Y_{k+1})-r^{\mathsf T}\phi(Y_k)\qquad(r\in\mathbb R^m).
$$

For a function $f$ on $\mathcal X\times\mathcal U$ write $f(x^\ast)=\sum_u\mu(u\mid x^\ast)f(x^\ast,u)$ and $\eta f=\sum\eta f$.

1. $\mathbb E[d_k(r)Z_k]=\eta\bigl(\phi\,(f_r-f_r(x^\ast))\bigr)$ with $f_r=Q-r^{\mathsf T}\phi$.
2. If this is $0$ for $r=\bar r$ and the components of $\psi$ are in the span of those of $\phi$, then $\nabla\bar\alpha=\sum_{x,u}\eta\,(\bar r^{\mathsf T}\phi)\,\psi$, without any bias.
3. The linear part of the affine function in assertion 1 is $-G$ with, for $q=r^{\mathsf T}\phi$,

$$
r^{\mathsf T}Gr=\eta\bigl((q-\eta q)^2\bigr)+(\eta q)\bigl(\eta q-q(x^\ast)\bigr).
$$

If $\eta\phi=0$, then this is $\|q\|^2$ in $L^2(\eta)$. In general it can be negative, even if the components of $\phi-\eta\phi$ are linearly independent: this happens for two states $x^\ast,y$ with all transition probabilities equal to $\frac12$, one action, and $m=1$, $\phi(x^\ast)=3$, $\phi(y)=1$, where $r^{\mathsf T}Gr=-r^2$.

In the last example the mean update $r\mapsto r+\gamma\,\mathbb E[d_k(r)Z_k]$ moves away from its fixed point for every $\gamma>0$. So a proof that the critic converges has to use a further property of the features, such as $\eta\phi=0$.

## Depends on

- [Gradient of the average cost of a finite Markov decision problem](average-cost-policy-gradient.md)
- [Unique stationary distribution of a stochastic matrix with a state reachable from all](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-unique-stationary-of-reachable.md)

## Proof depends on

- [Regeneration formula for the stationary mean of a reset trace](regeneration-formula-for-the-stationary-mean-of-a-reset-trace.md): with $a=\phi$ and $b(y,y')=c(y)-\bar\alpha+r^{\mathsf T}\phi(y')-r^{\mathsf T}\phi(y)$, $\mathbb E[d_k(r)Z_k]=\mathbb E[\phi(Y_0)\sum_{j<\sigma}d_j(r)]$, with $\sigma$ the first time $i\ge1$ with $X_i=x^\ast$.
- [Geometric tail and finite mean of the absorption time](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/geometric-tail-of-the-absorption-time.md): $\sigma$ is integrable under every start, so $|M_{\sigma\wedge n}|\le C(1+\sigma)$ below is integrable.
- [Optional stopping for martingales at a bounded stopping time](../../../../../../Probability/martingales/optional-stopping-theorem/expected-stopped-value-eq-zero.md): for the chain started at $y$, with history $\mathcal F_n=\sigma(Y_0,\ldots,Y_n)$ and joint transition kernel $\Pr(Y_{n+1}=(y',u')\mid\mathcal F_n)=p(y'\mid X_n,U_n)\,\mu(u'\mid y')$, $M_n=Q(Y_n)+\sum_{j<n}(c(Y_j)-\bar\alpha)$ is a martingale: $\mathbb E[Q(Y_{n+1})\mid\mathcal F_n]=\sum_{y'}p(y'\mid X_n,U_n)\sum_{u'}\mu(u'\mid y')Q(y',u')=\sum_{y'}p(y'\mid X_n,U_n)V(y')=Q(Y_n)-c(Y_n)+\bar\alpha$, using the Poisson equation for $V$. Here $\sigma$ is a stopping time for $(\mathcal F_n)$, since $\{\sigma\le j\}=\bigcup_{i=1}^{j}\{X_i=x^\ast\}\in\mathcal F_j$, so $\sigma\wedge n$ is a stopping time bounded by $n$ (Mathlib, `MeasureTheory.IsStoppingTime.min_const`), and $M$ is stopped at $\sigma\wedge n$.
- [Dominated convergence theorem along a countably generated filter](../../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): letting $n\to\infty$ in $\mathbb E M_{\sigma\wedge n}=Q(y)$, so $\mathbb E_y\sum_{j<\sigma}(c(Y_j)-\bar\alpha)=Q(y)-\mathbb E_yQ(Y_\sigma)$.
- The action at $\sigma$: the event $\{\sigma=j\}$ is determined by $X_1,\ldots,X_j$, before $U_j$ is sampled, and on it $X_j=x^\ast$; by the joint kernel, $\mathbb E_y[g(Y_\sigma)\mathbf 1[\sigma=j]]=\Pr_y(\sigma=j)\,g(x^\ast)$ with $g(x^\ast)=\sum_u\mu(u\mid x^\ast)g(x^\ast,u)$, and summing over $j$, as $\sigma$ is finite almost surely, gives $\mathbb E_yg(Y_\sigma)=g(x^\ast)$ (plain text).
- [Telescoping along a path](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/canonical-paths-and-multicommodity-flow/sum-path-edges-sub.md): $\sum_{j<\sigma}(r^{\mathsf T}\phi(Y_{j+1})-r^{\mathsf T}\phi(Y_j))=r^{\mathsf T}\phi(Y_\sigma)-r^{\mathsf T}\phi(Y_0)$ on the finite path $Y_0,\ldots,Y_\sigma$.
- [Law of total expectation](../../../../../../Probability/moments/law-of-total-expectation-for-a-finite-partition/integral-eq-sum-measure-real-mul-integra-2.md): conditioning on the finitely many values of $Y_0$, $\mathbb E[\phi(Y_0)S]=\sum_y\eta(y)\phi(y)\mathbb E_yS$, where under $\Pr(\cdot\mid Y_0=y)$ the forward chain is the chain started at $y$.
- [Poisson equation for a stochastic matrix with a unique stationary distribution](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/exists-sub-mul-vec-eq.md): existence of $V$, through the gradient page.
- [Compatible approximation of the gradient of the average cost](compatible-approximation-for-the-average-cost-gradient.md): applied with $q=\bar r^{\mathsf T}\phi$ and $k=f_{\bar r}(x^\ast)$, since each component of $\psi$ is a combination of those of $\phi$ and $\eta(\phi(f_{\bar r}-f_{\bar r}(x^\ast)))=0$. By linearity of the finite sum over $(x,u)$, writing $\psi^i=\sum_lc_{il}\phi^l$, $\sum\eta(Q-q-k)\psi^i=\sum_lc_{il}\,\eta(\phi^l(f_{\bar r}-f_{\bar r}(x^\ast)))=0$.
- The variance expansion in assertion 3: as $\eta$ is a probability on $\mathcal X\times\mathcal U$, expanding the square and using linearity of the finite sum gives $\eta(q^2)=\eta((q-\eta q)^2)+(\eta q)^2$ (plain text).

## Expansion

- Formalize the three assertions.

## Sources

- V. R. Konda and J. N. Tsitsiklis, *On actor-critic algorithms*, SIAM Journal on Control and Optimization 42(4), 1143–1166, 2003, updates (3.1)–(3.2) (not read; unverified), for the critic.
- The statement in this form and its proof are derived here.
