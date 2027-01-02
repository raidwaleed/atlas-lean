# One-step-back bound for expectations in a low-rank MDP

Let $M$ be a [low-rank MDP](low-rank-mdp.md) of dimension $d\ge1$ and horizon $H$ with state space $\mathcal X$, a finite set $\mathcal A$ of $K$ actions, all of whose subsets are measurable, and transition kernels $T_0,\dots,T_{H-1}$. Let $1\le h\le H-1$, and let $f\colon\mathcal X\times\mathcal A\to[0,1]$ be measurable.

**Measurable feature.** Let $\phi^\star_{h-1},\mu^\star_{h-1}$ be embeddings of $T_{h-1}$ as in the definition of a low-rank MDP for which $\phi^\star_{h-1}\colon\mathcal X\times\mathcal A\to\mathbb R^d$ is measurable. Such a choice exists: if $\phi,\mu$ are any embeddings of $T_{h-1}$ and $P$ is the orthogonal projection of $\mathbb R^d$ onto the span of the vectors $\mu(B)$, for $B\subseteq\mathcal X$ measurable, then $P\phi$ is measurable, and $P\phi,\mu$ are embeddings of $T_{h-1}$ as well. The same measurable $\phi^\star_{h-1}$ is used everywhere below.

**Policies.** A policy may be randomized and depend on the history: at step $t$ it draws $a_t$ from a probability distribution on $\mathcal A$ that is a measurable function of $(x_0,a_0,\dots,x_{t-1},a_{t-1},x_t)$. A mixture of finitely many policies draws one of them at the start, with fixed probabilities, and follows it. Let $\pi$ be a policy, let $\rho$ be a policy or such a mixture, and let $x_0$ have a fixed law. Write $\mathbb E_\pi$ and $\mathbb E_\rho$ for the expectations over the trajectories of $\pi$ and of $\rho$ in $M$. Let $\lambda>0$ and

$$
\Sigma=\lambda I+\mathbb E_\rho\bigl[\phi^\star_{h-1}(x_{h-1},a_{h-1})\,\phi^\star_{h-1}(x_{h-1},a_{h-1})^{\mathsf T}\bigr].
$$

Then

$$
\mathbb E_\pi\bigl[f(x_h,a_h)\bigr]\le\mathbb E_\pi\Bigl[\bigl\lVert\phi^\star_{h-1}(x_{h-1},a_{h-1})\bigr\rVert_{\Sigma^{-1}}\Bigr]\cdot\sqrt{\,\mathbb E_\rho\Bigl[\sum_{a\in\mathcal A}f(x_h,a)^2\Bigr]+\lambda d\,},
$$

where $\lVert v\rVert_{\Sigma^{-1}}=\sqrt{v^{\mathsf T}\Sigma^{-1}v}$.

The sum over the actions is $K$ times the expectation for a uniformly random action at step $h$ after following $\rho$. So a function that is small on average for such data is small for every policy $\pi$ whose features at step $h-1$ are covered by $\Sigma$.

## Depends on

- [Low-rank MDP](low-rank-mdp.md)

## Proof depends on

- [Existence of regular conditional distributions (kernel form)](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md), for the conditional law of $a_h$ given $x_h$ under $\pi$
- [Jensen's inequality](../../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), for the inner product $u^{\mathsf T}\Sigma v$

## Expansion

The proof is short and needs no further pages. The law of $a_h$ given $x_h$ under $\pi$ turns the left side into $\mathbb E_\pi[g(x_h)]$ for one function $g$ of the state. The conditional expectation of $g(x_h)$ given the trajectory up to step $h-1$ is the inner product of $\phi^\star_{h-1}(x_{h-1},a_{h-1})$ with one vector $\theta$ of length at most $\sqrt d$. The Cauchy–Schwarz inequality for the inner product of $\Sigma$ bounds it, and Jensen's inequality bounds $\theta^{\mathsf T}\Sigma\theta$. The bound is derived here and has no formal proof yet.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020), numbers from arXiv:2006.10814v2, <https://arxiv.org/abs/2006.10814v2>, Appendix B, Lemma 6 and its proof, for the use of such a step in the simulation lemma. The form given here and its proof are derived here.
