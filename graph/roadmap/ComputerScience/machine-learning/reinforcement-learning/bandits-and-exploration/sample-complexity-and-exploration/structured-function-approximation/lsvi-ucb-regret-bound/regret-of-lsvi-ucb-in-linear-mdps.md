# Regret of LSVI-UCB in linear MDPs

In a linear MDP with known features and integrated normalization, LSVI-UCB with $\lambda = 1$ and $\beta = c\,dH\sqrt{\iota}$ has regret $O(\sqrt{d^3H^3T\iota^2})$ over $T=KH$ steps with probability $1-p$, where $\iota=\log(2dT/p)$; the bound does not depend on the numbers of states or actions, and the algorithm runs in polynomial time.

**Setting.** $(\mathcal{S},\mathcal{A},H,\mathbb{P},r)$ is a [linear MDP](../linear-mdp.md) of dimension $d\ge1$ and horizon $H\ge1$, with known measurable feature map $\phi$, a finite nonempty action set, deterministic rewards in $[0,1]$, and stage-dependent kernels $\mathbb{P}_h$. Its normalization is

$$
\lVert\phi(x,a)\rVert_2\le 1,
\qquad
\max\{\lVert\mu_h(\mathcal{S})\rVert_2,\lVert\theta_h\rVert_2\}\le\sqrt d,
$$

together with the integrated condition $\lVert\int g\,d\mu_h\rVert_2\le\sqrt d$ for every measurable $g:\mathcal{S}\to[0,1]$. For $K\ge1$, in episode $k=1,\dots,K$, an adversary chooses $x^k_1$ and the learner plays a measurable policy $\pi_k$ for $H$ steps. The regret is

$$
\operatorname{Regret}(K)=\sum_{k=1}^K\big[V^\star_1(x^k_1)-V^{\pi_k}_1(x^k_1)\big],
\qquad T=KH.
$$

**Theorem.** There is an absolute constant $c>0$ such that, for every $p\in(0,1)$, [LSVI-UCB](../lsvi-ucb.md) run with

$$
\lambda=1,
\qquad
\beta=c\,dH\sqrt\iota,
\qquad
\iota=\log(2dT/p),
$$

satisfies, with probability at least $1-p$,

$$
\operatorname{Regret}(K)=O\big(\sqrt{d^3H^3T\iota^2}\big),
$$

where $O(\cdot)$ hides only absolute constants.

The theorem is printed by Jin et al. under the total-mass normalization alone. Its proof bounds true action-value weights through Lemma B.1, whose proof uses integrated normalization, as Agarwal et al. record; the statement here therefore includes that condition. Agarwal et al. invoke the LSVI-UCB guarantee under this normalization for low-rank MDPs with known embeddings.

**Computation.** The algorithm uses $O(d^2H+dAT)$ space and $O(d^2AKT)$ time, where $A=|\mathcal{A}|$.

**Scope.** The features are known and fixed; the algorithm learns no representation. The source's lower bound is $\Omega(\sqrt{dH^2T})$, obtained from the tabular case with nonstationary transitions and $d=|\mathcal{S}||\mathcal{A}|$, so it does not show the dependence on $d$ and $H$ above to be optimal.

## Depends on

- [Linear MDP](../linear-mdp.md)
- [LSVI-UCB](../lsvi-ucb.md)
- [Running time and memory of LSVI-UCB](../../run-t-spec.md)

## Proof depends on

- [Ridge estimates and optimistic values in the sweep of LSVI-UCB](../../sweep-spec.md)
- [Covering number of the LSVI-UCB value class](../covering-number-of-the-lsvi-ucb-value-class.md)
- [LSVI-UCB ridge-regression error decomposition](lsvi-ucb-ridge-regression-error-decomposition.md)
- [Optimism of LSVI-UCB on the good event](optimism-of-lsvi-ucb-on-the-good-event.md)
- [Uniform self-normalized bound over a value-function class](../uniform-self-normalized-bound-over-a-value-class.md)
- [Elliptical potential lemma](../../../multi-armed-bandits/linear-bandits/elliptical-potential-lemma.md)
- [Azuma's inequality](../../../../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)

## Expansion

The uniform self-normalized bound and the value-class cover can be applied to the data-dependent targets only after establishing the absolute estimate $|V^k_{h+1}(x)|\le H$. The algorithm's upper cap gives $V^k_{h+1}(x)\le H$ but does not supply the lower bound. No cited page or settling source here provides that missing step. A complete expansion must add a settling source or checked proof before deriving the common event of Lemma B.3 from the listed prerequisites.

On the common event $\mathcal{E}$ of Lemma B.3 the joint induction gives optimism: start at zero at $H+1$ and propagate $0\le V^k_h\le H$ together with optimism, through the ridge-error decomposition. An unconditional bound for establishing $\mathcal{E}$ or applying concentration separately needs justification. For the algorithm's estimates, put $V^k_h(x)=\max_{a\in\mathcal{A}}Q^k_h(x,a)$ and $\phi^k_h=\phi(x^k_h,a^k_h)$, and write $\Lambda^k_h$ for its Gram matrix. Also write $\mathbb{P}_hf(x,a)=\int f(x')\,\mathbb{P}_h(dx'\mid x,a)$ and, along episode $k$, put

$$
\delta^k_h=V^k_h(x^k_h)-V^{\pi_k}_h(x^k_h),
\qquad
\zeta^k_{h+1}=\mathbb{P}_h\big(V^k_{h+1}-V^{\pi_k}_{h+1}\big)(x^k_h,a^k_h)-\delta^k_{h+1}.
$$

Lemma B.6 then yields

$$
\delta^k_h\le\delta^k_{h+1}+\zeta^k_{h+1}
  +2\beta\lVert\phi^k_h\rVert_{(\Lambda^k_h)^{-1}}.
$$

On $\mathcal{E}$ the value differences are in $[0,H]$, so their centred increments $\zeta^k_h$ are bounded by $2H$; use a separate unconditional bound or a stopped argument for Azuma–Hoeffding, which then bounds their sum by $O(H\sqrt{T\iota})$. Cauchy–Schwarz and the elliptical potential lemma (applicable because $\lVert\phi\rVert_2\le1$ and $\lambda=1$ make each term at most $1$) give

$$
\beta\sum_{h=1}^H\sqrt{K\sum_{k=1}^K
  \lVert\phi^k_h\rVert^2_{(\Lambda^k_h)^{-1}}}
\le\beta H\sqrt{2dK\iota}.
$$

With $\beta=c\,dH\sqrt\iota$ and $T=KH$, these terms have order $\sqrt{d^3H^3T\iota^2}$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", *Proceedings of the 33rd Conference on Learning Theory*, PMLR 125, 2020; journal version *Mathematics of Operations Research* 48(3):1496–1521, 2023, doi:10.1287/moor.2022.1309. [Publisher version](https://proceedings.mlr.press/v125/jin20a.html). Numbering follows [arXiv:1907.05388v2](https://arxiv.org/abs/1907.05388v2): Section 2, Theorem 3.1 and the remarks after it, Section 5, Lemmas B.1–B.6, and the proof of Theorem 3.1.
- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", *Advances in Neural Information Processing Systems* 33, 2020. [arXiv:2006.10814v2](https://arxiv.org/abs/2006.10814v2): Definition 1 and its footnote on integrated normalization, and Lemma 15 and its proof.
