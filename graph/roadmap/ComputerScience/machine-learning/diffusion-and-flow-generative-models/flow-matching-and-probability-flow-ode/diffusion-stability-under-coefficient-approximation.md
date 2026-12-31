# Stability of a Lipschitz diffusion under convergence of its coefficients

Let $d,\ell\ge1$ and let $W$ be a standard Brownian motion in $\mathbb R^\ell$ on $[0,1]$ relative to a filtration $(\mathcal F_r)_{0\le r\le1}$ containing all null sets, so that each increment $W_{r'}-W_r$ with $r\le r'$ is independent of $\mathcal F_r$. Let $b,\sigma^1,\ldots,\sigma^\ell$ and, for every $n\ge1$, $b_n,\sigma^1_n,\ldots,\sigma^\ell_n$ be measurable maps from $[0,1]\times\mathbb R^d$ to $\mathbb R^d$, each family satisfying both inequalities of (H1) in [Diffusion hypotheses and backward filtration for time reversal](pardoux-diffusion-hypotheses.md) with one constant $K$ that does not depend on $n$. Suppose that for Lebesgue-almost every $r\in[0,1]$, every $x\in\mathbb R^d$ and every $i$,

$$
b_n(r,x)\to b(r,x),\qquad\sigma^i_n(r,x)\to\sigma^i(r,x)\qquad(n\to\infty).
$$

Fix $u\in[0,1]$ and an $\mathcal F_u$-measurable random vector $\xi$ in $\mathbb R^d$, with no moment condition. Let $X$ and $X^n$ be adapted processes on $[u,1]$ with continuous paths such that, almost surely for every $r\in[u,1]$,

$$
X_r=\xi+\int_u^rb(s,X_s)\,ds+\sum_{i=1}^\ell\int_u^r\sigma^i(s,X_s)\,dW^i_s,
$$

and $X^n$ satisfies the same equation with $b_n$ and $\sigma^i_n$ in place of $b$ and $\sigma^i$. Then $\sup_{u\le r\le1}|X^n_r-X_r|\to0$ in probability, where $|\cdot|$ is the Euclidean norm. If moreover $\mathbb E|\xi|^2<\infty$, then

$$
\mathbb E\Big[\sup_{u\le r\le1}|X^n_r-X_r|^2\Big]\to0.
$$

Consequently the laws of the paths $X^n$ in $C([u,1];\mathbb R^d)$ with the uniform norm converge weakly to the law of $X$; in particular $\mathbb E[h(X^n_r)]\to\mathbb E[h(X_r)]$ for every $r\in[u,1]$ and every bounded continuous $h:\mathbb R^d\to\mathbb R$. Taking $u=0$ and $\xi=X_0$ covers a random initial law, and taking $\xi=x$ covers each starting pair $(u,x)$.

## Depends on

- [Diffusion hypotheses and backward filtration for time reversal](pardoux-diffusion-hypotheses.md)
- [Multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Localized Itô integral and integrals up to stopping times](../../../../Probability/stochastic-calculus/it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Convergence in measure in the textbook ε-formulation](../../../../Probability/convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Itô isometry for progressive integrands](../../../../Probability/stochastic-calculus/it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../../../Probability/martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Vanishing perturbations preserve convergence in distribution](../../../../Probability/convergence-of-measures/slutsky-s-theorem-and-the-delta-method/vanishing-perturbations-in-distribution.md)

## Expansion

Stop at the first time $|X|$ reaches $N$ or $|X^n|$ reaches $2N$, bound the stopped difference by Doob's inequality, the Itô isometry and Gronwall's inequality, with the coefficient differences evaluated along $X$ tending to $0$ by dominated convergence, and then let $N\to\infty$.

## Sources

The statement and its proof are derived here.

- Étienne Pardoux, [*Grossissement d’une filtration et retournement du temps d’une diffusion*](https://www.numdam.org/item/SPS_1986__20__48_0.pdf), Séminaire de Probabilités XX (1986), §4, Lemma 4.1, pp. 53–54 (not read; unverified), for the use of a coefficient approximation in the time reversal of a diffusion.
