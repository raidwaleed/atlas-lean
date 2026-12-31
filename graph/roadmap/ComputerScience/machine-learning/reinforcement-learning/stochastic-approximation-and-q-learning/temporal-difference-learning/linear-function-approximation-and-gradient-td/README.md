# Temporal-difference learning with linear function approximation

## On-policy prediction

A fixed policy gives a transition matrix $P$ on a finite nonempty state space, which
we may number $0,\ldots,m$. The reward for moving from $i$ to $j$ is $g(i,j)$ and
the discount is $0\le\gamma<1$. A feature vector $\phi(i)$ represents state $i$;
the prediction for a parameter vector $r$ is $\phi(i)^\top r$. The trace parameter
$0\le\lambda\le1$ weights earlier features by powers of $\gamma\lambda$.

The first five results identify the projected fixed point and bound its error
in the stationary norm. The next four explain why the sampled updates converge
to that point along a single trajectory, even when the chain starts out of
stationarity.

- [A transition matrix is nonexpansive in the stationary norm](stationary-norm-nonexpansiveness.md)
- [The λ-return operator and its resolvent](lambda-return-resolvent.md)
- [The λ-return is a contraction in the stationary norm](lambda-return-contraction-in-the-stationary-norm.md)
- [Contraction of the projected λ-return](projected-lambda-return-contraction.md)
- [Approximation error at the projected TD(λ) fixed point](projected-td-error-bound.md)
- [Markov trace moments, part 1: forgetting the past and the limiting mean](forgetting-the-past-in-a-finite-markov-trace-observation.md)
- [Markov trace moments, part 2: a square-sum estimate for weighted fluctuations](a-square-sum-estimate-for-weighted-trace-fluctuations.md)
- [Block sums of centred trace products tend to zero almost surely](block-sums-of-centred-trace-products-vanish.md)
- [One block of a perturbed affine recursion with a negative definite mean](one-block-of-a-perturbed-affine-recursion.md)
- [Linear stochastic approximation with Markov eligibility traces](linear-stochastic-approximation-with-traces.md)
- [Weighted normal equations for the projection onto the feature space](weighted-normal-equations-for-the-feature-projection.md)
- [Quadratic form of the linear part of the λ-return](quadratic-form-of-the-linear-part-of-the-lambda-return.md)
- [Mean update and negative definiteness for linear TD(λ)](linear-td-mean-update.md)
- [Almost sure convergence of linear TD(λ)](linear-td-almost-sure-convergence.md)

## Countably infinite state spaces

The stationary norm and the discounted value also make sense on a countably infinite state space
when $0<\gamma<1$, the stationary law $\pi$ is positive at every state and the transition costs have a
finite second moment under it.

- [A Markov transition on a countable state space is nonexpansive in the stationary norm](stationary-norm-nonexpansiveness-on-a-countable-state-space.md)
- [Series for the expected discounted transition cost on a countable state space](discounted-cost-series-on-a-countable-state-space.md)

Under the hypotheses of the countable-state discounted-cost series, with its $\bar g$, $J^*$ and norm
$\|\cdot\|_D$, work in the space $L^2(\pi)$ of all $J:S\to\mathbb R$ with $\|J\|_D<\infty$ and put
$TJ=\bar g+\gamma PJ$. With powers denoting iteration and $P^0$ the identity,

$$
T^{m+1}J=\sum_{k=0}^{m}\gamma^kP^k\bar g+\gamma^{m+1}P^{m+1}J
$$

is the expected discounted cost of the first $m+1$ transitions followed by the terminal estimate $J$.
For $0\le\lambda<1$ the λ-return averages these predictions (with $0^0=1$, so that $T_0=T$). At
$\lambda=1$ it is the full discounted cost, with no terminal estimate:

$$
T_\lambda J=(1-\lambda)\sum_{m\ge0}\lambda^mT^{m+1}J\quad(0\le\lambda<1),\qquad T_1J=J^*.
$$

For every $0\le\lambda\le1$ this is a self-map of $L^2(\pi)$ with unique fixed point $J^*$, and for all
$J,H\in L^2(\pi)$

$$
\|T_\lambda J-T_\lambda H\|_D\le\frac{\gamma(1-\lambda)}{1-\gamma\lambda}\,\|J-H\|_D\le\gamma\,\|J-H\|_D.
$$

At $\lambda=1$ the first factor is zero, and the constant value $J^*$ lies in $L^2(\pi)$. For
$\lambda<1$ the nonexpansiveness of $P$ gives
$\|T^{m+1}J\|_D\le\|\bar g\|_D/(1-\gamma)+\gamma^{m+1}\|J\|_D$. Since $\pi(i)>0$, every $F$ in
$L^2(\pi)$ satisfies $|F(i)|\le\|F\|_D/\sqrt{\pi(i)}$, so the series for $T_\lambda J$ converges
absolutely at each state. By [Fatou's lemma](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md),
applied to its squared partial sums with the weights $\pi(i)$, the norm bounds on the terms pass to
the sum. The same argument for the difference of two returns uses
$\|T^{m+1}J-T^{m+1}H\|_D\le\gamma^{m+1}\|J-H\|_D$ and gives the factor

$$
(1-\lambda)\sum_{m\ge0}\lambda^m\gamma^{m+1}=\frac{\gamma(1-\lambda)}{1-\gamma\lambda}\le\gamma.
$$

The series for $J^*$ gives $TJ^*=J^*$, hence $T_\lambda J^*=J^*$, and the contraction leaves no other
fixed point. With $H=J^*$ the bound also shows that $T_\lambda J\to J^*$ in norm as
$\lambda\uparrow1$. Tsitsiklis and Van Roy (1997, §III-B) discuss the endpoint $\lambda=1$ as a limit
from below.

Let the columns of $\Phi$ be finitely many linearly independent features in $L^2(\pi)$, so that $\Phi r$
is their linear combination with coefficients $r$. With $D=\operatorname{diag}(\pi)$, the orthogonal
projection onto their span is

$$
\Pi=\Phi(\Phi^\top D\Phi)^{-1}\Phi^\top D.
$$

This projection is [nonexpansive](../../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/lipschitz-with-convex-projection.md)
and $L^2(\pi)$ is [complete](../../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md).
So $\Pi T_\lambda$ has the same contraction bound and, by Banach's theorem
([existence](../../../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md),
[uniqueness](../../../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)),
a unique fixed point $\Phi r^*$, with unique coordinates $r^*$. Since $\Pi T_\lambda J^*=\Pi J^*$, the
[distance to a fixed point from one displacement](../../../../../../Analysis/fixed-point-theory/banach-contraction-principle/distance-to-a-fixed-point-from-one-displacement.md)
gives

$$
\|\Phi r^*-J^*\|_D\le\frac{1-\lambda\gamma}{1-\gamma}\,\|\Pi J^*-J^*\|_D.
$$

At $\lambda=1$ the fixed point is $\Pi J^*$.

## Other sampling and finite-time bounds

Changing the initial distribution is not the same as repeatedly sampling current
states from a different distribution. The latter can cause divergence even with
the same conditional law for the next state.
Tsitsiklis and Van Roy (1997, §IX) compare sampling along one trajectory with a variant of TD(0)
that samples starting states independently. Their divergence result for the latter, Theorem 3,
concerns the norm of the mean parameter, not almost sure divergence.

- [Baird's counterexample: divergence of off-policy TD with linear features](baird-counterexample-off-policy-divergence.md)
- [Convergence of gradient temporal-difference methods (GTD2 and TDC)](convergence-of-gradient-temporal-difference-methods.md)
- [Bellman residual identity for the mean linear TD update](linear-td-mean-update-bellman-residual.md)
- [Feature norm equivalence for linear TD](linear-td-feature-norm-equivalence.md)
- [The mean direction of linear TD(0) is a pseudo-gradient](td-mean-direction-is-a-pseudo-gradient.md)
- [One-step recursion for linear TD(0) with independent observations](one-step-recursion-for-linear-td-with-independent-observations.md)
- [Finite-time bounds for linear TD(0) with independent observations](finite-time-bounds-for-linear-td-with-independent-observations.md)
- [Bias of projected linear TD(0) along a Markov trajectory](bias-of-projected-td-along-a-markov-trajectory.md)
- [One-step recursion for the squared distance of projected TD(0)](one-step-recursion-for-projected-td.md)
- [Finite-time bounds for projected linear TD(0) on a Markov trajectory](finite-time-bounds-for-projected-td-on-a-markov-trajectory.md)

## Sources

- J. N. Tsitsiklis and B. Van Roy, [*An Analysis of Temporal-Difference Learning with Function Approximation*](https://www.mit.edu/~jnt/Papers/J063-97-bvr-td.pdf), IEEE Transactions on Automatic Control 42(5), 674-690 (1997). <https://doi.org/10.1109/9.580874>
    - Return operator and projection: §II, pp. 675-676 (chain and cost), §III-A and B, p. 677 (norm, projection in equation (1), return operator and endpoint), Assumptions 1 and 2, p. 679 (chain, costs and features), and §V: pp. 680-681 (notation before Lemma 2 and matrix form in Lemma 3), Lemmas 3 and 4, p. 681 (self-map and contraction estimate), Lemma 5, p. 681 (fixed point and uniqueness), and Lemmas 4 and 6 with the paragraph before Lemma 6, pp. 681-682 (contraction constant, projected fixed point, error and endpoint).
    - Convergence along one trajectory: §II, pp. 675-676 (recursion), §III-A and B, p. 677 (projection and operator), §IV, Assumptions 1-4 and Theorem 1, parts 2 and 3, p. 679 (convergence and limit), §V, pp. 682-683 (stationary trace, mean update and stochastic approximation), and §§VI and VII, pp. 683-685 (proof and finite-state case). Theorem 2, p. 683, is the stochastic approximation result for affine updates driven by a Markov process, with its moment and mixing hypotheses. The paper states this result without proof, as a special case of a theorem from its reference [19]. For the hypotheses on the chain augmented by the trace, see §§VI and VII.
    - Independent sampling: §IX, Theorem 3, pp. 686-687.
