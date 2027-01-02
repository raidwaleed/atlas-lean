# A finite-action strategy tracking a nonanticipative payoff guide

Let $A,B$ be nonempty finite action sets and $g:A\times B\to\mathbb R^k$ a payoff with
Euclidean norm at most $K\ge 0$. Extend $g$ to pairs of probability distributions by
averaging under their product. For the [repeated game](weak-approachability.md) of
$n\ge 1$ stages, both players observe the past action pairs. Conditional on that history,
the current actions are independent draws from the distributions chosen by their strategies.
Write $\bar g_n=n^{-1}\sum_{m=1}^n g(a_m,b_m)$ for the realized average.

In the [differential game of cumulated payoffs](value-of-the-cumulated-payoff-differential-game.md),
controls $x,y$ are measurable functions on $[0,1]$ with values in the probability simplices
on $A,B$, respectively. The guide state is

$$
G(t)=\int_0^t g(x(s),y(s))\,ds.
$$

Fix either player and a nonanticipative strategy for that player. It maps the other
player's control to the chosen player's control. If two inputs agree almost everywhere
on $[0,t]$, so do their images, for every $t\in[0,1]$. No positive delay is required.

For every $n\ge 1$, the chosen player has a repeated-game strategy and a rule for
constructing the other control of the guide such that, against every opposing strategy,

$$
\mathbb E\bigl[\lVert\bar g_n-G(1)\rVert^2\bigr] \le \frac{4K^2}{n}.
$$

On each interval $((m-1)/n,m/n]$, the rule assigns a constant mixed action using only
the action pairs realized before stage $m$. The fixed nonanticipative strategy supplies
the response to this control. Neither the rule nor the repeated-game strategy observes
the opponent's distributions. The control supplied to the guide need not match the
opponent's play.

## Remarks

The source's claims beyond the statement above. A different comparison uses a repeated
game in which both players choose and observe mixed actions and receive their bilinear
payoff. For an integer $N\ge 1$, the average-payoff comparison with delay $1/N$ uses a
piecewise constant strategy for player 1 and represents player 2's choices on equal time
intervals. Starting at a suitable state at a positive time, the terminal discrepancy is
at most $2N\kappa/n$ for $n\ge N$, where $\kappa$ bounds the norms of the payoffs and
the initial state. In that variant, for a nonempty closed target the limiting value as
the starting time tends to zero gives weak approach by player 1 when it vanishes and
weak exclusion by player 2 when it is positive.

The delayed-control bound is not a bound on realized draws. In the realized-action game
the expected norm of the difference between
$\bar g_n$ and the average of the stage payoffs' conditional means given the past is
$O(K/\sqrt n)$. That average need not equal $G(1)$.

## Depends on

- [Weak approachability](weak-approachability.md), for the finite game and its law of play
- [Value of the differential game of cumulated payoffs](value-of-the-cumulated-payoff-differential-game.md), for controls and nonanticipative strategies

## Proof depends on

- [Von Neumann's minimax theorem](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-minimax.md)
- [Saddle point of a matrix game](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-exists-is-saddle-point-on.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)

## Sources

- The tracking estimate for a fixed nonanticipative strategy is derived here.

- V. Perchet, *Approachability, regret and calibration: implications and equivalences*, Journal of Dynamics and Games 1(2) (2014), 181–254. In arXiv:1301.2663v1 (2013), proof sketch of Theorem 1.9, p. 28 (not read; unverified), for discretization, and p. 29 (not read; unverified), for the Hoeffding–Azuma comparison with conditional means. <https://arxiv.org/abs/1301.2663v1>

- V. Perchet and M. Quincampoix, *A differential game on Wasserstein space. Application to weak approachability with partial monitoring*, Journal of Dynamics and Games 6(1) (2019), 65–85. In arXiv:1811.04575v1 (2018), §1.1, p. 2, footnote 1 (not read; unverified), for the observed-action variant, and Definition 6, p. 8 (not read; unverified), Lemma 8, p. 9 (not read; unverified), and Lemma 10, p. 10 (not read; unverified), for the delayed-control comparison. Theorem 11 with its proof, pp. 10–11 (not read; unverified), concerns the transfer in that variant. <https://arxiv.org/abs/1811.04575v1>
