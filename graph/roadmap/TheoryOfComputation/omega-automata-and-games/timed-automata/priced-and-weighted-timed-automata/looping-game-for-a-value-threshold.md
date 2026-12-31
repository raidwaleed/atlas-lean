# The looping game for a value threshold

Let $\mathcal{G}$ be a [weighted timed game](weighted-timed-games.md) whose only target location is $\ell_t$ and whose final weights are all $0$, let $\ell_0$ be a location and let $\alpha$ be a non-negative integer. The *looping game* $\mathcal G'$ has the clocks, the other locations, their owners and weights, and the edges of $\mathcal G$, and moreover:

- $\ell_t$ is a location of Min with location weight $0$ that is not a target;
- an edge $\ell_t\to\ell_0$ with no guard resets every clock and has edge weight $-\alpha$;
- a new target location $\ell'_t$ of Min with location weight $0$ and final weight $0$ is added, with an edge $\ell_t\to\ell'_t$ of edge weight $0$ with no guard and no reset.

Then $\mathcal G'$ is a weighted timed game satisfying the standing hypotheses of the definition. A play of $\mathcal G'$ from $(\ell_0,\mathbf 0)$ is a sequence of *segments*, each a play of $\mathcal G$ from $(\ell_0,\mathbf 0)$ up to its arrival in $\ell_t$, separated by a delay at $\ell_t$ and the reset edge; it reaches the target $\ell'_t$ exactly when it leaves $\ell_t$ by the edge to $\ell'_t$, and only for such a play, which has finitely many segments, is its weight the sum of the weights of its segments minus $\alpha$ times the number of reset edges taken. A play that does not reach $\ell'_t$, because its last segment never reaches $\ell_t$ or because it takes infinitely many reset edges, has weight $+\infty$.

## Depends on

- [Weighted timed games](weighted-timed-games.md)

## Proof depends on

- [Weighted timed games](weighted-timed-games.md): the standing hypotheses (no deadlock outside the targets, no edge leaving a target, non-diagonal integer guards, clocks below the largest constant $M$, piecewise affine final weights) and the weight of a move, $d\cdot\mathrm{wt}(\ell)+\mathrm{wt}(e)$.
- The new edges have no guard, so a move from $\ell_t$ with delay $0$ is always enabled and keeps the clocks below $M$; no edge leaves $\ell'_t$; the largest constant of the guards is unchanged; and the delay at $\ell_t$ costs nothing, as its location weight is $0$ (plain text).
- Before reaching $\ell_t$, the moves of $\mathcal G'$ are those of $\mathcal G$ with the same weights, as the other locations and their edges are unchanged; the reset edge leads to $(\ell_0,\mathbf 0)$ (plain text).

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
