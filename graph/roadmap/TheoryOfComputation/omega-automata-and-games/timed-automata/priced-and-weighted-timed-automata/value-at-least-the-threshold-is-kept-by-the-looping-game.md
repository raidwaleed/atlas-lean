# A value at least the threshold stays at least the threshold in the looping game

Let $\mathcal{G}$ be a [weighted timed game](weighted-timed-games.md) whose only target location is $\ell_t$ and whose final weights are all $0$, let $\ell_0$ be a location, let $\alpha$ be a non-negative integer, and let $\mathcal G'$ be the [looping game](looping-game-for-a-value-threshold.md) built from $\mathcal G$, $\ell_0$ and $\alpha$.

If $\mathrm{Val}_{\mathcal G}(\ell_0,\mathbf 0)\ge\alpha$, then $\mathrm{Val}_{\mathcal G'}(\ell_0,\mathbf 0)\ge\alpha$: every strategy of Min in $\mathcal G'$ allows, for every $\varepsilon>0$, a play from $(\ell_0,\mathbf 0)$ of weight at least $\alpha-\varepsilon$.

## Depends on

- [Weighted timed games](weighted-timed-games.md)
- [The looping game for a value threshold](looping-game-for-a-value-threshold.md)

## Proof depends on

- [Weighted timed games](weighted-timed-games.md): the value of a strategy of Min is the supremum of the weights of the plays it allows, and a play that never reaches a target has weight $+\infty$.
- [The looping game for a value threshold](looping-game-for-a-value-threshold.md): the segments of a play of $\mathcal G'$ and its weight.
- A strategy $\sigma'$ of Min in $\mathcal G'$ and a history $h$ of $\mathcal G'$ allowed by $\sigma'$ that ends at $(\ell_0,\mathbf 0)$, the empty history or one ending with a reset edge, induce a strategy of Min in $\mathcal G$ from $(\ell_0,\mathbf 0)$: on a history $\rho$ of $\mathcal G$ from $(\ell_0,\mathbf 0)$ that has not reached $\ell_t$ and ends in a configuration of Min, it plays $\sigma'(h\rho)$, a move of $\mathcal G$ as the moves before $\ell_t$ agree. Its value is at least $\mathrm{Val}_{\mathcal G}(\ell_0,\mathbf 0)\ge\alpha$, so it allows a play of weight above $\alpha-\varepsilon2^{-i}$, the value being a supremum (Mathlib, `lt_iSup_iff`) (plain text otherwise).
- $\sum_{i=1}^{k}\varepsilon 2^{-i}<\varepsilon$ for every $k\ge1$ (plain text).

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
