# A value below the threshold gives value minus infinity in the looping game

Let $\mathcal{G}$ be a [weighted timed game](weighted-timed-games.md) whose only target location is $\ell_t$ and whose final weights are all $0$, let $\ell_0$ be a location, let $\alpha$ be a non-negative integer, and let $\mathcal G'$ be the [looping game](looping-game-for-a-value-threshold.md) built from $\mathcal G$, $\ell_0$ and $\alpha$.

If $\mathrm{Val}_{\mathcal G}(\ell_0,\mathbf 0)<\alpha$, then $\mathrm{Val}_{\mathcal G'}(\ell_0,\mathbf 0)=-\infty$: for every $n\ge0$ Min has a strategy in $\mathcal G'$ all of whose plays from $(\ell_0,\mathbf 0)$ have weight at most $\beta-n(\alpha-\beta)$, for a fixed real $\beta$ with $\mathrm{Val}_{\mathcal G}(\ell_0,\mathbf 0)<\beta<\alpha$.

## Depends on

- [Weighted timed games](weighted-timed-games.md)
- [The looping game for a value threshold](looping-game-for-a-value-threshold.md)

## Proof depends on

- [Weighted timed games](weighted-timed-games.md): the value is the infimum over the strategies of Min of the supremum of the weights of the plays they allow, and a play that never reaches a target has weight $+\infty$.
- [The looping game for a value threshold](looping-game-for-a-value-threshold.md): the segments of a play of $\mathcal G'$ and its weight.
- Choose a real $\beta$ with $\mathrm{Val}_{\mathcal G}(\ell_0,\mathbf 0)<\beta<\alpha$ (the value may be $-\infty$). As the value is an infimum below $\beta$, some strategy $\sigma$ of Min has value below $\beta$ (Mathlib, `iInf_lt_iff`), and every play $\sigma$ allows has weight at most its value, the supremum (Mathlib, `le_iSup`); so all these plays reach $\ell_t$, with weight below $\beta$.
- The restart rule: in $\mathcal G'$, after each reset edge Min plays $\sigma$ on the part of the history since that reset, which is a history of $\mathcal G$ from $(\ell_0,\mathbf 0)$; at $\ell_t$ Min takes the reset edge with delay $0$ the first $n$ times and then the edge to $\ell'_t$ (plain text).

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
