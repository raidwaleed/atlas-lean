# Every finite game has a proper equilibrium

Consider a game with a nonempty finite set $I$ of players, a nonempty finite set $S_i$ of pure strategies for each player $i$, and real payoffs. For a profile $\sigma = (\sigma_i)_{i \in I}$ of mixed strategies and a pure strategy $s \in S_i$ let $U_i(s, \sigma_{-i})$ be the [expected payoff](../../nash-s-theorem/expected-payoff.md) of player $i$ when $i$ plays $s$ and the other players play $\sigma$.

For $0 < \varepsilon < 1$, the profile $\sigma$ is *$\varepsilon$-proper* if $\sigma_i(s) > 0$ for every $i \in I$ and $s \in S_i$, and for every $i \in I$ and all $s, t \in S_i$,

$$
U_i(s, \sigma_{-i}) < U_i(t, \sigma_{-i}) \quad \Longrightarrow \quad \sigma_i(s) \le \varepsilon \, \sigma_i(t).
$$

A profile $\sigma$ is a *proper equilibrium* if there are numbers $\varepsilon_k \in (0, 1)$ with $\varepsilon_k \to 0$ and $\varepsilon_k$-proper profiles $\sigma^k$ with $\sigma^k \to \sigma$.

Then the game has a proper equilibrium.

## Remarks

Every proper equilibrium is a [mixed Nash equilibrium](../../nash-s-theorem/is-mixed-nash.md): by continuity of the expected payoffs it gives probability $0$ to each pure strategy that is not a best reply. This is not part of the statement.

## Expansion

Fix $\varepsilon$, and let player $i$ choose, instead of a pure strategy, an ordering $s_1, \dots, s_m$ of $S_i$, which stands for the mixed strategy that gives $s_r$ a probability proportional to $\varepsilon^{r}$. This is again a finite game, so it has a mixed Nash equilibrium by Nash's theorem. An ordering that is a best reply puts every pure strategy with a larger expected payoff before every pure strategy with a smaller one, since otherwise exchanging the two would be better. Hence the equilibrium induces an $\varepsilon$-proper profile of the original game. By compactness, $\varepsilon_k$-proper profiles with $\varepsilon_k \to 0$ have a convergent subsequence, and its limit is a proper equilibrium. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Myerson's article for the definition and the existence of proper equilibria, compare the statement with it and give the place.

## Depends on

- [Expected payoff of a mixed profile](../../nash-s-theorem/expected-payoff.md)

## Proof depends on

- [Mixed Nash equilibrium](../../nash-s-theorem/is-mixed-nash.md)
- [Nash's theorem](../../nash-s-theorem/exists-is-mixed-nash.md)
- [Support characterization of mixed best responses](../../nash-s-theorem/support-characterization-of-mixed-best-responses.md)

## Sources

- R. B. Myerson, "Refinements of the Nash equilibrium concept", *International Journal of Game Theory* 7(2), 1978, 73–80 (not read; unverified).
