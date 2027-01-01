# Competitive facility location with opening costs

If providers pay nonnegative opening costs $f(i, s_i)$ and net welfare is $V_f(s) = V(s) - \sum_i f(i, s_i)$, then for every constant $C$ there is an instance with two providers and one client with a pure Nash equilibrium $s$ of positive net welfare and a profile $o$ with $C\, V_f(s) < V_f(o)$, so the price of anarchy is unbounded. Nevertheless every pure Nash equilibrium satisfies $V_f(o) \le 2 V_f(s) + \sum_i f(i, s_i)$.

## Proof sketch

Let $u_i$ be the profit of provider $i$ before opening costs. By monotonicity, submodularity and the equality of each profit with the marginal welfare, $V(o) \le V(s) + \sum_i u_i(o_i, s_{-i})$ for all profiles $s$ and $o$. If $s$ is an equilibrium of the game with opening costs, then $u_i(o_i, s_{-i}) - f(i, o_i) \le u_i(s) - f(i, s_i)$ for every $i$. With $\sum_i u_i(s) \le V(s)$ this gives $V_f(o) \le 2V(s) - \sum_i f(i, s_i) = 2V_f(s) + \sum_i f(i, s_i)$.

For unboundedness, an incumbent whose opening cost is almost all of its surplus keeps a better location from being opened.

## Depends on

- [Vetta's competitive facility location game](vettas-competitive-facility-location-game.md)

## Proof depends on

- [Competitive facility location is a monotone basic utility game and an exact potential game](competitive-facility-location-is-a-monotone-basic-utility-game-and-an-exact-pote.md)
- [Price of anarchy at most 2 for monotone valid utility games](price-of-anarchy-at-most-2-for-monotone-valid-utility-games.md)

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007.
