# Profiles of greatest social value in a basic utility game are pure Nash equilibria

Let $G$ be a [basic utility game](basic-utility-games.md) with finitely many players $i \in I$, finite nonempty action sets $S_i$, payoffs $u_i$, which the players maximize, and social value $V$. For a pure profile $s$ let $X(s)$ be the set of chosen elements. If $s$ is a profile with $V(X(t)) \le V(X(s))$ for every profile $t$, then $s$ is a [pure Nash equilibrium](../../../not-yet-classified/part-02/strategic-game/is-nash.md): $u_i(a, s_{-i}) \le u_i(s)$ for every player $i$ and every $a \in S_i$.

See [Pure Nash equilibrium of greatest social value in a basic utility game](pure-nash-equilibrium-of-greatest-social-value-in-a-basic-utility-game.md) for the existence of such a profile.

## Proof sketch

By [Social value as an exact potential of a basic utility game](basic-utility-games-are-exact-potential-games-with-price-of-stability-1.md), $u_i(a, s_{-i}) - u_i(s) = V(X(a, s_{-i})) - V(X(s)) \le 0$.

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007.
- Adrian Vetta, "Nash Equilibria in Competitive Societies, with Applications to Facility Location, Traffic Routing and Auctions", 43rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2002), 2002.
