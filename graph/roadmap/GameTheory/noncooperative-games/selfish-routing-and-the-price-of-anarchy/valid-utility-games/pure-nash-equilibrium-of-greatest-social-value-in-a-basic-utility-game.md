# Pure Nash equilibrium of greatest social value in a basic utility game

Let $G$ be a [basic utility game](basic-utility-games.md) with finitely many players $i \in I$, finite nonempty action sets $S_i$, payoffs $u_i$, which the players maximize, and social value $V$. For a pure profile $s$ let $X(s)$ be the set of chosen elements. There is a [pure Nash equilibrium](../../../not-yet-classified/part-02/strategic-game/is-nash.md) $s$ with $V(X(t)) \le V(X(s))$ for every profile $t$.

## Proof sketch

There are finitely many profiles, and at least one, since the action sets are finite and nonempty. So some profile has the greatest social value, and by [Profiles of greatest social value in a basic utility game are pure Nash equilibria](profiles-of-greatest-social-value-in-a-basic-utility-game-are-pure-nash-equilibria.md) it is a pure Nash equilibrium.

## Remarks

The source's claims beyond the statement above. Basic utility games have price of stability $1$: if the greatest social value of a profile is not $0$, then the greatest social value of a pure Nash equilibrium, divided by it, is $1$.

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007.
- Adrian Vetta, "Nash Equilibria in Competitive Societies, with Applications to Facility Location, Traffic Routing and Auctions", 43rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2002), 2002.
