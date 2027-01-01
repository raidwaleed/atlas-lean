# Social value as an exact potential of a basic utility game

Let $G$ be a [basic utility game](basic-utility-games.md) with finitely many players $i \in I$, finite nonempty action sets $S_i$, payoffs $u_i$, which the players maximize, and social value $V$. For a pure profile $s$ let $X(s)$ be the set of chosen elements. Then the negative social value $s \mapsto -V(X(s))$ is an [exact potential](../../potential-games/is-exact-potential.md) for the costs $-u_i$. That is, for every profile $s$, every player $i$ and every $a \in S_i$,

$$
u_i(a, s_{-i}) - u_i(s) = V(X(a, s_{-i})) - V(X(s)),
$$

where $(a, s_{-i})$ is $s$ with the action of player $i$ replaced by $a$.

See [Finite improvement property of basic utility games](finite-improvement-property-of-basic-utility-games.md), [Profiles of greatest social value in a basic utility game are pure Nash equilibria](profiles-of-greatest-social-value-in-a-basic-utility-game-are-pure-nash-equilibria.md) and [Pure Nash equilibrium of greatest social value in a basic utility game](pure-nash-equilibrium-of-greatest-social-value-in-a-basic-utility-game.md) for three consequences.

## Proof sketch

Let $s' = (a, s_{-i})$, and let $X_{-i}$ be the set chosen by the players other than $i$. Each payoff is the marginal contribution of the player, so $u_i(s') - u_i(s) = V(X(s')) - V(X_{-i}(s')) - V(X(s)) + V(X_{-i}(s))$. The other players do not move, so $X_{-i}(s') = X_{-i}(s)$, and this equals $V(X(s')) - V(X(s))$.

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007.
- Adrian Vetta, "Nash Equilibria in Competitive Societies, with Applications to Facility Location, Traffic Routing and Auctions", 43rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2002), 2002.
