# Finite improvement property of basic utility games

Let $G$ be a [basic utility game](basic-utility-games.md) with payoffs $u_i$, which the players maximize. Every sequence of unilateral moves, each of which strictly raises the payoff of the player who moves, is finite: there is no infinite sequence $s^0, s^1, s^2, \dots$ of pure profiles in which each $s^{k+1}$ arises from $s^k$ by a change of the action of one player $i$ with $u_i(s^{k+1}) > u_i(s^k)$. In other words, for the costs $-u_i$ the relation of [improving moves](../../potential-games/improving-move.md) is well founded.

## Proof sketch

By [Social value as an exact potential of a basic utility game](basic-utility-games-are-exact-potential-games-with-price-of-stability-1.md), each such move raises the social value of the profile by as much as the payoff of the player who moves, so by a positive amount. Hence no profile occurs twice in the sequence. A basic utility game has finitely many players with finite action sets, so it has finitely many profiles.

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007.
- Adrian Vetta, "Nash Equilibria in Competitive Societies, with Applications to Facility Location, Traffic Routing and Auctions", 43rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2002), 2002.
