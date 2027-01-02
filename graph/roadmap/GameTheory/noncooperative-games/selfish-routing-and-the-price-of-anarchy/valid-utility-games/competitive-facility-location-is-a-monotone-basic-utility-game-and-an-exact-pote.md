# Competitive facility location is a monotone basic utility game and an exact potential game

In Vetta's competitive facility location game, social welfare is a monotone submodular function of the set of opened locations, total provider profit is at most social welfare, and each provider's profit equals its marginal contribution $V(s) - V(s - s_i)$. Hence the game is a monotone basic utility game, negative social welfare is an exact potential, pure Nash equilibria exist, every welfare-maximizing profile is an equilibrium (price of stability $1$), improvement dynamics terminate, and every pure Nash equilibrium has welfare at least half the optimum.

## Proof sketch

For each client the welfare is $\pi_j$ minus the minimum capped connection cost, a monotone submodular function of the set of locations; second-price profits telescope into marginal contributions.

## Depends on

- [Vetta's competitive facility location game](vettas-competitive-facility-location-game.md)
- [Basic utility games](basic-utility-games.md)
- [Monotone utility games](monotone-utility-games.md)

## Proof depends on

- [Social value as an exact potential of a basic utility game](basic-utility-games-are-exact-potential-games-with-price-of-stability-1.md)
- [Finite improvement property of basic utility games](finite-improvement-property-of-basic-utility-games.md)
- [Profiles of greatest social value in a basic utility game are pure Nash equilibria](profiles-of-greatest-social-value-in-a-basic-utility-game-are-pure-nash-equilibria.md)
- [Pure Nash equilibrium of greatest social value in a basic utility game](pure-nash-equilibrium-of-greatest-social-value-in-a-basic-utility-game.md)
- [Price of anarchy at most 2 for monotone valid utility games](price-of-anarchy-at-most-2-for-monotone-valid-utility-games.md)

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007.
- Adrian Vetta, "Nash Equilibria in Competitive Societies, with Applications to Facility Location, Traffic Routing and Auctions", 43rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2002), 2002.
