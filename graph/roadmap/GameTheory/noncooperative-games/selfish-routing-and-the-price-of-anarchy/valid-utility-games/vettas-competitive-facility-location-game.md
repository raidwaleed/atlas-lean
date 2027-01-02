# Vetta's competitive facility location game

Let $I$ be a finite set of providers, $L$ a set of locations and $J$ a finite set of clients. Each provider $i \in I$ has a finite nonempty set $S_i \subseteq L$ of locations to choose from. Each client $j \in J$ has a reservation value $\pi_j \in \mathbb{R}$ and a connection cost $c_j(\ell) \in \mathbb{R}$ to every location $\ell \in L$, with $c_j(\ell) \le \pi_j$.

*Vetta's competitive facility location game* with these data is the following [utility game](utility-game-data.md). The players are the providers, and a profile $s$ chooses a location $s_i \in S_i$ for every provider $i$.

- **Cheapest providers.** Provider $i$ is a cheapest provider of client $j$ at $s$ if $c_j(s_i) \le c_j(s_k)$ for every $k \in I$.
- **Prices.** The price for provider $i$ and client $j$ at $s$ is $\min(\pi_j, \min_{k \ne i} c_j(s_k))$, and it is $\pi_j$ if there is no provider other than $i$.
- **Payoffs.** At $s$, provider $i$ earns from client $j$ the price minus its own connection cost $c_j(s_i)$ if it is a cheapest provider of $j$, and $0$ otherwise. The payoff of provider $i$ is the sum of what it earns from all clients.
- **Social value.** The social value of a finite set $X \subseteq L$ is $\sum_{j \in J} (\pi_j - \min(\pi_j, \min_{\ell \in X} c_j(\ell)))$, where the term of $j$ is $0$ if $X$ is empty.

So the social welfare of a profile $s$, which is the social value of the set of the chosen locations, is $\sum_j (\pi_j - \min(\pi_j, \min_i c_j(s_i)))$, which is $0$ if there is no provider.

## Remarks

The source's claims beyond the statement above. If there is at least one provider, each client is served by a cheapest provider, and the price that it pays is the second-cheapest connection cost, where the costs $c_j(s_i)$ of all providers are counted one by one, capped at $\pi_j$, or $\pi_j$ if there is only one provider. The condition $c_j(\ell) \le \pi_j$ is as in the sources: lowering a larger cost to $\pi_j$ changes no social value.

Derived here: if several providers are cheapest for a client, for instance providers at the same location, then none of them earns anything from it, so the choice among them changes no payoff.

Derived here: as the providers and the clients are finitely many, every minimum above over a nonempty set is attained and every sum over the clients is finite; for an empty set the definition gives the value. The formulas for the prices, the payoffs and the social welfare of a profile, with the same values for empty sets, can also be used for infinitely many providers or clients, as long as every minimum in them over a nonempty set is attained and every sum over the clients is finite. If there is a provider, each client then has a cheapest one.

See [Competitive facility location is a monotone basic utility game and an exact potential game](competitive-facility-location-is-a-monotone-basic-utility-game-and-an-exact-pote.md) and [Competitive facility location with opening costs](competitive-facility-location-with-opening-costs.md).

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007.
- Adrian Vetta, "Nash Equilibria in Competitive Societies, with Applications to Facility Location, Traffic Routing and Auctions", 43rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2002), 2002.
