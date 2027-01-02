# House allocation with existing tenants

With existing tenants, newcomers and vacant houses, the you-request-my-house-I-get-your-turn mechanism is Pareto efficient, individually rational for tenants, and strategy-proof.

**Setting.** Finite sets of existing tenants (each occupying one house), newcomers, and vacant houses, with at least as many vacant houses as newcomers; each agent has a strict preference over houses and, for tenants, the option of keeping their own house. Fix an ordering $f$ of agents. In YRMH-IGYT, the first agent in the order requests her favorite house; she chooses only among houses not yet assigned by the procedure. If the requested house is vacant or has been vacated by its original tenant, she receives it; if it is occupied by a tenant who has not yet been served, that tenant moves to the front of the queue; and a cycle of requests among tenants is resolved by giving each member of the cycle the house she requests.

**Theorem (Abdulkadiroglu and Sonmez 1999).** For every ordering $f$, YRMH-IGYT is Pareto efficient, individually rational for existing tenants, and strategy-proof. Its outcome coincides with that of a top trading cycles procedure in which occupied houses point to their tenants and the remaining houses point to the highest-ranked remaining agent in $f$.

**Fewer vacant houses than newcomers.** Suppose that there are fewer vacant houses than newcomers and that every newcomer ranks having no house below all houses. Let a newcomer who finds no unassigned house at her turn leave without one. Then the mechanism is still Pareto efficient, individually rational for existing tenants, and strategy-proof.

## Expansion

- Show the request process terminates with cycles resolved, so the mechanism is well defined.
- Individual rationality: a tenant is never asked to leave without first being served at least as well as her own house.
- Prove the top trading cycles equivalence by matching each executed cycle; efficiency and strategy-proofness follow as for top trading cycles.
- With fewer vacant houses than newcomers, add as many dummy vacant houses as are missing, and let everybody rank them below all real houses, in the same fixed order. A tenant never requests a dummy, because her own house is still unassigned when she chooses. A newcomer requests one only when no real house is left, and this means leaving without a house. A misreport that pays in the real market would also pay in the enlarged one. A Pareto improvement of the real market would be one of the enlarged market too: it takes a house from nobody, and the newcomers who still have none keep their dummies.

## Depends on

- [House allocation and trading-cycles mechanisms](../trading-cycles/house-allocation-and-trading-cycles-mechanisms.md)
- [Pareto-efficient house allocation mechanism](../trading-cycles/pareto-efficient-house-allocation-mechanism.md)

## Proof depends on

None.

## Sources

- [Abdulkadiroglu and Sonmez, House Allocation with Existing Tenants, Journal of Economic Theory 88 (1999), 233-260 (RePEc record)](https://ideas.repec.org/a/eee/jetheo/v88y1999i2p233-260.html)
- Related record (follow-up equivalence paper on the same model): [House Allocation with Existing Tenants: An Equivalence, SSRN](https://doi.org/10.2139/ssrn.297175)
