# Trading cycles with brokers and owners

With more objects than agents, a mechanism for allocating indivisible objects without money is group strategy-proof and Pareto efficient exactly when it is a trading-cycles mechanism with brokers and owners; with equal numbers the same holds for a slightly wider class.

**Setting.** Finite nonempty sets of agents and objects, with at least as many objects as agents; each agent finds every object acceptable, has a strict preference over objects and gets exactly one object. In a trading-cycles mechanism with brokers and owners, at each round every remaining object is controlled by a remaining agent, either as an owner or as a broker, subject to the source's consistency conditions; objects point to their controllers; any broker points to her favorite remaining owned object, while other agents point to their favorite remaining object; the resulting directed cycles are executed, and control is reassigned by a fixed control-rights structure.

**Theorem (Pycia and Unver 2017).** Let there be more objects than agents. A mechanism is group strategy-proof and Pareto efficient if and only if it is a trading-cycles mechanism with brokers and owners, as above and on the linked page, where at most one object is brokered at a time. Mechanisms with owners only are exactly the hierarchical exchange rules.

**Equal numbers.** With as many objects as agents the equivalence holds for a wider class, by the supplement to the same paper: at a stage with exactly three remaining objects all three may be brokered, by three different agents. Then every agent points to her favorite remaining object. As long as a broker in a cycle points to an object to which another agent points too, that broker moves on to her next choice; after that the cycles are executed. The one-broker rule does not cover this case. If three agents broker one of three objects each, an object that everybody likes best goes to one of the other two agents, and which one depends on the rest of the preferences. With at most one brokered object, at least two of the three objects go to their owners when everybody likes them best.

**Unacceptable objects and shortages.** Let the number of objects be arbitrary, and let agents also be able to leave without an object and rank this among the objects. One direction of the theorem carries over in the following way. Add for each agent $i$ a private object $o_i$, which stands for leaving without an object. Extend each ranking of agent $i$ by putting $o_i$ in the place of leaving and the private objects of the others at the end, in a fixed order. Take a group strategy-proof and Pareto efficient mechanism for the enlarged market that never gives an agent the private object of another agent at such rankings, for example a mechanism with owners only in which each $i$ owns $o_i$ from the start. If one reads $o_i$ as leaving without an object, this is a group strategy-proof and Pareto efficient mechanism for the original market. Nothing is claimed about the converse.

## Expansion

- Show every brokers-and-owners mechanism is group strategy-proof and efficient by a round-by-round trading-cycles argument.
- For agents who may leave without an object: at the extended rankings each agent compares her outcomes in the enlarged market as in the original one. So a joint manipulation or a Pareto improvement in the original market would be one in the enlarged market. If each $i$ owns $o_i$ from the start, nobody ever points to the private object of another agent, because she likes her own better and it is there as long as she is.
- Conversely, define control rights at each submarket from the mechanism's outcomes when agents rank objects first.
- Prove the consistency conditions on brokers and owners hold and that the mechanism coincides with the induced trading-cycles mechanism.

## Depends on

- [House allocation and trading-cycles mechanisms](../trading-cycles/house-allocation-and-trading-cycles-mechanisms.md)
- [Pareto-efficient house allocation mechanism](../trading-cycles/pareto-efficient-house-allocation-mechanism.md)
- [Group strategy-proof house allocation mechanism](../trading-cycles/group-strategy-proof-house-allocation-mechanism.md)

## Proof depends on

- [Strategyproof assignment by hierarchical exchange](papai-hierarchical-exchange.md)

## Sources

- [Pycia and Unver, Incentive compatible allocation and exchange of discrete resources, Theoretical Economics 12 (2017), 287-329](https://doi.org/10.3982/te2201)
- [Supplement to the same paper](https://www.econometricsociety.org/publications/theoretical-economics/browse/2017/02/01/Incentive-compatible-allocation-and-exchange-of-discrete-resources/supp/2201-17053-1-SU.pdf), Appendix F, Theorem 8: as many objects as agents
