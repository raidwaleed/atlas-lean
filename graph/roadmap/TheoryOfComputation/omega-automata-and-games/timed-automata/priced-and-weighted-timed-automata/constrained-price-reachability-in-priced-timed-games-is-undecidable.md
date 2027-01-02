# Constrained-price reachability in priced timed games is undecidable

No algorithm decides whether Player 1 has a winning strategy for a constrained-price reachability objective in a priced timed game with two clocks.

**Theorem.** Let ${\bowtie} \in \{<, \le, =, \ge, >\}$. For [priced timed games](priced-timed-games-with-constrained-price-bounde.md) with two or more clocks and arbitrary (possibly negative) prices, the following problem is undecidable: given such a game and a configuration $(\ell_0, \nu_0)$ of it, where $\nu_0$ assigns rational values to the clocks, decide whether Player 1 has a winning strategy for the objective $\mathrm{Reach}({\bowtie} 1)$ from $(\ell_0, \nu_0)$. Undecidability therefore holds already for the constant $K = 1$.

## Depends on

- [Priced timed games with constrained-price, bounded-time and repeated reachability objectives](priced-timed-games-with-constrained-price-bounde.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Proof sketch

The halting problem for two-counter machines reduces to this problem. Player 1 simulates the machine by choosing delays that adjust the clocks to the counter values, and Player 2 may interrupt the simulation and enter a checking widget whose accumulated price reveals a wrong delay. For $\mathrm{Reach}({=} 1)$ the module of each instruction is entered with $x_1 = 1/(5^{c_1} 7^{c_2})$ and $x_2 = 0$, where $x_1, x_2$ are the two clocks and $c_1, c_2$ the counter values. If the delay for a decrement is off by $\varepsilon$, the play through the widget ends with price $1 + \varepsilon$, which is $1$ only for $\varepsilon = 0$ (Section 4 of the source).

## Remarks

The source's claims beyond the statement above.

- For the comparison $\le$, two clocks and price rates of both signs the result was known; the source credits it to J. Berendsen, T. Chen and D. Jansen, "Undecidability of cost-bounded reachability in priced probabilistic timed automata" (2009), and adds the other comparisons (Sections 1 and 4).
- With one clock and only two different price rates of locations, both in $\{-1, 0, 1\}$, and arbitrary label prices, the game in which Player 1 minimizes and Player 2 maximizes the price up to the target is determined: its lower and upper values agree. This value can be computed in pseudo-polynomial time. When it is finite, so can, for every $\varepsilon > 0$, a strategy of Player 1 that guarantees it up to $\varepsilon$. Both computations take polynomial time when the price rates are $0$ and $1$ and the label prices are natural numbers (Section 3, Theorem 3).

## Sources

- T. Brihaye, G. Geeraerts, S. N. Krishna, L. Manasa, B. Monmege and A. Trivedi, "Adding negative prices to priced timed games", in *CONCUR 2014 – Concurrency Theory*, Lecture Notes in Computer Science 8704, pp. 560–575, Springer, 2014, doi:10.1007/978-3-662-44584-6_38; numbering of the version arXiv:1404.5894v6: Theorem 2 (item 1), the proof sketch for constrained-price reachability in Section 4, and Theorem 4 of Appendix C.2 (the objectives $\mathrm{Reach}({\bowtie}1)$ for two or more clocks); Theorem 3 (one-clock bi-valued games), in Section 3. The source's definition of a priced timed game (Definition 2) has no designated initial configuration; it plays reachability-cost games from a configuration of the game graph (Section 2 starts play at a chosen vertex), and each reduction enters an instruction module with clock values determined by the counters (Appendix C), so the problems are posed from a given configuration.
