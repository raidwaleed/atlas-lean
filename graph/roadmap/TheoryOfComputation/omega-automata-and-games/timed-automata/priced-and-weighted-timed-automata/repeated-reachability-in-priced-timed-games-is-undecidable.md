# Repeated reachability in priced timed games is undecidable

No algorithm decides whether Player 1 has a winning strategy for a repeated reachability objective in a priced timed game with three clocks.

**Theorem.** Let $\eta \ge 0$ be a rational number. For [priced timed games](priced-timed-games-with-constrained-price-bounde.md) with three or more clocks and arbitrary prices, the following problem is undecidable: given such a game and a configuration $(\ell_0, \nu_0)$ of it, where $\nu_0$ assigns rational values to the clocks, decide whether Player 1 has a winning strategy for the objective $\mathrm{RReach}(\eta)$ from $(\ell_0, \nu_0)$.

## Depends on

- [Priced timed games with constrained-price, bounded-time and repeated reachability objectives](priced-timed-games-with-constrained-price-bounde.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Proof sketch

The halting problem for two-counter machines reduces to this problem: Player 1 simulates the machine by choosing delays, and Player 2 may interrupt to check them. The module of each instruction is entered with one clock at $1/(5^{c_1} 7^{c_2})$ and the other two at $0$, where $c_1, c_2$ are the counter values. If a delay is off by $\varepsilon \ne 0$, Player 2 enters a widget with a loop that restores the clocks and costs $\varepsilon$, and after enough rounds the payoff leaves $[-\eta, \eta]$ (Section 4 of the source).

## Sources

- T. Brihaye, G. Geeraerts, S. N. Krishna, L. Manasa, B. Monmege and A. Trivedi, "Adding negative prices to priced timed games", in *CONCUR 2014 – Concurrency Theory*, Lecture Notes in Computer Science 8704, pp. 560–575, Springer, 2014, doi:10.1007/978-3-662-44584-6_38; numbering of the version arXiv:1404.5894v6: Theorem 2 (item 3), the proof sketch in Section 4, and Lemma 11 of Appendix C.4 ($\mathrm{RReach}(\eta)$ for three or more clocks, with location prices and no prices on labels). The source's definition of a priced timed game (Definition 2) has no designated initial configuration; it plays reachability-cost games from a configuration of the game graph (Section 2 starts play at a chosen vertex), and each reduction enters an instruction module with clock values determined by the counters (Appendix C), so the problems are posed from a given configuration.
