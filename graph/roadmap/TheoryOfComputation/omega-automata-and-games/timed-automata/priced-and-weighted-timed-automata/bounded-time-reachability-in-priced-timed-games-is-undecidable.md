# Bounded-time reachability in priced timed games is undecidable

No algorithm decides whether Player 1 has a winning strategy for the bounded-time reachability objective $\mathrm{TBReach}(18, 40)$ in a priced timed game with five clocks and price rates $0$ and $1$.

**Theorem.** For [priced timed games](priced-timed-games-with-constrained-price-bounde.md) with five or more clocks, location price rates in $\{0, 1\}$ and label prices $0$, the following problem is undecidable: given such a game and a configuration $(\ell_0, \nu_0)$ of it, where $\nu_0$ assigns rational values to the clocks, decide whether Player 1 has a winning strategy for the objective $\mathrm{TBReach}(18, 40)$ from $(\ell_0, \nu_0)$, that is, whether Player 1 can keep the payoff at most $18$ while the total elapsed time stays within $40$ time units.

## Depends on

- [Priced timed games with constrained-price, bounded-time and repeated reachability objectives](priced-timed-games-with-constrained-price-bounde.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Proof sketch

The halting problem for two-counter machines reduces to this problem: Player 1 simulates the machine by choosing delays, and Player 2 may interrupt to check them. Before the $(k+1)$-th instruction one of two clocks holds $1/(2^{k + c_1} 3^{k + c_2})$ and the other $0$, where $c_1, c_2$ are the counter values. A third clock holds $1 - 2^{-k}$, the time spent on the first $k$ instructions, so each finite prefix of the simulation takes less than one time unit; an uninterrupted infinite simulation has total duration one. Two more clocks serve for auxiliary computations (Section 4 of the source).

## Remarks

The source's claims beyond the statement above. A bound on the elapsed time restores decidability in many related problems, so the source calls this case particularly surprising (Section 3). It points to J. Ouaknine and J. Worrell, "Towards a theory of time-bounded verification" (2010), and to T. Brihaye, L. Doyen, G. Geeraerts, J. Ouaknine, J.-F. Raskin and J. Worrell, "Time-bounded reachability for monotonic hybrid automata: Complexity and fixed points" (2013).

## Sources

- T. Brihaye, G. Geeraerts, S. N. Krishna, L. Manasa, B. Monmege and A. Trivedi, "Adding negative prices to priced timed games", in *CONCUR 2014 – Concurrency Theory*, Lecture Notes in Computer Science 8704, pp. 560–575, Springer, 2014, doi:10.1007/978-3-662-44584-6_38; numbering of the version arXiv:1404.5894v6: Theorem 2 (item 2), the discussion of the bounded-time objective in Section 3, the proof sketch in Section 4, and Lemma 10 of Appendix C.3 ($\mathrm{TBReach}(18, 40)$ for price rates in $\{0, 1\}$ and five or more clocks, with zero prices on labels). The source's definition of a priced timed game (Definition 2) has no designated initial configuration; it plays reachability-cost games from a configuration of the game graph (Section 2 starts play at a chosen vertex), and each reduction enters an instruction module with clock values determined by the counters (Appendix C), so the problems are posed from a given configuration.
