# A monovisioned distributed automaton that accepts a graph accepts a directed path

Let $\mathcal A$ be a [distributed automaton](distributed-automata.md) over $\Sigma$-labeled $1$-relational graphs, written as $(Q,q_0,(\delta_a)_{a\in\Sigma},F)$ or as $(Q,\iota,\delta,F)$; in the second case put $\delta_a=\delta$ for every $a\in\Sigma$. The automaton is *monovisioned* if there is a state $\bot\in Q\setminus F$ such that, for all $a\in\Sigma$, $q\in Q$ and $S\subseteq Q$,

$$
\delta_a(q,S)=\bot\qquad\text{if }q=\bot,\ \bot\in S\text{ or }|S|\ge2 .
$$

So once a node has two incoming neighbors in different states, or one in the state $\bot$, it is in the state $\bot$ from the next round on.

**Lemma (Kuusisto and Reiter).** A monovisioned distributed automaton accepts some pointed graph if and only if it accepts some directed path.

## Depends on

- [Distributed automata](distributed-automata.md)

## Proof depends on

None.

## Sources

- A. Kuusisto and F. Reiter, "Emptiness problems for distributed automata", *Information and Computation* 272, article 104503, 2020, doi:10.1016/j.ic.2019.104503; conference version in *GandALF 2017*, Electronic Proceedings in Theoretical Computer Science 256, pp. 210–222, 2017, doi:10.4204/EPTCS.256.15. Read in arXiv:1705.02609v2: Section 5, the definition of monovisioned automata (p. 217) and Lemma 7 (p. 218), for automata written as $(Q,\iota,\delta,F)$.
