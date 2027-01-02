# Distributed automata whose graph emptiness agrees with their path emptiness

Let $\mathcal A=(Q,q_0,(\delta_a)_{a\in\Sigma},F)$ be a [distributed automaton](distributed-automata.md) over $1$-relational graphs. Let $\mathcal A'$ have the states $Q\cup\{\bot\}$ with $\bot\notin Q$, the initial state $q_0$, the accepting states $F$, and the local transition functions

$$
\delta'_a(q,S)=\begin{cases}\delta_a(q,S)&\text{if }q\in Q,\ S\subseteq Q\text{ and }|S|\le1,\\ \bot&\text{otherwise.}\end{cases}
$$

Then:

1. $\mathcal A'$ and $\mathcal A$ accept the same $\Sigma$-labeled directed paths;
2. $\mathcal A'$ accepts some pointed graph if and only if $\mathcal A$ accepts some directed path.

## Depends on

- [Distributed automata](distributed-automata.md)

## Proof depends on

- [A monovisioned distributed automaton that accepts a graph accepts a directed path](monovisioned-automata-accept-a-directed-path.md), for assertion 2

## Sources

- A. Kuusisto and F. Reiter, "Emptiness problems for distributed automata", *Information and Computation* 272, article 104503, 2020, doi:10.1016/j.ic.2019.104503; conference version in *GandALF 2017*, Electronic Proceedings in Theoretical Computer Science 256, pp. 210–222, 2017, doi:10.4204/EPTCS.256.15. Read in arXiv:1705.02609v2: Section 5, which obtains from every automaton a monovisioned one that accepts the same directed paths (p. 217) and deduces assertion 2 from Lemma 7 (p. 218). Section 1 states assertion 2 as well (p. 211). The source does not write out the transitions of $\mathcal A'$.
