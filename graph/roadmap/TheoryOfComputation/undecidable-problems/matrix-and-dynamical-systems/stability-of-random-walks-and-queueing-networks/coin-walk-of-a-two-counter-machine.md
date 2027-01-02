# Coin walk of a two-counter machine

Let $\mathcal M$ be a [two-counter machine with a halting state](two-counter-machines-with-a-halting-state.md) with states $1, \dots, m$, next-state function $\alpha$ and counter-change function $\delta = (\delta_1, \delta_2)$. Its *coin walk* is the following [constrained homogeneous random walk](constrained-homogeneous-random-walks-in-the-orthant.md) in $\mathbb Z_+^d$ with $d = m + 5$. Coordinate $s \in \{1, \dots, m\}$ marks the state $s$, coordinates $m + 1$ and $m + 2$ hold the two counters, coordinates $m + 3$ and $m + 4$ count steps, and coordinate $m + 5$ is a switch. Write $e_1, \dots, e_d$ for the unit vectors of $\mathbb Z^d$.

For each face $\Lambda \subseteq \{1, \dots, d\}$ (the set of positive coordinates) the transition probabilities $p(\Lambda, \Delta)$ are given by the first of the following rules that applies to $\Lambda$; every probability of the row that the rule does not name is $0$.

1. $\Lambda = \varnothing$: $p(\varnothing, e_1 + e_{m+4} + e_{m+5}) = 1$.
2. $m + 5 \in \Lambda$ and $\Lambda \cap \{1, \dots, m\} = \{s\}$ for a single state $s \ne m$: let $\varepsilon_k = 1$ if $m + k \in \Lambda$ and $\varepsilon_k = 0$ otherwise ($k = 1, 2$), $s' = \alpha(s, \varepsilon)$ and $(\delta_1, \delta_2) = \delta(s, \varepsilon)$; then

    $$
    p\bigl(\Lambda,\ e_{s'} - e_s + \delta_1 e_{m+1} + \delta_2 e_{m+2} + e_{m+3} + e_{m+4}\bigr) = \tfrac12,
    \qquad p(\Lambda, -e_{m+5}) = \tfrac12,
    $$

    where $e_{s'} - e_s = 0$ if $s' = s$.
3. $m + 5 \in \Lambda$ and rule 2 does not apply: $p(\Lambda, -e_{m+5}) = 1$.
4. $m + 5 \notin \Lambda$, $\Lambda \ne \varnothing$ and $\Lambda \ne \{m + 3\}$: $p\bigl(\Lambda, -\sum_{k \in \Lambda,\, k \ne m+3} e_k\bigr) = 1$.
5. $\Lambda = \{m + 3\}$: $p(\Lambda, -e_{m+3}) = 1$.

Every row sums to $1$, all transition probabilities are $0$, $1/2$ or $1$, and no increment of positive probability decreases a coordinate outside $\Lambda$, since the machine never decreases a counter that is zero. In words: from the origin the walk puts the machine in state $1$ with both counters zero and turns the switch on; while the switch is on, each step either performs one step of the machine and adds $1$ to both step counts, or turns the switch off, with probability $1/2$ each, and the halting state turns the switch off at once; while the switch is off, every positive coordinate other than $m + 3$ decreases by $1$ at each step, and once only coordinate $m + 3$ is positive it decreases by $1$ at each step.

## Depends on

- [Two-counter machines with a halting state](two-counter-machines-with-a-halting-state.md)
- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks-in-the-orthant.md)

## Proof depends on

None.

## Expansion

Compare the walk with the simulation of counter machines in Section 5 of Gamarnik's paper.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 5, in the numbering of arXiv:math/0204268v1 (not read; unverified), for the simulation of counter machines by constrained random walks interleaved with a Bernoulli process.

This walk is constructed here.
