# Fair firing sequences of Petri nets

Let $P$ and $T$ be the finite sets of places and transitions, not both empty, of a
marked [Petri net](../../../../place-transition-petri-nets.md).
Write $w(p,t)$ and $w(t,p)$ for the input and output weights at $p\in P$ of
$t\in T$, with zero for a missing arc. A marking $M:P\to\mathbb N$ enables $t$
if $M(p)\ge w(p,t)$ for all $p$. Firing an enabled $t$ gives the marking
$M'(p)=M(p)-w(p,t)+w(t,p)$.

In an infinite firing sequence $t_0,t_1,\ldots$ from the initial marking $M_0$,
each $t_n$ is enabled at $M_n$ and its firing gives $M_{n+1}$. The sequence is
*fair* if, for each $t\in T$, infinitely many indices $n$ with $t$ enabled at
$M_n$ imply infinitely many indices $m$ with $t_m=t$.

## Remarks

The source's claims beyond the statement above. In an ordinary net every present arc has weight one.

## Related topics

- [Fairness of firing sequences with respect to a family of transition sets](fairness-with-respect-to-a-family.md)
- [Fair non-termination problem for Petri nets](fair-non-termination-problem.md)
- [Non-termination problem for fairness with respect to a family](family-fair-non-termination-problem.md)

## Sources

- Javier Esparza and Mogens Nielsen, ["Decidability issues for Petri nets: a survey"](https://arxiv.org/abs/2411.01592v1), *Journal of Information Processing and Cybernetics (EIK)* 30(3):143–160, 1994, read as arXiv:2411.01592v1, §2, p. 2, and §3, “Non-termination”, p. 8 (ordinary nets).

- Rodney R. Howell, Louis E. Rosier and Hsu-Chun Yen, "A taxonomy of fairness and temporal logic problems for Petri nets", *Theoretical Computer Science* 82(2):341–372, 1991, National Taiwan University copy, §2, pp. 344–345, and §4, pp. 357–358 (not read; unverified) (fairness and fairness with respect to a family).
