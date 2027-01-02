# Local lemma criterion for satisfiability of clause sets

A *literal* is a Boolean variable $x$ or its negation $\neg x$. A *clause* is a finite set of literals, and an assignment of truth values to the variables satisfies it if it makes at least one of its literals true. Two clauses *share a variable* if some variable occurs, negated or not, in both.

Let $k, d \ge 0$ be integers, and let $F$ be a finite set of clauses such that every clause in $F$ has at least $k$ literals and shares a variable with at most $d$ other clauses in $F$. If

$$e \, (d + 1) \le 2^k,$$

where $e$ is the base of the natural logarithm, then some assignment satisfies every clause in $F$.

## Expansion

Choose the values of the variables that occur in $F$ independently, each true or false with probability $1/2$. A clause that contains a variable together with its negation is never false. Any other clause with $m$ literals is false with probability $2^{-m}$, which is at most $2^{-k}$. Whether a clause is false depends only on the values of its own variables, so this event is mutually independent of the events that belong to clauses that share no variable with it. The symmetric local lemma with $p = 2^{-k}$ gives a positive probability that no clause is false. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Kratochvíl, Savický and Tuza for the satisfiability criterion that they obtain from the local lemma, compare the statement with it, in particular whether it counts neighbouring clauses or occurrences of variables, and give the place.

## Depends on

- [Satisfaction of a clause](../normal-forms-and-cnf-transformations/conjunctive-normal-form/satisfies-2.md)
- [Satisfiability of a CNF formula](../normal-forms-and-cnf-transformations/conjunctive-normal-form/cnfsat.md)

## Proof depends on

- [Symmetric Lovász Local Lemma](../../../Combinatorics/probabilistic-combinatorics/lovasz-local-lemma-symmetric-finite.md)

## Related topics

- [Symmetric Moser-Tardos bound: e q (d+1) <= 1](../../../ComputerScience/approximation-algorithms/moser-tardos-algorithmic-local-lemma/symmetric-moser-tardos.md)

## Sources

- J. Kratochvíl, P. Savický and Z. Tuza, "One more occurrence of variables makes satisfiability jump from trivial to NP-complete", *SIAM Journal on Computing* 22 (1993), 203–210 (not read; unverified).
- N. Alon and J. H. Spencer, *The Probabilistic Method*, 3rd ed., Wiley, 2008 (not read; unverified).
