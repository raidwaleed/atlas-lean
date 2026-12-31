# Uniform witness generation with a Σ₂ᵖ oracle

Let $R$ be a relation on bitstrings decidable in time polynomial in $|x|+|y|$, with $|y|$ bounded by a polynomial in $|x|$ whenever $R(x,y)$ holds (a relation in [FNP](../../../../../TheoryOfComputation/complexity-classes/total-search-problems/fnp.md)). Write $W_x=\{y:R(x,y)\}$.

There are a language $L$ in [$\Sigma_2^p$](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sigma-k.md) and a probabilistic Turing machine $M$ with a worst-case polynomial time bound, as for [probabilistic polynomial-time Turing machines](../../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md), which may in addition write a bitstring $z$ on a query tape and receive in one step the answer whether $z\in L$, with the following property. On input $x$, $M$ returns either a member of $W_x$ or a failure symbol. If $W_x$ is nonempty, the probability of returning a member is at least $1/2$, and conditional on doing so the output is exactly [uniform](../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md) on $W_x$. If $W_x$ is empty, $M$ always reports failure. The language $L$ and the machine $M$ depend on $R$ only.

## Depends on

- [The class FNP](../../../../../TheoryOfComputation/complexity-classes/total-search-problems/fnp.md)
- [The class $\Sigma_k^p$](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sigma-k.md)
- [Probabilistic polynomial-time Turing machines](../../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)
- [Uniform distribution on a finite set](../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md)

## Proof depends on

- Approximate counting of the witnesses of a relation of this kind with a $\Sigma_2^p$ oracle, by pairwise independent hashing.
- Exactly uniform generation with a failure symbol from approximate counting, by rejection sampling along the prefixes of the witnesses.

## Expansion

- Check the statement against Theorem 5.1 of Rudich's dissertation and the work of Jerrum, Valiant and Vazirani that it credits, in particular the time bound, the failure probability and the oracle class.
- Give the proof prerequisites: approximate counting of the witnesses of a relation of this kind with a $\Sigma_2^p$ oracle, by pairwise independent hashing, and the passage from approximate counting to exactly uniform generation with a failure symbol, by rejection sampling along the prefixes of the witnesses.

## Sources

- S. Rudich, *Limits on the Provable Consequences of One-way Functions*, PhD dissertation, University of California, Berkeley, 1988, §5.3, Theorem 5.1, p. 8, for the statement, and §§5.1–5.2, pp. 7–8, for the relation and the failure convention (not read; unverified).
- M. R. Jerrum, L. G. Valiant and V. V. Vazirani, "Random generation of combinatorial structures from a uniform distribution", *Theoretical Computer Science* 43 (1986), 169–188, credited for the result (not read; unverified).
