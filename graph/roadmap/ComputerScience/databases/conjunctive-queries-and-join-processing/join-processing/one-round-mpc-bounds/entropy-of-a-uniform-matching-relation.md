# Entropy of a uniform matching relation

Let $n \ge 2$ and $r \ge 2$ be integers, and let $S$ be drawn uniformly at random from the finite set of [matching relations](../matching-relation.md) of arity $r$ on $[n]$. Then the Shannon entropy of $S$ in bits is

$$
H(S) = (r - 1)\log_2(n!),
$$

and $H(S) > 0$.

## Proof sketch

There are $(n!)^{r-1}$ matching relations of arity $r$ on $[n]$, and the entropy of a uniform law on a nonempty finite set is the base-$2$ logarithm of the number of its elements. This gives the formula. Since $n \ge 2$, $n! \ge 2$, so $\log_2(n!) \ge 1$, and $r - 1 \ge 1$; hence $H(S) > 0$.

The proof uses [Counting matching relations](../card-matching-relation.md) and [Only the uniform law attains the maximal entropy](../../../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-eq-logb-card-iff.md).

## Sources

- The statement is derived here from the number of matching relations. The setting is that of P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §3.2.1, p. 7](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=7).
