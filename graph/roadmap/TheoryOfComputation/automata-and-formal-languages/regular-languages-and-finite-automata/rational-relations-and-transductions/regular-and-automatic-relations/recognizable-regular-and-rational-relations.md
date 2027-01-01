# Recognizable, regular and rational relations

Let $\Sigma$ be a finite alphabet and $n \ge 1$. A relation $R \subseteq (\Sigma^*)^n$ is *recognizable* if it is a finite union of
products $L_1 \times \cdots \times L_n$ of regular languages over $\Sigma$. It is *rational* if it is a rational subset of the monoid
$(\Sigma^*)^n$ with componentwise concatenation, as in [Rational relations and transducers](../part-01/rational-relations-and-transducers.md)
for $n = 2$. [Regular relations](regular-relations.md) are defined by automata on convolutions.

**Theorem.**

1. Every recognizable relation is regular, and every regular relation is rational.
2. If $n \ge 2$ and $\Sigma$ has at least two letters, both inclusions are strict.
3. Let $n = 2$. The prefix relation $\{(u, uv) : u, v \in \Sigma^*\}$ and equality of words are regular. The subword (factor) relation
   $\{(u, vuw) : u, v, w \in \Sigma^*\}$ and the subsequence relation, which
   consists of the pairs $(u, w)$ with $u$ a subsequence of $w$, are rational. If $\Sigma$ has at least two letters, the suffix
   relation $\{(u, vu) : u, v \in \Sigma^*\}$ is rational but not regular.
4. The intersection of two recognizable relations is recognizable, and the intersection of two regular relations is regular.
   With regular languages and regular relations defined by automata with finitely many states, both also hold for an infinite
   alphabet. If $n \ge 2$ and $\Sigma$ has at least two letters, some two rational relations have an intersection that is not rational.

## Depends on

- [Regular relations](regular-relations.md)
- [Rational relations and transducers](../part-01/rational-relations-and-transducers.md)

## Proof depends on

None.

## Expansion

- Compare the four items with the source, and give each class of relations its closure properties and examples with their proofs.

## Sources

- P. Barceló, D. Figueira and L. Libkin, "Graph logics with rational relations", *Logical Methods in Computer Science* 9(3), paper 1, 2013, doi:10.2168/LMCS-9(3:1)2013; Section 2 of the version arXiv:1304.4150v2 (convolution, regular relations, the inclusions between recognizable, regular and rational relations, and the examples prefix, suffix, subword and subsequence) (not read; unverified).
