# The entailment problem of a binary Greibach grammar is valid exactly when every nonempty word is generated

Let $G$ be a binary Greibach grammar with start nonterminal $S$ and language $L(G)$.

**Theorem.** The [entailment problem of $G$](entailment-problem-of-a-greibach-grammar.md)

$$\hat 0 \not\approx \hat 1 * T(x, y, \hat 0, \hat 1) \;\vdash_{\mathcal{R}_G}\; S(x, y, \hat 0, \hat 1)$$

is valid if and only if every nonempty word over $\{0, 1\}$ belongs to $L(G)$.

## Depends on

- [Entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md)

## Proof depends on

- [Heap predicates and Greibach derivation trees](heap-predicates-and-greibach-derivation-trees.md),
  for the heaps that satisfy each side
- [Heap segment encoding a binary word](heap-segment-encoding-a-binary-word.md),
  for a structure with $s(\hat 0) \ne s(\hat 1)$ that encodes a given nonempty word, which exists as there are infinitely many locations
- [Unique decoding of a binary heap segment](unique-decoding-of-a-binary-heap-segment.md)

## Expansion

Every nonempty binary word $a_1\cdots a_m$ has an encoding with distinct letter locations. Since there are infinitely many locations, choose pairwise distinct non-bottom locations $b_0,b_1,\ell_1,\ldots,\ell_{m+1}$. Set $s(\hat 0)=b_0$, $s(\hat 1)=b_1$, $s(x)=\ell_1$ and $s(y)=\ell_{m+1}$. Take exactly the cells $h(\ell_i)=(b_{a_i},\ell_{i+1})$ for $1\le i\le m$. This is the required heap segment.

## Sources

- Mnacho Echenim, Radu Iosif and Nicolas Peltier, "Unifying Decidable Entailments in Separation Logic with Inductive
  Definitions", in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science 12699, pp. 183–199, Springer, 2021,
  <https://doi.org/10.1007/978-3-030-79876-5_11>; arXiv:2012.14361v2 (the report version): the proof of Theorem 6 of
  that version.
