# Strictness of the HyperLTL quantifier alternation hierarchy

Fix a finite set $AP$ of atomic propositions with at least two elements. A [HyperLTL](../hyperltl.md) formula over $AP$ is a $\Sigma_0$- and $\Pi_0$-formula if it is quantifier-free; it is a $\Sigma_n$-formula if it has the form $\exists\pi_1 \cdots \exists\pi_k.\,\psi$ with $\psi$ a $\Pi_{n-1}$-formula, and a $\Pi_n$-formula if it has the form $\forall\pi_1 \cdots \forall\pi_k.\,\psi$ with $\psi$ a $\Sigma_{n-1}$-formula, where $k = 0$ is allowed. Two sentences are equivalent if they have the same models among all sets $T \subseteq (2^{AP})^\omega$.

For every $n \ge 1$ there is a $\Sigma_{n+1}$-sentence over $AP$ that is equivalent to no $\Sigma_n$-sentence over $AP$.

## Depends on

- [HyperLTL](../hyperltl.md)

## Proof depends on

- [Strictness of the quantifier alternation hierarchy of first-order logic on finite words](../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/strictness-of-the-first-order-quantifier-alternation-hierarchy-on-words.md), for words over the alphabet $2^{AP'}$ with $AP' = AP \setminus \{o\}$ for one proposition $o \in AP$
- [The translation from finite-word first-order logic to HyperLTL preserves truth](finite-word-to-hyperltl-translation.md)

## Expansion

Take a first-order $\Sigma_{n+1}$-sentence on words that no $\Sigma_n$-sentence matches and translate it to HyperLTL. A $\Sigma_n$ HyperLTL sentence equivalent to the translation would give back, on encodings whose marker times are far apart compared with the temporal nesting depth of its matrix, a first-order $\Sigma_n$-sentence with the same quantifier prefix that holds in the same nonempty words.

## Sources

The statement in this form and its proof are derived here.

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; numbers from arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>: Section 4.1, Theorem 4.2 (not read; unverified), for the strictness of the HyperLTL alternation hierarchy.
