# Expansions of a snake that satisfy the snake axiomatization

Let $N$ be a positive integer or $\infty$. Fix the [snake structure](snake-structures.md) $\mathfrak S_N$ on $\mathbb S_N$, with $B$ marking row zero and $P$ the strict snake order. Keep all its relations fixed and expand it by a unary predicate $L$ and a binary predicate $\bar H$.

The expansion satisfies [the snake axiomatization](snake-axiomatization.md) $\varphi_{\mathbb S}$ if and only if both of the following conditions hold:

- For finite $N$, $L$ consists of all points in column $N$ and no others. For $N=\infty$, $L=\varnothing$.
- On pairs in $P$, the relation $\bar H$ is the complement of $H$:

    $$
    \bar H\cap P=P\setminus H.
    $$

In particular, taking $\bar H=P\setminus H$ and $L$ as above gives a model with transitive $P$. It is finite for finite $N$, and no point satisfies $L$ in the infinite model. There is no restriction on $\bar H$ outside $P$.

## Depends on

- [Snake structures](snake-structures.md)
- [The snake axiomatization and grid-closing query](snake-axiomatization.md)

## Proof depends on

None.

## Expansion

Give a complete proof checked in review or a formal proof in Lean. It must cover both directions, including the freedom to choose $\bar H$ outside $P$, the last-column convention and the exclusion of $N=0$.

## Sources

- For the snake and the canonical expansion: B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards*, KR 2025, doi:10.24963/kr.2025/9, §5, Definition 5.1 and Figure 3, p. 96, and Lemma 5.3(A), p. 97 (not read; unverified).
- For the list of clauses: B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards (Extended Version)*, arXiv:2509.09218v1, Appendix C.1, Definition C.1, p. 15, an unrefereed preprint (not read; unverified).

The characterization of all expansions of the fixed snake is derived here using the conventions of the linked definitions.
