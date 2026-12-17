# The hereditary word problem of a finitely generated group reduces in polynomial time to its generalized Post correspondence problem

Let $G$ be a group with a finite generating set $A$. The *hereditary word problem* $\mathrm{HWP}(G)$ asks, given a finite set $R$ of words over $A \cup A^{-1}$ and a word $w$, whether $w$ represents an element of the normal closure $\langle R \rangle^G$ of $R$ in $G$, that is, whether $w = 1$ in $G / \langle R \rangle^G$. Then $\mathrm{HWP}(G)$ reduces in polynomial time to the [generalized Post correspondence problem](generalized-post-correspondence-problem-for-a-group.md) $\mathrm{GPCP}(G)$: from $R$ and $w$ one computes an instance of $\mathrm{GPCP}(G)$ with constants $a_1 = w$ and $b_1 = a_2 = b_2 = 1$ that has a solution if and only if $w \in \langle R \rangle^G$. Its list of pairs has $2|A| + 2|R|$ entries, counted with repetitions; if $A$ and $R$ are both empty, it has one entry, the pair $(1, 1)$, because an instance has at least one pair.

## Depends on

- [Generalized Post correspondence problem for a group](generalized-post-correspondence-problem-for-a-group.md)

## Proof depends on

None.

## Expansion

- Define $D_R$ as the finite list with two entries $(a, a^{-1})$ and $(a^{-1}, a)$ for each $a \in A$ and two entries $(r, 1)$ and $(r^{-1}, 1)$ for each $r \in R$. Equal entries are kept, for instance when $r$ is the empty word. If $A$ and $R$ are both empty, the list has the single entry $(1, 1)$. (The source writes $D_R$ as a set and leaves out this case.)
- Prove that a word $w$ is trivial in $G / \langle R \rangle^G$ if and only if there are $k \ge 0$ and entries $(u_1, v_1), \ldots, (u_k, v_k)$ of $D_R$ with $v_k (\cdots (v_1 w u_1) \cdots) u_k = 1$ in $G$ (Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, proof of Proposition 4.1, Claim 1).
- Prove that the instance whose list of pairs has the entry $(u, v^{-1})$ for each entry $(u, v)$ of $D_R$, in the same order and with repetitions, and whose constants are $a_1 = w$ and $b_1 = a_2 = b_2 = 1$, has a solution of $\mathrm{GPCP}(G)$ if and only if $v_k (\cdots (v_1 w u_1) \cdots) u_k = 1$ in $G$ for some $k \ge 0$ and some entries $(u_i, v_i)$ of $D_R$ (Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, proof of Proposition 4.1, Claim 2).

## Sources

- A. Myasnikov, A. Nikolaev and A. Ushakov, "The Post correspondence problem in groups", Journal of Group Theory 17 (2014), no. 6, 991–1008, <https://doi.org/10.1515/jgth-2014-0022>; read in arXiv:1310.5246v2: Section 4, Proposition 4.1 and its proof.
- arXiv:1310.5246v2 (2013), read; published as A. Myasnikov, A. Nikolaev and A. Ushakov, *The Post correspondence problem in groups*, Journal of Group Theory 17(6) (2014), 991–1008. The step locators follow the arXiv version.
