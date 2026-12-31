# Normal form in an HNN extension

Let $G$ be a group, let $A,B\le G$ be subgroups, let $\varphi:A\to B$ be an isomorphism, and let $G\ast_\varphi$ be the [HNN extension](hnn-extension.md), whose stable letter $t$ satisfies $tat^{-1}=\varphi(a)$ for all $a\in A$. Put $A_{+1}=A$ and $A_{-1}=B$. For each $u\in\{+1,-1\}$ choose a set $S_u\subseteq G$ of representatives of the right cosets of $A_u$: every $g\in G$ can be written in exactly one way as $g=as$ with $a\in A_u$ and $s\in S_u$. The representative of the coset $A_u$ itself need not be $1$.

A **normal word** is a finite sequence $(g_0;(u_1,s_1),\ldots,(u_n,s_n))$ with $n\ge0$, $g_0\in G$, and $u_k\in\{+1,-1\}$ and $s_k\in S_{u_k}$ for $1\le k\le n$, that contains no **pinch**: there is no index $1\le k<n$ with $s_k\in A_{u_k}$ and $u_{k+1}=-u_k$, as in [Britton's lemma](brittons-lemma.md). Its product is

$$
g_0\,t^{u_1}s_1\,t^{u_2}s_2\cdots t^{u_n}s_n\in G\ast_\varphi .
$$

Every element of $G\ast_\varphi$ is the product of exactly one normal word. In other words, sending a normal word to its product is a bijection from the set of normal words onto $G\ast_\varphi$. The base-group factor $g_0$ comes first and is arbitrary; each later factor $s_k$ is the chosen representative of a right coset of $A_{u_k}$, the subgroup attached to the stable letter $t^{u_k}$ just before it. A word with $n=0$ has product $g_0$, the image of $g_0\in G$.

## Sources

- Mathlib, [`HNNExtension.NormalWord.equiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/HNNExtension.lean#L582 "HNNExtension.NormalWord.equiv"), for the normal words [`HNNExtension.NormalWord`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/HNNExtension.lean#L224 "HNNExtension.NormalWord") over a choice of representatives [`HNNExtension.NormalWord.TransversalPair`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/HNNExtension.lean#L184 "HNNExtension.NormalWord.TransversalPair") and their products [`HNNExtension.NormalWord.ReducedWord.prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/HNNExtension.lean#L216 "HNNExtension.NormalWord.ReducedWord.prod").
