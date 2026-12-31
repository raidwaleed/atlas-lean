# One quartet per internal edge with consistent representatives determines a binary tree

Let $T$ be an [unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) on a set $X$ with $n\ge4$ leaves. A *branch* of $T$ is a pair $(f,r)$ of an edge $f=\{s,r\}$ and one of its endpoints $r$; its leaf set $L(f,r)$ is the set of the leaves in the component of $T-f$ that contains $r$. If $r$ is not a leaf, the *children* of $(f,r)$ are the two branches $(f',r')$ and $(f'',r'')$ for the other two edges $f'=\{r,r'\}$ and $f''=\{r,r''\}$ at $r$, and $L(f,r)$ is the disjoint union of their leaf sets.

A *consistent choice of representatives* assigns to every branch $(f,r)$ a leaf $\rho(f,r)\in L(f,r)$ such that $\rho(f,r)\in\{\rho(f',r'),\rho(f'',r'')\}$ whenever $r$ is not a leaf. For an internal edge $e=\{u,v\}$ let $u_1,u_2$ be the other neighbours of $u$, $v_1,v_2$ those of $v$, and let $q_e$ be the quartet

$$
\rho(\{u,u_1\},u_1)\,\rho(\{u,u_2\},u_2)\;\big|\;\rho(\{v,v_1\},v_1)\,\rho(\{v,v_2\},v_2).
$$

**Theorem.** If an unrooted binary phylogenetic tree $T'$ on $X$ [displays](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/displays-quartet.md) $q_e$ for every internal edge $e$ of $T$, then $T'$ is [isomorphic](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/iso.md) to $T$.

There are $n-3$ internal edges, so $n-3$ quartets suffice. For a leaf $r$ the condition forces $\rho(f,r)=r$.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [Tree displaying a quartet](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/displays-quartet.md)
- [Isomorphism of unrooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/iso.md)

## Proof depends on

- [Unique paths in a tree](../../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/exists-unique-path.md), for the paths between leaves and for the descent from a branch to a leaf

## Expansion

- Source check: find the statement in a textbook on phylogenetic combinatorics, for sets of quartets that distinguish every internal edge, and cite it with an exact locator.

## Sources

- The statement in this form and its proof are derived here.
