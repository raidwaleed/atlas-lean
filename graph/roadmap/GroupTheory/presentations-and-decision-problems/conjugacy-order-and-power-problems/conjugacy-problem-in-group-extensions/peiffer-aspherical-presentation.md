# Peiffer asphericity of a finite presentation

Let $F$ be the [free group](../../../free-groups/free-group.md) of reduced words on a set of letters and their inverses, and let $R_1,\ldots,R_m$, where $m\ge 0$, be a list of elements of $F$, the relators. The presentation with these letters and relators presents the quotient of $F$ by the smallest [normal subgroup](../../../group-basics/normal-subgroup.md) containing $R_1,\ldots,R_m$. The set of letters may be empty or infinite; if it is finite, this is a finite presentation.

The *allowed terms* are the conjugates $g^{-1}R_jg$ and $g^{-1}R_j^{-1}g$ with $g\in F$ and $1\le j\le m$. An *identity among the relators* is a finite sequence of allowed terms whose product in order is the identity; the empty sequence is allowed.

A *Peiffer move* changes a finite sequence of elements of $F$ in one of three ways:

- it replaces adjacent terms $(s,t)$ by $(t,t^{-1}st)$;
- it deletes adjacent terms $(s,t)$ with $st=1$;
- it inserts, at any position, a pair $(s,t)$ of allowed terms with $st=1$.

The presentation is *Peiffer aspherical* if every identity among its relators can be changed into the empty sequence by finitely many Peiffer moves.

## Sources

- O. Bogopolski and E. Ventura, "A recursive presentation for Mihailova's subgroup", Groups, Geometry, and Dynamics 4 (2010), no. 3, 407–417, doi:10.4171/GGD/88; arXiv:0810.0690v1, Section 2, pp. 2–3, Definition 2.1 and the preceding definitions of identities and moves.
