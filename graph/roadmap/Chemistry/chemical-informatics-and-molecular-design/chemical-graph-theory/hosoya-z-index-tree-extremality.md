# Hosoya's $Z$-index tree extremality theorem

Among trees with $n$ vertices, the Hosoya index (the total number of matchings, the empty one included) is minimized exactly by the star, with value $n$, and maximized exactly by the path, with value the Fibonacci number $F_{n+1}$.

For a finite simple graph $G$ let $m(G,k)$ be the number of $k$-matchings (sets of $k$ pairwise disjoint edges), with $m(G,0)=1$, and let $Z(G)=\sum_{k\ge0}m(G,k)$ be the Hosoya index. Let $F_1=F_2=1$, $F_{j+1}=F_j+F_{j-1}$ for $j\ge2$. For every tree $T$ on $n\ge1$ vertices,

$$n\le Z(T)\le F_{n+1}.$$

Let $K_{1,n-1}$ be the star and $P_n$ the path on $n$ vertices. For $n\ge4$, equality on the left holds iff $T\cong K_{1,n-1}$ and on the right iff $T\cong P_n$. For $n\le3$ there is exactly one tree up to isomorphism, the star and the path coincide, and both bounds are equalities (with $Z=1,2,3$ for $n=1,2,3$).

## Remarks

The source's claims beyond the statement above. The star and the path attain the bounds for every $n\ge1$:

$$Z(K_{1,n-1})=n,\qquad Z(P_n)=F_{n+1}.$$

Derived here from the statement: for $n\ge4$ these are the two equality cases with $T=K_{1,n-1}$ and $T=P_n$, and for $n\le3$ both bounds are equalities.

Hosoya introduced $Z$ to characterize branching in saturated hydrocarbon isomers; for a tree, $Z$ is the sum of absolute values of coefficients of its characteristic polynomial, because the latter equals the [matching polynomial](../../../GraphTheory/algebraic-graph-theory/graph-spectra/interlacing-families-and-ramanujan-lifts/matching-polynomial-of-a-graph.md). The same extremal trees occur for the energy of trees.

## Proof sketch

Lower bound: $m(T,1)=n-1$, so $Z(T)\ge n$, with equality iff $T$ has no two disjoint edges, i.e. all edges share a vertex, i.e. $T$ is a star. Upper bound: prove the stronger claim that every forest $H$ on $k\ge0$ vertices has $Z(H)\le F_{k+1}$, with equality iff $H$ is a path (or $k\le1$). Use the edge recursion $Z(G)=Z(G-e)+Z(G-u-v)$ for $e=uv$; for a leaf $v$ with neighbour $u$, $Z(H)=Z(H-v)+Z(H-u-v)\le F_k+F_{k-1}=F_{k+1}$ by induction, and an edgeless forest has $Z=1$. For a path both terms attain their bounds. Conversely, equality needs $H-v$ and $H-u-v$ to be paths, or to have at most one vertex; removing an interior vertex of a path leaves two nonempty paths, which is strict because $Z$ is multiplicative over components and $F_{a+b+1}=F_{a+1}F_{b+1}+F_aF_b$, so $u$ is an end and $H$ is a path.

The proof uses [The matching polynomial of a graph](../../../GraphTheory/algebraic-graph-theory/graph-spectra/interlacing-families-and-ramanujan-lifts/matching-polynomial-of-a-graph.md).

## Sources

- Haruo Hosoya, *Topological Index. A Newly Proposed Quantity Characterizing the Topological Nature of Structural Isomers of Saturated Hydrocarbons*, Bulletin of the Chemical Society of Japan 44(9) (1971) 2332–2339. <https://doi.org/10.1246/bcsj.44.2332>
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986, Ch. 11, *Topological Indices*, Sect. 11.2, pp. 123–134. <https://doi.org/10.1007/978-3-642-70982-1>
