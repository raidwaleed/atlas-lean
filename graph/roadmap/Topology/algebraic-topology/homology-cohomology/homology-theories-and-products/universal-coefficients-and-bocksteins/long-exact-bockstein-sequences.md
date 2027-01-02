# Long exact Bockstein sequences in singular homology and cohomology

Let $0 \to G' \xrightarrow{i} G \xrightarrow{q} G'' \to 0$ be a short exact sequence of abelian groups and let $X$ be a topological space. Write $H_n(X; A)$ and $H^n(X; A)$ for the singular homology and cohomology of $X$ with coefficients in an abelian group $A$; both are $0$ for $n < 0$. The homomorphisms $i$ and $q$ act on the coefficients of chains and on the values of cochains, and induce $i_*$ and $q_*$.

For every integer $n$ there are homomorphisms

$$\beta : H_n(X; G'') \to H_{n-1}(X; G'), \qquad \beta : H^n(X; G'') \to H^{n+1}(X; G'),$$

the *Bockstein homomorphisms* of the sequence, which are given as follows. If $z$ is an $n$-cycle with coefficients in $G''$, choose an $n$-chain $c$ with coefficients in $G$ and $q(c) = z$; then $\partial c = i(y)$ for exactly one chain $y$ with coefficients in $G'$, this $y$ is a cycle, and $\beta([z]) = [y]$. If $\varphi$ is an $n$-cocycle with values in $G''$, choose an $n$-cochain $\psi$ with values in $G$ and $q \circ \psi = \varphi$; then $\delta \psi = i \circ \chi$ for exactly one cochain $\chi$ with values in $G'$, this $\chi$ is a cocycle, and $\beta([\varphi]) = [\chi]$. The classes $[y]$ and $[\chi]$ do not depend on the choices.

The two sequences

$$\cdots \to H_n(X; G') \xrightarrow{i_*} H_n(X; G) \xrightarrow{q_*} H_n(X; G'') \xrightarrow{\beta} H_{n-1}(X; G') \to \cdots$$

and

$$\cdots \to H^n(X; G') \xrightarrow{i_*} H^n(X; G) \xrightarrow{q_*} H^n(X; G'') \xrightarrow{\beta} H^{n+1}(X; G') \to \cdots$$

are exact at every term. The maps $\beta$ are natural in $X$: for every continuous map $f : X \to Y$, $\beta \circ f_* = f_* \circ \beta$ in homology and $\beta \circ f^* = f^* \circ \beta$ in cohomology.

## Expansion

In each degree the chains with coefficients in $A$ are a direct sum of copies of $A$, one for each singular simplex, and the cochains with values in $A$ are a direct product of copies of $A$ over the same simplices. Direct sums and direct products of short exact sequences of abelian groups are exact. So the three chain complexes form a short exact sequence, and the three cochain complexes form one as well. The long exact sequences of these are the two sequences of the statement, with the usual description of the connecting homomorphisms. A continuous map acts on the simplices and commutes with the maps of the coefficients, which gives the naturality. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Spanier for the Bockstein homomorphisms and the exact sequences of a short exact sequence of coefficient groups, compare the statement and the signs with it and give the place.

## Depends on

- [Singular chain complex functor](../../singular-chain-complex-functor.md)
- [Singular homology functor](../../singular-homology-functor.md)
- [Singular cohomology with coefficients in an abelian group](../../singular-cohomology-coefficients.md)
- [Abelian group](../../../../../GroupTheory/group-basics/abelian-group.md)
- [Exact pair of maps and exact sequences of groups](../../../../../Algebra/modules/exact-sequence-groups.md)

## Proof depends on

- [Short exact sequence of chain complexes of $R$-modules](../../../../../Algebra/modules/short-exact-sequence-chain-complexes.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Sources

- E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966 (not read; unverified).
