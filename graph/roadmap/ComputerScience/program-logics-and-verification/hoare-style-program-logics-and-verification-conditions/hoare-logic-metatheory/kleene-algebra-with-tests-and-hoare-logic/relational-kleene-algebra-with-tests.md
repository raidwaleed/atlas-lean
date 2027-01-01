# Relational Kleene algebra with tests

Let $X$ be a set. The *relational Kleene algebra with tests* on $X$ is the following [Kleene algebra with tests](kleene-algebras-with-tests.md) $(K,B)$. The elements of $K$ are all binary relations on $X$, that is, all subsets of $X\times X$, with the operations

- $R+S=R\cup S$ and $0=\emptyset$;
- $RS=\{(x,z) : (x,y)\in R \text{ and } (y,z)\in S \text{ for some } y\in X\}$ and $1=\{(x,x) : x\in X\}$;
- $R^\ast$, the reflexive transitive closure of $R$: $(x,y)\in R^\ast$ if $y$ is reached from $x$ by finitely many steps in $R$, possibly none.

The order $R\le S$ is inclusion. The Boolean algebra $B$ consists of all subsets $P$ of $X$, with union, intersection and complement in $X$, and $P$ counts as the element $\{(x,x) : x\in P\}$ of $K$, its [diagonal test relation](../../kleene-algebra-with-tests/test-set.md). So the tests are the subsets of the identity relation, and the complement of a test is its complement within the identity relation.

## Remarks

In a *relational model* $K$ consists of binary relations on a set, with union, relational composition, reflexive transitive closure, the empty relation and the identity, and the tests are subsets of the identity.

Not from the source: these words also allow a family $K$ of some of the binary relations on the set, and a family of some of the tests, that are closed under the operations.

## Sources

- D. Kozen, "On Hoare logic and Kleene algebra with tests", *ACM Transactions on Computational Logic* 1(1), 2000, author copy, Section 2.
