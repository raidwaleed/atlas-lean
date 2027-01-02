# An arithmetic lower bound for effectively open Euclidean lattices

For each integer $n\ge1$, let $L_n$ be the inclusion lattice of effectively open subsets of $\mathbb R^n$. Let $\mathcal N=(\mathbb N;P_+,P_\times)$, where $\mathbb N=\{0,1,2,\ldots\}$ and $P_+(a,b,c)$ and $P_\times(a,b,c)$ mean $a+b=c$ and $ab=c$, respectively. For any structure $M$ here, write $\mathrm{FO}(M)$ for the set of natural-number codes of the first-order sentences true in $M$, using a fixed effective coding with a decidable set of sentence codes.

For every integer $n\ge1$,

$$
\mathrm{FO}(\mathcal N)\le_m\mathrm{FO}(L_n),
$$

where $A\le_m B$ means that there exists a total computable function $g:\mathbb N\to\mathbb N$ with $k\in A$ if and only if $g(k)\in B$ for every $k\in\mathbb N$.

## Depends on

- [The lattice of effectively open Euclidean sets](effectively-open-euclidean-lattice.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)

## Proof depends on

- [Arithmetic on finite complements in effectively open Euclidean lattices of dimension at least two](arithmetic-on-finite-complements-in-effectively-open-lattices.md), for $n\ge2$
- [The lattice of computably enumerable sets is interpretable in the effectively open sets of the line](ce-set-lattice-interpreted-in-the-effectively-open-line.md), for $n=1$
- [True arithmetic reduces to the theory of the lattice of computably enumerable sets](true-arithmetic-reduces-to-the-ce-set-lattice.md), for $n=1$

## Expansion

A source check compares the three pages under Proof depends on with the cited source: Section 4.2, proof of the lower bound in Theorem 9, for the two interpretation pages, and Section 1 for the reduction to the theory of the lattice of computably enumerable sets. Their statements are written here; the source's exact forms are to be checked. The argument from these three pages to the statement above is complete.

## Sources

- Oleg Kudinov and Victor Selivanov, "First Order Theories of Some Lattices of Open Sets", <https://arxiv.org/abs/1705.04564v3>: Section 4.2, the lower bound in Theorem 9 and its two dimension cases; Section 1, the stated many-one degree of the theory of the lattice of computably enumerable sets.
