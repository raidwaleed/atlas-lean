# Representation of De Morgan algebras by sets with an involution

A *De Morgan algebra* is an algebra $(D; \wedge, \vee, \sim, 0, 1)$ such that $(D; \wedge, \vee)$ is a distributive lattice with least element $0$ and greatest element $1$, and ${\sim}{\sim} x = x$ and ${\sim}(x \wedge y) = {\sim} x \vee {\sim} y$ for all $x, y \in D$. One-element algebras are allowed.

Let $X$ be a set, which may be empty, and let $g : X \to X$ be a map with $g(g(p)) = p$ for all $p \in X$. For $A \subseteq X$ put

$$
{\sim} A = X \setminus g(A).
$$

With this operation the set $\mathcal{P}(X)$ of all subsets of $X$ is a De Morgan algebra $(\mathcal{P}(X); \cap, \cup, \sim, \varnothing, X)$.

Every De Morgan algebra is isomorphic to a subalgebra of $(\mathcal{P}(X); \cap, \cup, \sim, \varnothing, X)$ for some set $X$ and some map $g$ as above.

## Expansion

As $g$ is a bijection and its own inverse, the two identities for $\sim$ on $\mathcal{P}(X)$ follow from the rules for complements. Let $D$ be a De Morgan algebra, and let $X$ be the set of its prime filters. For a prime filter $P$ let $g(P)$ be the set of all $x \in D$ with ${\sim} x \notin P$. This is again a prime filter, and $g(g(P)) = P$. Send $x \in D$ to the set $\varphi(x)$ of all prime filters that contain $x$. This map respects $\wedge$, $\vee$, $0$ and $1$, and it is injective by the prime ideal theorem. A prime filter $P$ contains ${\sim} x$ if and only if $g(P)$ does not contain $x$, so $\varphi({\sim} x) = X \setminus g(\varphi(x))$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Białynicki-Birula and Rasiowa for the representation of quasi-Boolean algebras, and in the book of Balbes and Dwinger for De Morgan algebras, compare the statement and the definitions with them and give the places.

## Depends on

- [Distributive lattice: a lattice in which x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z) for all x, y, z](../../distributive-lattice.md)
- [Bounded lattice: a lattice with a least element 0 and a greatest element 1](../../bounded-lattice.md)
- [Subdirect products of algebras](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/subdirect-products-of-algebras.md), for subalgebras

## Proof depends on

- [Prime ideal theorem for distributive lattices](../../boolean-and-heyting-algebras/a-prime-ideal-separates-disjoint-ideals-and-filt/prime-ideal-theorem-for-distributive-lattices.md)
- [The power set of a set X is a Boolean algebra under union, intersection and complement relative to X, with 0 = ∅ and 1 = X](../../power-set-boolean-algebra.md)
- [Filter of a lattice: a nonempty up-set closed under binary meets; it is proper if it is not the whole lattice](../../../filters/lattice-filter.md)

## Sources

- A. Białynicki-Birula and H. Rasiowa, *On the representation of quasi-Boolean algebras*, Bulletin de l'Académie Polonaise des Sciences, Classe III 5 (1957), 259–261 (not read; unverified).
- R. Balbes and Ph. Dwinger, *Distributive Lattices*, University of Missouri Press, 1974 (not read; unverified).
