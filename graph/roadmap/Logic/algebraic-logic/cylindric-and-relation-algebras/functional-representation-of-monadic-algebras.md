# Halmos's functional representation of monadic algebras

A *monadic algebra* is a [Boolean algebra](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md) $A$, with join $\vee$, meet $\wedge$, complement $'$, least element $0$ and greatest element $1$, together with a map $\exists \colon A \to A$ such that, for all $p, q \in A$,

$$\exists 0 = 0, \qquad p \le \exists p, \qquad \exists (p \wedge \exists q) = \exists p \wedge \exists q.$$

Let $B$ be a Boolean algebra and $X$ a nonempty set. The set $B^X$ of all functions from $X$ to $B$ is a Boolean algebra with the pointwise operations. A *functional monadic algebra* with values in $B$ and domain $X$ is a Boolean subalgebra $A'$ of $B^X$ such that, for every $p \in A'$, the set $\{ p(x) : x \in X \}$ has a least upper bound in $B$ and the constant function on $X$ with this value belongs to $A'$; the map $\exists$ of $A'$ sends $p$ to this constant function.

For every monadic algebra $A$ there are a Boolean algebra $B$, a nonempty set $X$ and a functional monadic algebra $A'$ with values in $B$ and domain $X$ such that $A$ is isomorphic to $A'$, by a bijection that preserves $\vee$, $\wedge$, $'$, $0$, $1$ and $\exists$. Moreover, they can be chosen such that for every $p \in A'$ there is $x \in X$ for which $p(x)$ is the least upper bound of $\{ p(y) : y \in X \}$.

## Expansion

The range $A_0$ of $\exists$ is a Boolean subalgebra of $A$, and $\exists q = q$ for $q \in A_0$. Let $Z$ be the set of all ultrafilters of $A_0$ and let $B$ be the Boolean algebra of all subsets of $Z$. Let $X$ be the set of all maps $x$ that assign to every $z \in Z$ an ultrafilter $x(z)$ of $A$ with $x(z) \cap A_0 = z$. Send $p \in A$ to the function whose value at $x$ is $\{ z \in Z : p \in x(z) \}$. For $z \in Z$, there is an ultrafilter of $A$ that contains $z$ and $p$ if and only if $\exists p \in z$. So the union of the values of this function is $\{ z \in Z : \exists p \in z \}$, one can choose $x$ such that it is the value at $x$, and it is also the value at every point of the function that belongs to $\exists p$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Halmos's article for the theorem that every monadic algebra is isomorphic to a functional monadic algebra, compare the statement with it, in particular the definition of a functional monadic algebra and the clause that the least upper bound is attained, and give the place.

## Depends on

- [Boolean algebra](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md)
- [Isomorphism of Boolean algebras: a bijection preserving join, meet, complement, 0 and 1](../../../Order/lattices-boolean-algebras/boolean-algebra-isomorphism.md)

## Proof depends on

- [Prime ideal theorem for distributive lattices](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/a-prime-ideal-separates-disjoint-ideals-and-filt/prime-ideal-theorem-for-distributive-lattices.md)

## Related topics

- [Stone representation theorem](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/stone-representation-theorem.md)

## Sources

- P. R. Halmos, "Algebraic logic, I. Monadic Boolean algebras", *Compositio Mathematica* 12 (1955), 217–249 (not read; unverified).
- P. R. Halmos, *Algebraic Logic*, Chelsea, 1962 (not read; unverified).
