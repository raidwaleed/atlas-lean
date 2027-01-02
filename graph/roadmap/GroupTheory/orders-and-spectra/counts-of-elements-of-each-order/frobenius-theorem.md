# Frobenius's theorem on the number of solutions of $x^n = 1$ in a finite group

Let $G$ be a finite group and let $n \ge 1$ be an integer. Then the number of elements $x \in G$ with $x^n = 1$ is divisible by $\gcd(n, |G|)$, the greatest common divisor of $n$ and the order of $G$.

## Expansion

Since $x^{|G|} = 1$ for all $x \in G$, the equations $x^n = 1$ and $x^{\gcd(n, |G|)} = 1$ have the same solutions, so one may suppose that $n$ divides $|G|$. Use induction on $|G|$ and, for a given $G$, downward induction on $n$, which starts with $n = |G|$. If $n$ is less than $|G|$, choose a prime $p$ such that $np$ divides $|G|$, and write $np = p^e s$, where $p$ does not divide $s$. By induction $np$ divides the number of solutions of $x^{np} = 1$. So it is enough to show that $n = p^{e-1}s$ divides the number of elements of the set $S$ of all $x \in G$ with $x^{np} = 1$ and $x^n \ne 1$. The order of each element of $S$ is divisible by $p^e$, and $S$ contains with $x$ all generators of the cyclic group $\langle x \rangle$. The number of these generators is divisible by $p^{e-1}$, so $p^{e-1}$ divides $|S|$. Each element of $S$ is also in exactly one way a product $yz = zy$, where $y$ has order $p^e$ and $z^s = 1$. Let $C$ be the centralizer of $y$ in $G$. For a given $y$ the elements $z$ correspond to the solutions of $w^s = 1$ in the group $C / \langle y \rangle$: if $u \in C$ and $u^s \in \langle y \rangle$, then there is exactly one $v \in \langle y \rangle$ with $v^s = u^{-s}$, since $p$ does not divide $s$, and $uv$ is the only element $z$ of the coset $u \langle y \rangle$ with $z^s = 1$. So by induction their number is divisible by $\gcd(s, |C / \langle y \rangle|)$. The element $y$ has $[G : C]$ conjugates, and $s$ divides $[G : C] \cdot |C / \langle y \rangle|$. So $s$ divides the number of the products $yz$ in which $y$ is in a given conjugacy class, and $s$ divides $|S|$. Since $p$ does not divide $s$, the claim follows. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Isaacs and Robinson for the theorem of Frobenius, compare the statement with it and give the place.

## Depends on

- [Group](../../group-basics/group.md)
- [Number of elements of a type, with ∞ for infinite types](../../../SetTheory/finite-sets/group-order.md)

## Proof depends on

- [Order of an element of a group](../element-orders/order-of-an-element.md)
- [The integer powers of a group element that equal the identity are the multiples of its order](../element-order-divides-exponent.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md)
- [Elements of a given order in a finite cyclic group](cyclic-order-count.md)
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)
- [Class size times centralizer order, for every group](../../conjugacy-classes/mk-set-of-is-conj-mul-mk-centralizer.md)
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md)

## Related topics

- [Iiyori–Yamaki theorem (Frobenius's conjecture)](frobenius-solutions-subgroup-holds.md)

## Sources

- G. Frobenius, *Verallgemeinerung des Sylow'schen Satzes*, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften zu Berlin (1895), 981–993 (not read; unverified).
- I. M. Isaacs and G. R. Robinson, *On a theorem of Frobenius: solutions of $x^n = 1$ in finite groups*, The American Mathematical Monthly 99 (1992), 352–354 (not read; unverified).
