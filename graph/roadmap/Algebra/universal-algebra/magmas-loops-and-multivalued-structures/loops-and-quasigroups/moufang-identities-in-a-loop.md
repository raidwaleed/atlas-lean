# The Moufang identities in a loop

A *loop* is a set $L$ with a binary operation $(x, y) \mapsto xy$ and an element $e \in L$ such that $ex = xe = x$ for every $x \in L$, and such that for all $a, b \in L$ each of the equations $ax = b$ and $ya = b$ has exactly one solution in $L$. A *Moufang loop* is a loop in which the identity (A) below holds for all $x, y, z$.

Let $L$ be a loop. If one of the following four identities holds for all $x, y, z \in L$, then all four of them hold for all $x, y, z \in L$:

$$\text{(A)} \quad z(x(zy)) = ((zx)z)y, \qquad \text{(B)} \quad ((xz)y)z = x(z(yz)),$$

$$\text{(C)} \quad (zx)(yz) = (z(xy))z, \qquad \text{(D)} \quad (zx)(yz) = z((xy)z).$$

## Expansion

Each of (A), (C) and (D) gives $(zx)z = z(xz)$ for all $x$ and $z$, by taking $y = e$ in (A), $x = e$ in (C) and $y = e$ in (D). So (C) and (D) are equivalent. From (A), and also from (C) and (D), one derives that every $z$ has a two-sided inverse $z^{-1}$ with $z^{-1}(zy) = y$ and $(yz)z^{-1} = y$ for all $y$, and then $(xy)^{-1} = y^{-1}x^{-1}$. In (A) one replaces $x$ by $xy$ and $y$ by $(yz)^{-1}$; the right side and the left side become $((z(xy))z)(yz)^{-1}$ and $zx$, which gives (C). In (C) one replaces $x$ by $x(zy)$ and $y$ by $(zy)^{-1}$, which gives (A) in the same way. Taking inverses on both sides of (A) gives (B), with other names for the variables. The converse follows from this if one applies it to the loop with the operation $(x, y) \mapsto yx$, in which (A) is the identity (B) of $L$ and (B) is the identity (A) of $L$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Bruck's book for the definition of Moufang loops and for the equivalence of the Moufang identities, compare the statement with it and give the place.

## Depends on

- [Equational quasigroups](../../../../GroupTheory/varieties-and-equations/varieties-of-groups/varieties-of-quasigroups-isotopic-to-groups/quasigroup-ops.md)

## Proof depends on

None.

## Related topics

- [Chein's construction of Moufang loops from groups](chein-construction-of-moufang-loops.md)

## Sources

- R. H. Bruck, *A Survey of Binary Systems*, Ergebnisse der Mathematik und ihrer Grenzgebiete 20, Springer, 1958 (not read; unverified).
- H. O. Pflugfelder, *Quasigroups and Loops: Introduction*, Sigma Series in Pure Mathematics 7, Heldermann, 1990 (not read; unverified).
