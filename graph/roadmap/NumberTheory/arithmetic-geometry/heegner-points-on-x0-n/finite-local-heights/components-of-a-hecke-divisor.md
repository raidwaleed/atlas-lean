# Components of a Hecke divisor over the unramified base

Let $N,K,D,H,x,\sigma,m$ satisfy the [Hecke divisor hypotheses](multiplicity-in-a-hecke-divisor.md).
Fix a finite place $v\mid p$ of $H$ and let $W$ be the completion of the maximal unramified extension of
$\mathcal O_{H_v}$. Write $m=p^t r$ with $p\nmid r$. The points $z$ of $T_r x^\sigma$ are rational over
$\operatorname{Frac}(W)$ and are canonical lifts of their reductions.

Suppose $t\ge 1$. In $T_m x^\sigma=\sum_{z\in T_r x^\sigma}T_{p^t}z$, count the points $z$ with their
multiplicities. For each $z$, write $Y(s)$ for the divisor over $W$ formed by a quasi-canonical lift of level
$p^s$ and its conjugates over $\operatorname{Frac}(W)$, using $Y(s)_j$ to index multiple terms at a level.
Then the decomposition for this $z$ is

$$
T_{p^t}z=
\begin{cases}
\displaystyle\sum_{s=0}^t\sum_{j=1}^{t-s+1}Y(s)_j & p\text{ split in }K,\\
\displaystyle\sum_{\substack{0\le s\le t\\s\equiv t\pmod 2}}Y(s) & p\text{ inert in }K,\\
\displaystyle\sum_{s=0}^tY(s) & p\text{ ramified in }K.
\end{cases}
$$

For $s\ge1$ the degrees of the individual terms in these three cases are $p^s-p^{s-1}$, $p^s+p^{s-1}$ and
$p^s$, respectively. Level $s=0$ denotes a canonical lift over $W$.

## Expansion

Give the canonical and quasi-canonical lifting theory used in III §5, including the level attached to a lift
and the ring class extensions over which the points are defined. Separate the orbit and degree counts in
(5.2) from the congruences (5.3)–(5.4) used to compute intersections: for a lift $y$ at $s\ge1$, the
comparison with the canonical lift $y_0$ is $y\equiv y_0\pmod{\pi_y}$ but $y\not\equiv y_0\pmod{\pi_y^2}$,
where $\pi_y$ is a uniformizer of the extension ring $W_y$ of the lift.

In a complex lattice presentation, start with the maximal order ideal $A_0$
and write the lattice after the prime-to-$p$ quotient as $B_0\supseteq A_0$
with $[B_0:A_0]=r$. After scaling, $B=rB_0$ has index $r$ in $A=A_0$
and its multiplier ring has conductor dividing $r$. The level on the
lattice side is the $p$-part $p^s$ of the new conductor. The residue unit
orbits count subgroup labels, not distinct points of the coarse model.

It remains to identify this level with the deformation level and to
justify the local Galois action over $\operatorname{Frac}(W)$, including
how coincident images are counted in each $Y(s)$. The global field of a
$j$-invariant alone does not give this identification. The congruences
in the intersection calculation are separate from the orbit counts.

## Depends on

- [Multiplicity of a Heegner point in a Hecke divisor](multiplicity-in-a-hecke-divisor.md), for the convention for $T_m$ and the CM data
- [The integral moduli model of $X_0(N)$](integral-moduli-model-of-x0-n.md), for the reductions and lifts
- [Decomposition of primes in a quadratic field](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md), for the three cases

## Proof depends on

- [Conductors of quotients by subgroups of prime power order](conductors-of-quotients-by-prime-power-subgroups.md): pass from each subgroup label to its conductor.
- [Residue unit orbits of sublattices of prime power index](residue-unit-orbits-of-prime-power-index.md): count the labels at each level for a fixed occurrence of $z$.
- [Ring class degrees and labelled Hecke terms](ring-class-degrees-and-labelled-hecke-terms.md): distinguish the global fields of the $j$-invariants from the fields of the lifts.

The lifting and orbit calculations are the inputs in III §5 described under Expansion.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  III, p. 252 for $W$ and the restriction on $m$; III §5, the discussion preceding (5.1), the decomposition
  (5.2) and the discussion through (5.4), pp. 258–259.
