# Minimal critical siphons are drainable or self-replicable in networks with nonnegative complexes

Let $G$ be a reaction network with a finite set $S$ of species and finitely many reactions $y_r \to y'_r$, whose complexes $y_r, y'_r$ are vectors in $\mathbb{R}^S$ with nonnegative coordinates (a *positive* network). Reactions may be repeated, and reactions $y \to y$ are allowed. A complex contains a species when the coefficient of the species in it is nonzero. The network is *consistent* when $\sum_r v_r (y'_r - y_r) = 0$ for some numbers $v_r > 0$.

A *dilution* of a reaction $y_r \to y'_r$ is a step $y_r + w \to y'_r + w$ with $w \in \mathbb{R}^S$, $w \ge 0$. A *reaction pathway* from $y$ to $y'$ is a finite sequence of dilutions, possibly empty, that leads from $y$ to $y'$. A set $T \subseteq S$ is called

- a *siphon* when every reaction whose product complex contains a species of $T$ has a reactant complex that contains a species of $T$;
- *critical* when no nonzero vector $w \ge 0$ that is orthogonal to all reaction vectors $y'_r - y_r$ has its support in $T$;
- a *minimal critical siphon* when it is a nonempty critical siphon and no nonempty critical siphon is a proper subset of it;
- *self-replicable* or *autocatalytic* when some reaction pathway from $y$ to $y'$ has $(y' - y)_i > 0$ for all $i \in T$;
- *drainable* when some reaction pathway from $y$ to $y'$ has $(y' - y)_i < 0$ for all $i \in T$.

Then for every $T \subseteq S$:

1. if $T$ is drainable or self-replicable, then $T$ is critical;
2. if $T$ is a minimal critical siphon, then $T$ is drainable or self-replicable;
3. if $G$ is consistent, then $T$ is critical if and only if it is drainable, and drainable if and only if it is self-replicable.

See [Equivalent forms of criticality of a set of species](equivalent-forms-of-criticality.md) for the notion of a critical set, [Persistence of reaction networks without drainable siphons](persistence-without-drainable-siphons.md) for the mass-action dynamics, and [Strict catalysis and self-replicable siphons](strict-catalysis-from-self-replicable-siphons.md) for the relation to catalysis.

## Remarks

The empty set is critical, drainable and self-replicable, so for $T = \emptyset$ parts 1 and 3 are trivial, and part 2 does not apply. This is not part of the formal statement.

## Proof sketch

A pathway from $y$ to $y'$ makes $y' - y$ a sum of reaction vectors. Conversely, because $G$ is positive, every combination of the reaction vectors with nonnegative integer coefficients is the change $y' - y$ along some pathway, and a combination with nonnegative real coefficients that is positive (or negative) on $T$ can be replaced by one with integer coefficients that is so too.

1. A vector $w \ge 0$, $w \ne 0$, with support in $T$ that is orthogonal to the reaction vectors has $w \cdot (y' - y) = 0$ for every pathway, which is impossible when $y' - y$ is positive on $T$ or negative on $T$.
2. Suppose that the minimal critical siphon $T$ is neither. Separating the cone of the reaction vectors from the vectors that are positive on $T$ gives a nonzero $x \ge 0$ with support in $T$ and $x \cdot (y'_r - y_r) \le 0$ for all $r$; in the same way there is a nonzero $u \ge 0$ with support in $T$ and $u \cdot (y'_r - y_r) \ge 0$ for all $r$. The support of a nonzero $z \ge 0$ with support in $T$ and $z \cdot (y'_r - y_r) \le 0$ for all $r$ is a siphon, and it is critical as a subset of $T$, so it is all of $T$. Let $\sigma$ be the largest number with $x - \sigma u \ge 0$. The vector $z = x - \sigma u$ satisfies the same inequalities and vanishes at some species of $T$, so $z = 0$. Then $x = \sigma u$ is orthogonal to all reaction vectors, against the criticality of $T$.
3. If $T$ is critical but not self-replicable, there is an $x$ as in 2. With $v$ from the consistency of $G$, $\sum_r v_r\, x \cdot (y'_r - y_r) = 0$ is a sum of terms $\le 0$, so $x$ is orthogonal to all reaction vectors, a contradiction. The same argument with the opposite sign shows that $T$ is drainable. The converse implications are 1.

## Sources

- Abhishek Deshpande and Manoj Gopalkrishnan, "Autocatalysis in Reaction Networks", Bulletin of Mathematical Biology 76 (2014), 2570–2595, <https://doi.org/10.1007/s11538-014-0024-x>; numbering as in arXiv:1309.3957: Definition 3.1 and Theorems 4.9 and 5.3.

## Related topics

- [Critical siphon](../catalysis-and-critical-siphons-in-reaction-networks/is-critical-siphon.md)
- [Siphon criterion for persistence](../../siphon-persistence/is-persistent-of-siphon.md)
