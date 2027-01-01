# Equivalent forms of criticality of a set of species

Let $G$ be a reaction network with a finite set $S$ of species and finitely many reactions $y_r \to y'_r$, whose complexes $y_r, y'_r$ are vectors in $\mathbb{R}^S$; negative coordinates are allowed. Let $H \subseteq \mathbb{R}^S$ be the span of the reaction vectors $y'_r - y_r$. For every set $T \subseteq S$ the following are equivalent:

1. $T$ is *critical*: no nonzero vector $w \in \mathbb{R}^S$ with $w \ge 0$ that is orthogonal to $H$ has its support in $T$;
2. the only vector $v \in \mathbb{R}^T$ with $v \ge 0$ and $\sum_{i \in T} (y'_r - y_r)_i\, v_i = 0$ for every reaction $r$ is $v = 0$;
3. there are a vector $z \in \mathbb{R}^S$ with $z \ge 0$ and $z_s = 0$ exactly for the $s \in T$, and an $h \in H$, such that all coordinates of $z + h$ are positive.

See [Minimal critical siphons are drainable or self-replicable in networks with nonnegative complexes](minimal-critical-siphons-are-drainable-or-self-replicable.md) for critical sets of a positive network.

## Remarks

In condition 3, the point $z$ lies on the boundary of the nonnegative orthant when $T$ is nonempty, and its [stoichiometric compatibility class](../../stoichiometric-compatibility-class.md) meets the open positive orthant. For $T = \emptyset$ all three conditions hold. These remarks are not part of the formal statement.

## Proof sketch

Extending a vector of $\mathbb{R}^T$ by zero gives the equivalence of 1 and 2. If 3 holds and $w \ge 0$ is orthogonal to $H$ with support in $T$, then $w \cdot (z + h) = 0$, so $w = 0$ because $z + h$ is positive. If 1 holds, a separation argument gives an $h \in H$ that is positive on $T$; then $z$ with $z_s = 0$ on $T$ and $z_s = 1$ elsewhere and a small positive multiple of $h$ satisfy 3.

## Sources

- Abhishek Deshpande and Manoj Gopalkrishnan, "Autocatalysis in Reaction Networks", Bulletin of Mathematical Biology 76 (2014), 2570–2595, <https://doi.org/10.1007/s11538-014-0024-x>; numbering as in arXiv:1309.3957: Definition 3.1 and Theorem 3.7.

## Related topics

- [Critical siphon](../catalysis-and-critical-siphons-in-reaction-networks/is-critical-siphon.md): a nonempty siphon that satisfies condition 3.
