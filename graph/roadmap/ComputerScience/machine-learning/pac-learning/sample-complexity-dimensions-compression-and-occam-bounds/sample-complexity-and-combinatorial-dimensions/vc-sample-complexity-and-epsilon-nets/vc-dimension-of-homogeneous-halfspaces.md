# VC dimension of homogeneous halfspaces

For every $d \in \mathbb{N}$, the class of the [homogeneous halfspaces](../homogeneous-halfspace-class.md) $x \mapsto [\langle w, x\rangle > 0]$, $w \in \mathbb{R}^d$, on $\mathbb{R}^d$ has finite VC dimension, equal to $d$, and it shatters the standard basis $\{e_1, \dots, e_d\}$ of $\mathbb{R}^d$. For $d = 0$ this set is empty.

Here a class shatters a set $S$ if for every $T \subseteq S$ some halfspace of the class contains the points of $T$ and no other point of $S$, and its VC dimension is the largest size of a finite set that it shatters.

See [VC dimension of the positive sets of a vector space of functions](vc-dimension-of-halfspaces.md) and [VC dimension of affine halfspaces](../vc-dimension-of-affine-halfspaces/halfspace-class-vc-dim.md).

## Proof sketch

The functions $x \mapsto \langle w, x\rangle$ form a vector space of dimension $d$, so [VC dimension of the positive sets of a vector space of functions](vc-dimension-of-halfspaces.md) gives the VC dimension. For $T \subseteq \{e_1, \dots, e_d\}$, the halfspace with $w_i = 1$ if $e_i \in T$ and $w_i = 0$ otherwise contains $e_i$ if and only if $e_i \in T$.

## Sources

- S. Shalev-Shwartz and S. Ben-David, "Understanding Machine Learning: From Theory to Algorithms", Cambridge University Press, 2014, Section 9.1.3, Theorem 9.2 (not read; unverified).
