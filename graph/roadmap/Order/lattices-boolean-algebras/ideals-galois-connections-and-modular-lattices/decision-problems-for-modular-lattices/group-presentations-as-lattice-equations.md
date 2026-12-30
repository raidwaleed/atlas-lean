# Group presentations as conjunctions of lattice equations

From a finite presentation $\langle g_1,\dots,g_k\mid w_1,\dots,w_m\rangle$, $k\ge1$, of a group $\Gamma$ one can compute a finite conjunction $\pi$ of lattice equations in the variables $a_\bot,a_1,\dots,a_4,c_{12},c_{13},c_{14},x_1,\dots,x_k$ which says that

- $\Phi=(a_\bot,a_1,\dots,c_{14})$ is a [von Neumann $4$-frame](von-neumann-frame.md);
- $x_1,\dots,x_k$ belong to the [group $G(\Phi)$ of the frame](group-of-a-four-frame.md), and $w_1,\dots,w_m$ take the value $c_{12}$, the unit of this group, for $g_r=x_r$;
- $c_{12}\wedge x_1\wedge\dots\wedge x_k=a_\bot$.

It has the following properties.

1. Suppose that a [modular lattice](../modularity-of-a-lattice/modular-lattice.md) $L$ has a solution of $\pi$ in which the variables do not all have the same value. Then $\Gamma$ is not trivial, and if $L$ is finite, then $\Gamma$ has a non-trivial finite quotient.
2. Let $Q$ be a non-trivial quotient of $\Gamma$ and $F$ a division ring. If $Q$ is finite, suppose that the characteristic of $F$ does not divide $|Q|$, and let $V$ be an $F$-vector space of dimension $4(|Q|-1)$. If $Q$ is infinite, let $V$ be any $F$-vector space of infinite dimension. Then the lattice $\mathrm L(V)$ of the subspaces of $V$ has a solution of $\pi$ with $a_\bot=0$ and $a_1\vee a_2\vee a_3\vee a_4=V$.

The third condition excludes solutions that come from the trivial group: if all $x_r$ equal $c_{12}$, it says $c_{12}=a_\bot$, and the frame collapses to one element.

## Depends on

- [Modular lattice](../modularity-of-a-lattice/modular-lattice.md)
- [Von Neumann frames in modular lattices](von-neumann-frame.md)
- [The group of a 4-frame in a modular lattice](group-of-a-four-frame.md)

## Proof depends on

- [The group of a 4-frame in a modular lattice](group-of-a-four-frame.md), its assertions 2 and 3 and its last paragraph
- [The general linear group as the group of a frame of subspaces](general-linear-group-as-the-group-of-a-frame.md), for item 2

## Expansion

A good expansion gives a page for the action of $Q$ from the left on the vectors of coefficient sum $0$ in the group algebra $F[Q]$, for finite $Q$, or on sums of copies of $F[Q]$, for infinite $Q$, which has no fixed vector except $0$.

## Sources

- C. Herrmann, Y. Tsukamoto and M. Ziegler, "On the consistency problem for modular lattices and related structures", *International Journal of Algebra and Computation* 26(8), 2016, pp. 1573–1595, <https://doi.org/10.1142/S0218196716500697>, in the numbering of arXiv:1607.03315v1, Section 4, Lemma 7, for an encoding of this kind (not read; unverified). The form given here and its proof are derived here.
