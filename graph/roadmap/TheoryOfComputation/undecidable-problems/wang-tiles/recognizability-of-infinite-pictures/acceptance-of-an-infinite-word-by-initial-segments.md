# Acceptance of an infinite word by a Turing machine through initial segments

Let $\Sigma=\{a,b\}$ and let $M_z$ and $L(M_z)\subseteq\Sigma^\omega$ be as on the page on [Turing machines accepting infinite words](turing-machines-on-infinite-words.md). For an infinite sequence $h$ write $h\upharpoonright k$ for the finite sequence of its first $k$ values.

There is a decidable relation $S(z,s,t)$ between a natural number $z$, a finite word $s$ over $\Sigma$ and a finite sequence $t$ of natural numbers of the same length such that for all $z\in\mathbb N$ and $\sigma\in\Sigma^\omega$

$$
\sigma\in L(M_z)\iff\text{there is }c\colon\mathbb N\to\mathbb N\text{ with }S(z,\sigma\upharpoonright k,c\upharpoonright k)\text{ for all }k\ge0 .
$$

The function $c$ codes the transitions of a run, for each cell a time at which the head is at this cell or to the right of it, and for each cell a time after which the head never returns to it.

## Depends on

- [Nondeterministic Turing machines accepting infinite words](turing-machines-on-infinite-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
