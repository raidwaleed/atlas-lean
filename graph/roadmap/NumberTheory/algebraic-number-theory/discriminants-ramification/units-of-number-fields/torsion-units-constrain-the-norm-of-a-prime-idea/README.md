# Torsion units constrain the norm of a prime ideal

Let $K$ be a number field with ring of integers $\mathcal O_K$, and let $w$ be the number of units of finite multiplicative order in that ring. For a nonzero prime ideal $P$ of $\mathcal O_K$ write $q=|\mathcal O_K/P|$. If $q$ is coprime to $w$, then $w\mid q-1$.

## Idea

Reduction places these torsion units inside the multiplicative group of a finite residue field. The coprimality condition prevents distinct torsion units from coalescing on reduction.

## Statements

- [Divisibility after reduction modulo a prime ideal](divisibility-after-reduction-modulo-a-prime-idea.md) — `NumberField.torsionOrder_dvd_absNorm_sub_one`.

## In Mathlib

- [`NumberField.Units.torsionOrder`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/NumberField/Units/Basic.lean#L178 "NumberField.Units.torsionOrder") — order of the torsion subgroup of units.
