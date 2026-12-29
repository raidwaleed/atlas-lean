# Harish-Chandra modules for compact connected K

Let $K$ be a compact connected Lie group and $\mathfrak{g}$ a finite-dimensional real Lie algebra containing
$\mathfrak{k} = \operatorname{Lie}(K)$ as a Lie subalgebra. Suppose the adjoint action of $\mathfrak{k}$ on $\mathfrak{g}$ integrates
to $K$. Let $V$ be a $(\mathfrak{g}, K)$-module for this Harish-Chandra pair. Write $U(\mathfrak{g})$ for the universal
enveloping algebra with scalars extended to $\mathbb{C}$, acting on $V$ via its $\mathfrak{g}$-action.

The module $V$ is a **Harish-Chandra module** if it satisfies both conditions:

1. It is admissible: each irreducible finite-dimensional continuous complex representation of $K$ occurs in $V$
   with finite multiplicity.
2. It is finitely generated over $U(\mathfrak{g})$: there is a finite set $S \subseteq V$ such that
   $V = \sum_{v \in S} U(\mathfrak{g})v$.

See also [Harish-Chandra modules for real reductive groups](harish-chandra-modules.md) for the definition
using finiteness under the centre of the enveloping algebra.

## Expansion

The remaining prerequisite is the extension of a Lie algebra representation to a module over the universal
enveloping algebra.

## Depends on

- [(g, K)-modules for a Harish-Chandra pair](g-k-module-for-a-compatible-pair.md)
- [Admissibility of a (g, K)-module](admissible-g-k-module.md)
- [Universal enveloping algebra of a Lie algebra](../../../Algebra/nonassociative-algebras/universal-enveloping-algebra.md)
- [Finitely generated module](../../../RingTheory/modules/finitely-generated-module.md)

## Proof depends on

None.

## Sources

- P. Etingof, *Representations of Lie groups*, lecture notes, arXiv:2401.01446v3 (2026), §5.2,
  Definition 5.7(ii)–(iii), p. 31.
