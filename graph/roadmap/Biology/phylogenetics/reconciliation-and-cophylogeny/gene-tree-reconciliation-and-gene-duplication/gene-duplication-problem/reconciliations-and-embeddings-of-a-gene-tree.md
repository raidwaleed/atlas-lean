# Reconciliations and embeddings of a gene tree into a species tree

Let $G$ be a finite rooted binary gene tree and $S$ a finite rooted binary species tree, with a labelling of the leaves of $G$ by leaves of $S$. Consider the reconciliations $\langle m,\Sigma\rangle$ of $G$ and $S$, in the sense of [Poisson maximum likelihood reconciliation](poisson-maximum-likelihood-reconciliation.md), for which no child $g'$ of a vertex $g\in\Sigma$ has $m(g')=m(g)$. They correspond one-to-one with the embeddings of $G$ into $S$ by duplications, speciations and losses that contain neither

- a duplication followed immediately by the loss of one of the two copies, nor
- a gene that is lost in all descendants of a speciation.

These are the events that leave no trace in $G$.

## Remarks

The condition is needed. For $G=((a,a),b)$ and $S=(a,b)$, let $m$ map both internal vertices of $G$ to the root of $S$ and let $\Sigma$ contain the root of $G$. This is a reconciliation, but the duplication would have to precede the speciation of its parent. This is not part of the formal statement.

## Depends on

- [Poisson maximum likelihood reconciliation](poisson-maximum-likelihood-reconciliation.md): the reconciliations $\langle m,\Sigma\rangle$.
- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

None.

## Expansion

1. Source check: Compare the correspondence and the added condition on the children of speciations with Definitions 1–3 of the source, and give the place.
2. To do: Define the embeddings of a gene tree.

## Sources

- P. Górecki, G. J. Burleigh, O. Eulenstein, "Maximum likelihood models and algorithms for gene tree evolution with duplications and losses", BMC Bioinformatics 12 (Suppl 1): S15 (2011), Definitions 1–3, <https://doi.org/10.1186/1471-2105-12-s1-s15>, PMCID PMC3044269 (not read; unverified).
