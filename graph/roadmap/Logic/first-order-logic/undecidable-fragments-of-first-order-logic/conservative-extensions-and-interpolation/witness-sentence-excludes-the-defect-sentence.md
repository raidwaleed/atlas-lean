# The witness sentence of a finite grid excludes the defect sentence

Let $\mathcal D$ be a [bordered domino system](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) with [two-variable sentences](two-variable-sentences-of-a-bordered-domino-system.md) $\varphi_1^{\mathcal D}$ and $\varphi_2^{\mathcal D}$, and let $w,h\ge1$ be integers with [witness sentence](witness-sentence-of-a-finite-grid.md) $\psi_{w,h}$.

1. In every structure over $\Sigma_{\mathcal D}$ that satisfies $\varphi_1^{\mathcal D}\wedge\psi_{w,h}$, every $R_h/R_v$-path that starts at an element of $O$ has at most $w+h-2$ steps, and its last element is not an open corner, in the terms of the page on the [defect sentence](defect-sentence-in-an-extension.md).
2. So $\varphi_1^{\mathcal D}\wedge\varphi_2^{\mathcal D}\wedge\psi_{w,h}$ has no model.

Neither item assumes that $\mathcal D$ has a solution.

## Depends on

- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Two-variable sentences of a bordered domino system](two-variable-sentences-of-a-bordered-domino-system.md)
- [Witness sentence of a finite grid](witness-sentence-of-a-finite-grid.md)
- [When the defect sentence holds in an extension of a structure](defect-sentence-in-an-extension.md), for paths and open corners

## Proof depends on

- [When the defect sentence holds in an extension of a structure](defect-sentence-in-an-extension.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108); in the numbering of arXiv:1705.10115v1, <https://arxiv.org/abs/1705.10115v1>, Appendix, Lemma 20 and its proof, p. 17 (not read; unverified), for the base construction.

The statement in this form and its proof are derived here.
