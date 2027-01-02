# A solution of a bordered domino system gives a model of the witness sentence

Let $\mathcal D$ be a [bordered domino system](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) with a solution $\tau$ of width $w$ and height $h$. Let $\mathfrak A_\tau$ be the structure over $\Sigma_{\mathcal D}$ with domain $\{0,\dots,w-1\}\times\{0,\dots,h-1\}$ in which

- $R_h$ holds from $(i,j)$ to $(i+1,j)$ and $R_v$ from $(i,j)$ to $(i,j+1)$, whenever both elements lie in the domain, and at no other pairs; $S_h$ and $S_v$ are the converse relations of $R_h$ and $R_v$;
- $G$ holds everywhere, $O$ exactly at $(0,0)$, and $E_{\leftarrow}$, $E_{\rightarrow}$, $E_{\downarrow}$, $E_{\uparrow}$ exactly where $i=0$, $i=w-1$, $j=0$, $j=h-1$, respectively;
- each tile $s$ holds exactly at the elements $(i,j)$ with $\tau(i,j)=s$.

Then $\mathfrak A_\tau$ satisfies the [sentence](two-variable-sentences-of-a-bordered-domino-system.md) $\varphi_1^{\mathcal D}$ and the [witness sentence](witness-sentence-of-a-finite-grid.md) $\psi_{w,h}$.

## Depends on

- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Two-variable sentences of a bordered domino system](two-variable-sentences-of-a-bordered-domino-system.md)
- [Witness sentence of a finite grid](witness-sentence-of-a-finite-grid.md)
- [Interpreting a first-order language](../../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md), for structures and interpretations

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108); in the numbering of arXiv:1705.10115v1, <https://arxiv.org/abs/1705.10115v1>, Appendix, Lemma 20 and its proof, p. 17 (not read; unverified), for the base construction.

The statement in this form and its proof are derived here.
