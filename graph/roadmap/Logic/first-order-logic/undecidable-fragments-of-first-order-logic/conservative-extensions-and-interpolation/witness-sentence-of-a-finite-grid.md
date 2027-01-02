# Witness sentence of a finite grid

Let $\mathcal D$ be a [bordered domino system](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) and $\Sigma_{\mathcal D}$ the signature of its [two-variable sentence](two-variable-sentences-of-a-bordered-domino-system.md) $\varphi_1^{\mathcal D}$, with the binary predicates $R_h, R_v, S_h, S_v$ and the unary predicate $O$ among others. Let $w,h\ge1$ be integers, a width and a height; the letters $h$ and $v$ in $R_h,R_v,S_h,S_v$ are only labels.

**Path formulas.** For each label $\sigma\in\{h,v\}$ put $\lambda^\sigma_0(x)=(x=x)$ and, for $k\ge0$, $\lambda^\sigma_{k+1}(x)=\exists y\,(S_\sigma xy\wedge\lambda^\sigma_k(y))$, where $\lambda^\sigma_k(y)$ is $\lambda^\sigma_k(x)$ with the two variables exchanged. So $\lambda^\sigma_k(x)$ says that an $S_\sigma$-path with $k$ steps starts at $x$.

**Position formulas.** For integers $i,j\ge0$ put

$$
\chi_{i,j}(x)=\lambda^h_i(x)\wedge\neg\lambda^h_{i+1}(x)\wedge\lambda^v_j(x)\wedge\neg\lambda^v_{j+1}(x),
$$

which says that the longest $S_h$-path from $x$ has exactly $i$ steps and the longest $S_v$-path from $x$ exactly $j$ steps. Thus an element satisfies at most one of these formulas.

**Definition.** The *witness sentence* $\psi_{w,h}$ is the conjunction of the following sentences, for all $0\le i<w$ and $0\le j<h$.

1. Origins have position $(0,0)$: $\forall x\,(Ox\to\chi_{0,0}(x))$.
2. A horizontal step raises the first coordinate by one, and there is none from the last column: $\forall x\,\bigl(\chi_{i,j}(x)\to\forall y\,(R_hxy\to\chi_{i+1,j}(y))\bigr)$ if $i+1<w$, and $\forall x\,(\chi_{i,j}(x)\to\neg\exists y\,R_hxy)$ if $i+1=w$.
3. A vertical step raises the second coordinate by one, and there is none from the last row: $\forall x\,\bigl(\chi_{i,j}(x)\to\forall y\,(R_vxy\to\chi_{i,j+1}(y))\bigr)$ if $j+1<h$, and $\forall x\,(\chi_{i,j}(x)\to\neg\exists y\,R_vxy)$ if $j+1=h$.
4. A position is taken at most once: $\forall x\,\forall y\,\bigl((\chi_{i,j}(x)\wedge\chi_{i,j}(y))\to x=y\bigr)$.

It uses only the variables $x$ and $y$ and the predicates $O,R_h,R_v,S_h,S_v$, so it is a sentence of [two-variable logic](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md) over $\Sigma_{\mathcal D}$. It depends on $w$ and $h$ but not on the tiles.

## Depends on

- [Two-variable sentences of a bordered domino system](two-variable-sentences-of-a-bordered-domino-system.md), for the signature $\Sigma_{\mathcal D}$
- [Two-variable logic and its counting extension](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md)

## Proof depends on

None.

## Expansion

Compare the sentence with the one in the proof cited below.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108); in the numbering of arXiv:1705.10115v1, <https://arxiv.org/abs/1705.10115v1>, Appendix, Lemma 20 and its proof, p. 17 (not read; unverified), for the base construction.

The sentence in this form is defined here.
