# The halving count equals the middle switch count

Let $m$ be a positive natural number, set $n=2m$ and $I_n=\{i\in\mathbb N:i<n\}$, and let $P:I_n\to\mathbb R^2$ be generic in the sense of [generic perturbation](generic-perturbation-preserves-planar-halving-count.md). Write $P(i)=(x_i,y_i)$. For $i<j$ in $I_n$, let $s_{ij}=(y_j-y_i)/(x_j-x_i)$, which is defined because the first coordinates are distinct. The count below the line through the pair is the number of labels $\ell\in I_n$ with $y_\ell-s_{ij}x_\ell<y_i-s_{ij}x_i$.

For a natural number $k$, let $S_k(P)$ be the number of pairs $i<j$ with $0<k<n$ and with exactly $k-1$ labels below their line. In particular, $S_k(P)=0$ if $k=0$ or $k\ge n$. If $H(P)$ denotes the planar halving-pair count, then

$$
H(P)=S_m(P).
$$

## Depends on

- [Planar halving-pair count](planar-halving-pair-count.md)
- [Generic perturbation preserves the planar halving count](generic-perturbation-preserves-planar-halving-count.md), for the genericity hypotheses.

## Proof depends on

- [Planar halving-pair count](planar-halving-pair-count.md): the orientation determinant, general position ($D_P(i,j,\ell)\ne0$ for $\ell\notin\{i,j\}$), and, for $n=2m$, $t_n=\lfloor(2m-2)/2\rfloor=m-1$.
- [Generic perturbation preserves the planar halving count](generic-perturbation-preserves-planar-halving-count.md): a generic configuration has distinct first coordinates, so $x_j-x_i\ne0$ and $s_{ij}$ is defined.
- Expanding $\operatorname{orient}$ gives $D_P(i,j,\ell)=(x_j-x_i)(y_\ell-y_i)-(y_j-y_i)(x_\ell-x_i)=(x_j-x_i)\bigl((y_\ell-s_{ij}x_\ell)-(y_i-s_{ij}x_i)\bigr)$, as $y_j-y_i=s_{ij}(x_j-x_i)$ (plain text); a product is positive or negative according to the signs of its factors (Mathlib, `mul_pos_iff`, `mul_neg_iff`).
- The endpoints have $D_P=0$ and are not below the line; the other $2m-2$ labels form $I_n\setminus\{i,j\}$, as $|I_n|=n$ (Mathlib, `Finset.card_range`, `Finset.card_sdiff_of_subset`, `Finset.card_pair_eq_two_iff`), each with $D_P\ne0$, so on this set "not below" is the same as "above" by the nonzero signed height, and a filter and its complement split it (Mathlib, `Finset.card_filter_add_card_filter_not`). The halving predicate and the $S_m$ predicate then agree on every pair $i<j$, so the two filtered counts over the same domain are equal (Mathlib, `Finset.filter_congr`).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here from the linked definitions; see also OpenAI, *Power savings for planar halving lines and k-sets* (2026) (not read; unverified).
- The only source given for this statement is OpenAI's published material (OpenAI, *Power savings for planar halving lines and k-sets*), which we have not read; we have not checked the statement against a source.
