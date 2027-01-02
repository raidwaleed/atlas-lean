# The cohomology of a derived limit of complexes

Let $K = (K_n^\bullet)_{n \ge 1}$ be an object of $D(\mathrm{Ab}(\mathbb{N}))$, an inverse system of
complexes of abelian groups, and $R\varprojlim K$ its
[derived limit](derived-limit-on-the-unbounded-derived-category.md). There is a canonical distinguished triangle

$$R\varprojlim K \to \prod_n K_n^\bullet \to \prod_n K_n^\bullet \to R\varprojlim K[1]$$

in $D(\mathrm{Ab})$, and its long exact cohomology sequence breaks up into short exact sequences,
one for each integer $p$:

$$0 \to R^1\varprojlim_n H^{p-1}(K_n^\bullet) \to H^p(R\varprojlim K) \to \varprojlim_n H^p(K_n^\bullet) \to 0.$$

These are the Stacks Project's Lemmas 15.88.9 and 15.88.10.

## Depends on

- [The derived limit on the unbounded derived category](derived-limit-on-the-unbounded-derived-category.md),
  for $R\varprojlim$ on $D(\mathrm{Ab}(\mathbb{N}))$
- [The derived limit of an inverse system of abelian groups is computed by the product complex](derived-limit-computed-by-the-product-complex.md),
  for $R^1\varprojlim$

## Proof depends on

- [Acyclic representatives](derived-limit-on-the-unbounded-derived-category.md), items 2 and 3
  (Stacks Project, Tag 07KW (4) and (5)): a quasi-isomorphism $K \to L$ with
  $R^1\varprojlim_n L_n^p = 0$ in every degree and $\varprojlim_n L_n^\bullet$ representing $R\varprojlim K$.
- [The product complex](derived-limit-computed-by-the-product-complex.md), item 2: for a tower
  $A_n$ with transitions $f_{n+1} \colon A_{n+1} \to A_n$, the difference map
  $(x_n)_n \mapsto (x_n - f_{n+1}(x_{n+1}))_n$ has kernel $\varprojlim_n A_n$ and cokernel
  $R^1\varprojlim_n A_n$. This describes the middle map in degree $p$ for $A_n = L_n^p$ and
  the middle map on cohomology for $A_n = H^p(K_n^\bullet)$.
- [Exactness of products of modules](../../../Algebra/not-yet-classified/module-product-exact/module-product-exact.md),
  for abelian groups viewed as $\mathbb{Z}$-modules.
- [The distinguished triangle of a short exact sequence](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/short-exact-sequences-give-distinguished-triangl/the-distinguished-triangle-of-a-short-exact-sequ.md),
  for the sequence of complexes with degree-$p$ terms
  $0 \to \varprojlim_n L_n^p \to \prod_n L_n^p \to \prod_n L_n^p \to 0$.
- [Exactness of the six-term segments of the long exact homology sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md),
  for cochain complexes in degrees $p-1$ and $p$.

## Sources

- The Stacks Project, Tag 07KX (Lemma 15.88.9) and its proof,
  <https://stacks.math.columbia.edu/tag/07KX>, and Tag 07KY (Lemma 15.88.10) and its proof,
  <https://stacks.math.columbia.edu/tag/07KY>.
