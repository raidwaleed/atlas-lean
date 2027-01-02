# Unique derived factorization out of the localization telescope

Let $R$ be a commutative algebra over the sphere spectrum. Let $M$ and
$N$ have the homotopy type of cell $R$-modules. For a set $X$ of
homogeneous classes in $\pi_*R$, suppose that the action
$\Sigma^d N\xrightarrow{x}N$ is an equivalence for every $x\in X$ of
degree $d\in\mathbb Z$.

Choose a sequence $y_1,y_2,\ldots$ of finite products from $X$, allowing
repetitions and the empty product. Each term must divide the next and
every finite product must divide some term. Here $z$ divides $w$ if
$w=zv$ for some such product $v$.
Form the telescope $M[X^{-1}]$ of the resulting suspended actions and let
$\lambda_M:M\to M[X^{-1}]$ be its initial-stage map. In the derived
category $\mathcal D_R$, precomposition with $\lambda_M$ gives a bijection

$$
\mathcal D_R(M[X^{-1}],N)\longrightarrow\mathcal D_R(M,N),\qquad
b\longmapsto b\circ\lambda_M.
$$

Thus for every $a:M\to N$ there is a unique morphism
$\widetilde a:M[X^{-1}]\to N$ with $\widetilde a\circ\lambda_M=a$
in $\mathcal D_R$. Uniqueness concerns morphisms in this category,
not their representatives.

## Depends on

- [The telescope of suspended coefficient actions](module-telescope.md)
- [Derived mapping objects and stable invariants](../derived-mappings.md)

## Proof depends on

- [Shifted mapping towers for an invertible coefficient action](shifted-mapping-towers-for-an-invertible-coefficient-action.md)
- [Stable exactness and long exact sequences](../stable-exactness.md)
- [Mittag-Leffler towers have vanishing first derived limit](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md)

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=107),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  V, Lemma 1.13 and proof, p. 94; conventions, pp. 91–92 (not read; unverified).
  This credit is for the localization conventions only. The factorization
  lemma is derived here.
