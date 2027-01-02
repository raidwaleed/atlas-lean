# Principal parts of a line bundle on a smooth scheme

Let $X \to S$ be a morphism of schemes that is smooth of relative dimension $d \ge 0$, with sheaf of relative differentials $\Omega_{X/S}$, and let $L$ be an invertible $\mathcal O_X$-module. Let $p_1, p_2$ be the two projections of $X \times_S X$ to $X$. The diagonal is a closed subscheme of an open subscheme $W$ of $X \times_S X$; let $J \subseteq \mathcal O_W$ be its ideal sheaf. For an integer $n \ge 0$ the sheaf of principal parts of order $n$ of $L$ is

$$
\mathcal P^n(L) = p_{1*} \bigl( (\mathcal O_W / J^{n+1}) \otimes p_2^* L \bigr).
$$

It is an $\mathcal O_X$-module through the first projection. The jet map $j^n \colon L \to \mathcal P^n(L)$ sends a section $s$ to the class of $1 \otimes p_2^* s$; it is additive, but in general not $\mathcal O_X$-linear.

1. $\mathcal P^0(L) = L$, and for $n \ge 1$ there is an exact sequence of $\mathcal O_X$-modules

    $$
    0 \longrightarrow \operatorname{Sym}^n(\Omega_{X/S}) \otimes L \longrightarrow \mathcal P^n(L) \longrightarrow \mathcal P^{n-1}(L) \longrightarrow 0,
    $$

    in which the map on the right is the reduction modulo $J^n$.
2. $\mathcal P^n(L)$ is locally free of rank $\binom{n + d}{n}$.
3. If $S$ is the spectrum of a field $k$ and $x \in X(k)$ is a rational point with maximal ideal $\mathfrak m_x \subset \mathcal O_{X,x}$, then the fibre of $\mathcal P^n(L)$ at $x$ is canonically isomorphic to $L_x / \mathfrak m_x^{n+1} L_x$, and for a section $s$ of $L$ near $x$ the value of $j^n(s)$ at $x$ corresponds to the class of $s$.

## Expansion

The assertions are local, so one may assume that $L$ is trivial and that there is an étale morphism from $X$ to the affine space of dimension $d$ over $S$, with coordinate functions $x_1, \dots, x_d$ on $X$. Put $\xi_i = p_2^* x_i - p_1^* x_i$. By the lifting property of étale morphisms the thickening of the diagonal defined by $J^{n+1}$ is isomorphic to the corresponding thickening of a section of the affine space of dimension $d$ over $X$. So $\mathcal O_W / J^{n+1}$ is a free module over $\mathcal O_X$ on the monomials of degree at most $n$ in $\xi_1, \dots, \xi_d$, and $J^n / J^{n+1}$ is free on those of degree $n$, which gives the first two assertions, as $J / J^2 = \Omega_{X/S}$. For the third, the restriction of $\mathcal O_W / J^{n+1}$ to the slice $W \cap (\{x\} \times X)$ is supported at $x$, with the stalk $\mathcal O_{X,x} / \mathfrak m_x^{n+1}$ there, and the tensor product with $L_x$ gives the fibre. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the fourth part of the fourth chapter of Grothendieck's treatise for the sheaves of principal parts and their graded pieces on a smooth scheme, compare the statement with it and give the place.

## Depends on

- [Smooth morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Sheaf of relative Kähler differential forms and its universal derivation](../../schemes-and-morphisms/sheaves-of-modules-on-schemes/differential-forms-on-schemes/d0.md)
- [The diagonal quotient defining principal parts](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/differential-operators-and-principal-parts/diagonal-quotient.md), for the affine case of the definition

## Proof depends on

- [Étale lifting across a nilpotent closed immersion](../../schemes-and-morphisms/properties-of-morphisms/exists-unique-comp-eq-of-is-nilpotent-ke.md)

## Sources

- A. Grothendieck, [*Éléments de géométrie algébrique IV, quatrième partie*](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Publications Mathématiques de l’IHÉS 32 (1967) (not read; unverified).
