# The compactly supported Poitou–Tate pairing for a group of multiplicative type

Let $K$ be a number field with ring of integers $\mathcal O_K$, and let $S$ be a $K$-group of multiplicative type with character module $\widehat S$. For a Galois module $M$ write $\mathrm{D}^j(K,M)$ for the kernel of the localization map $H^j(K,M)\to\prod_v H^j(K_v,M)$, over all places $v$ of $K$.

There is a perfect pairing of finite groups

$$
\langle\ ,\ \rangle_{\mathrm{PT}}:\mathrm{D}^2(K,S)\times\mathrm{D}^1(K,\widehat S)\longrightarrow\mathbb Q/\mathbb Z
$$

given as follows. Let $b\in\mathrm{D}^2(K,S)$ and $a\in\mathrm{D}^1(K,\widehat S)$. Choose a non-empty open subscheme $U\subseteq\operatorname{Spec}\mathcal O_K$ over which $S$ and $\widehat S$ extend to smooth $U$-group schemes $\mathcal S$ and $\widehat{\mathcal S}$, small enough that $b$ lifts to a class $b_U\in H^2(U,\mathcal S)$ and $a$ lifts to a class $a_U\in H^1_c(U,\widehat{\mathcal S})$ of étale cohomology with compact support; the second lift exists because $a$ is locally trivial at every place. Then $\langle b,a\rangle_{\mathrm{PT}}$ is the image of the cup product $b_U\smile a_U\in H^3_c(U,\mathbb G_{m,U})$ under the trace isomorphism $H^3_c(U,\mathbb G_{m,U})\cong\mathbb Q/\mathbb Z$.

## Depends on

- [The type of a torsor under a group of multiplicative type](torsor-character-type.md), for groups of multiplicative type and their character modules
- [Tate–Shafarevich groups of Galois modules](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/tate-shafarevich-groups.md), taking all places

## Remarks

The source's claims beyond the statement above. Harari and Skorobogatov say that they do not know whether this pairing coincides with the one defined by cocycles, and that only its perfectness is used (arXiv:1012.1765v1, p. 18).

## Expansion

Give pages for the steps: $H^2(K,S)$ is the direct limit of the groups $H^2(U,\mathcal S)$; a class of $H^1(U,\widehat{\mathcal S})$ that is locally trivial everywhere comes from compact support; the value does not depend on $U$ or on the lifts; the trace isomorphism; and the finiteness and perfectness, from the Poitou–Tate sequence for two-term complexes of tori.

## Sources

- D. Harari and A. N. Skorobogatov, [*Descent theory for open varieties*](https://arxiv.org/pdf/1012.1765v1), London Mathematical Society Lecture Note Series **405** (2013), 250–279. Locations in arXiv:1012.1765v1: the definition of the pairing and its perfectness, pp. 17–18.
- C. Demarche, *Suites de Poitou–Tate pour les complexes de tores à deux termes*, Int. Math. Res. Not. IMRN, Theorem 5.7, for the perfectness (not read; unverified).
- J. S. Milne, *Étale cohomology*, Princeton University Press, 1980, Lemma III.1.16, for the direct limit (not read; unverified).
- J. S. Milne, *Arithmetic duality theorems*, Academic Press, 1986, Propositions II.2.3 (a) and II.2.6, for the lift to compact support and the trace isomorphism (not read; unverified).
