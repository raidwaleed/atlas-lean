# Wegschaider's multivariate creative telescoping algorithm

Wegschaider's algorithm searches structured shift sets in $(S_n, \Delta_{k_1}, \dots, \Delta_{k_d})$ to construct certified multivariate creative-telescoping identities $L(n, S_n) F = \sum_{r=1}^d \Delta_{k_r} G_r$ with rational certificates, often at much lower order than iterated univariate telescoping.

Let $K$ be a field of characteristic $0$ and let $F(n, k_1, \dots, k_d)$ be a multivariate proper hypergeometric term over $K$. Given a finite **structure set** $\mathcal{S} \subset \mathbb{N} \times \mathbb{Z}^d$ and a target recurrence order $I \in \mathbb{N}$, Wegschaider's algorithm searches for polynomials $a_0(n), \dots, a_I(n) \in K[n]$ (not all zero) and rational-in-$n$ coefficients $c_{r, \alpha, \boldsymbol{\beta}}(n) \in K(n)$ such that

$$
\sum_{i=0}^{I} a_i(n)\, F(n + i, \mathbf{k}) = \sum_{r=1}^{d} \Delta_{k_r} \Biggl(\sum_{(\alpha, \boldsymbol{\beta}) \in \mathcal{S}} c_{r, \alpha, \boldsymbol{\beta}}(n)\, F(n + \alpha, \mathbf{k} + \boldsymbol{\beta})\Biggr).
$$

If $F$ is identically zero, every operator $L$ telescopes it with zero certificates. Otherwise, dividing by $F(n, \mathbf{k})$ and equating coefficients of monomials in $\mathbf{k}$ over $K(n)$ reduces certificate discovery to a finite homogeneous linear system over $K(n)$. Only solutions in which some $a_i$ is nonzero count. Enumerating increasing structure sets $\mathcal{S}$ and orders $I$ terminates with a certified multi-index telescoping tuple $(L, G_1, \dots, G_d)$ whenever $F$ has a certificate of the displayed form, whose coefficients $c_{r, \alpha, \boldsymbol{\beta}}$ do not depend on $\mathbf{k}$. The multivariate Wilf–Zeilberger fundamental theorem does not provide such a certificate for every proper hypergeometric term, because its certificates may depend polynomially on $\mathbf{k}$; termination in general needs the ansatz enlarged by such polynomial dependence. Refining $\mathcal{S}$ via parameter-free coefficient specialization preserves exact certificate soundness upon rational-function verification.

## Expansion

A detailed breakdown of Wegschaider's algorithm separates four components:

1. Definition of a finite structure set $\mathcal{S} \subset \mathbb{N} \times \mathbb{Z}^d$ and the induced multivariate delta-ansatz linear system over $K(n)$.
2. Proof of soundness: any solution of the denominator-cleared linear system with some $a_i$ nonzero (for $F = 1$, $a = 0$ and one nonzero constant $c_{r, \alpha, \boldsymbol{\beta}}$ solve the system without giving a telescoper) produces explicit rational certificates $R_1, \dots, R_d \in K(n, \mathbf{k})$ satisfying $L F = \sum_{r=1}^d \Delta_{k_r}(R_r F)$.
3. Proof of completeness and termination under exhaustive structure-set enumeration, for terms that have a certificate of the stated form, or, with the ansatz enlarged by polynomial dependence on $\mathbf{k}$, for all proper hypergeometric terms via reduction to the multivariate Wilf–Zeilberger fundamental theorem.
4. Boundary-shift certificate verification for finite multisum domains (including simplicial domains such as $0 \le k_1 \le k_2 \le n$).

## Depends on

- [Wilf–Zeilberger fundamental theorem for multivariate hypergeometric sums](multivariate-wz-fundamental-theorem/multivariate-wz-fundamental-theorem.md)
- [Zeilberger's fast creative telescoping algorithm and termination](../wilf-zeilberger-creative-telescoping/zeilberger-fast-creative-telescoping.md)

## Proof depends on

- [Wilf–Zeilberger fundamental theorem for multivariate hypergeometric sums](multivariate-wz-fundamental-theorem/multivariate-wz-fundamental-theorem.md)
- [Zeilberger's fast creative telescoping algorithm and termination](../wilf-zeilberger-creative-telescoping/zeilberger-fast-creative-telescoping.md)

## Sources

- R. Lyons, P. Paule, and A. Riese, "A computer proof of a series evaluation in terms of harmonic numbers," *Appl. Algebra Engrg. Comm. Comput.* 13 (2002), 327–333 (§2, Wegschaider's MultiSum algorithm), <https://doi.org/10.1007/s00200-002-0110-4>.
- C. Koutschan, "A fast approach to creative telescoping," *Math. Comput. Sci.* 4 (2010), 259–266 (§1, survey of Wegschaider's multivariate extension), <https://doi.org/10.1007/s11786-010-0055-0>.
- K. Wegschaider, *Computer Generated Proofs of Binomial Multi-Sum Identities*, Diploma Thesis, RISC, Johannes Kepler University Linz (1997), Chapters 3–4, <https://www3.risc.jku.at/publications/download/risc_1796/Wegschaider.pdf>.
