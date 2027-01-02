# First-kind Dickson product over paired nonsquares

**Theorem (Bluher, Theorem 6.1(iv), first-kind identity).** Let $q$ be an odd prime power and let $\chi$ be the quadratic character of $\mathbb F_q$, with values in $\{0,1,-1\}$ and $\chi(0)=0$. Set $\varepsilon=\chi(-1)$ and $m=(q-\varepsilon)/4$, using $\varepsilon$ as an integer sign. If $D_m$ is the first-kind Dickson polynomial of index $m$ at parameter one, then in $\mathbb F_q[X]$,

$$D_m(X)=\prod_{\substack{a\in\mathbb F_q\\\chi(2-a)=\chi(2+a)=-1}}(X-a).$$

## Proof sketch

The set cut out by $\chi(2-a)=\chi(2+a)=-1$ is the image of $u^{2m}=-1$ under $u\mapsto u+u^{-1}$ in the algebraic closure. Then $D_m(u+u^{-1})=u^m+u^{-m}=0$ (Bluher, arXiv version 3, §6, Theorem 6.1(ii) and (iv) with the second half of its proof, (28)–(29) and (36)).

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Dickson polynomials with a kind and a parameter](recurrence.md)

## Proof depends on

- [Evaluating a first-kind Dickson polynomial on an inverse pair](inverse-pair.md)
- [Two inverse-pair images cover the finite field](inverse-pair-cover.md) to write each element of $\mathbb F_q$ as $u+u^{-1}$ with $u^{q-1}=1$ or $u^{q+1}=1$.
- [When two inverse pairs have the same sum](inverse-pair-fibres.md) to count the images.
- [Euler's criterion for nonzero squares in a finite field of odd characteristic](../../../FieldTheory/finite-fields/berlekamp-algebra-and-factorization/finite-field-is-square-iff-pow.md) for the values of $\chi$.

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §6, Theorem 6.1(iv), as used in §9, proof of Theorem 9.3(i), p. 24, and restated in §10, p. 25. Published in *Finite Fields and Their Applications* 76 (2021), article 101899.
- For the proof sketch: Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v3), *Finite Fields and Their Applications* 76 (2021), arXiv:1707.06877v3, §6, Theorem 6.1(ii) and (iv) with the second half of its proof, (28)–(29) and (36).
